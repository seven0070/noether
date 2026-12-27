package vade

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"sync/atomic"
	"testing"
	"time"
)

func TestBloodComputeGetRoomInfo(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet || r.URL.Path != "/api/room" {
			http.Error(w, "not found", http.StatusNotFound)
			return
		}
		if r.URL.Query().Get("roomId") != "room-alpha" || r.URL.Query().Get("key") != "secret-key" {
			http.Error(w, "unauthorized", http.StatusUnauthorized)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_ = json.NewEncoder(w).Encode(map[string]any{
			"roomId":  "room-alpha",
			"workers": 4,
			"status":  "online",
		})
	}))
	defer srv.Close()

	client := NewBloodComputeClient(srv.URL, "room-alpha", "secret-key")
	info, err := client.GetRoomInfo(context.Background())
	if err != nil {
		t.Fatalf("GetRoomInfo: %v", err)
	}
	if info.Raw["roomId"] != "room-alpha" || info.Raw["status"] != "online" {
		t.Fatalf("unexpected room info: %+v", info.Raw)
	}
}

func TestBloodComputeSubmitAndPollPendingToCompleted(t *testing.T) {
	var pollCount atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/command":
			if r.Method != http.MethodPost {
				http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
				return
			}
			var req BloodCommandRequest
			if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
				http.Error(w, "bad json", http.StatusBadRequest)
				return
			}
			if req.RoomID != "room-1" || req.Key != "k1" || req.Source != "noether-v25.4" || req.Command != "run_swarm" {
				http.Error(w, "unexpected request fields", http.StatusBadRequest)
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-101",
				"status":    "pending",
			})
		case "/api/result":
			if r.URL.Query().Get("commandId") != "cmd-101" {
				http.Error(w, "unknown command", http.StatusNotFound)
				return
			}
			n := pollCount.Add(1)
			status := "pending"
			if n >= 3 {
				status = "completed"
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-101",
				"status":    status,
				"hits":      42,
			})
		default:
			http.Error(w, "not found", http.StatusNotFound)
		}
	}))
	defer srv.Close()

	client := NewBloodComputeClient(srv.URL, "room-1", "k1")
	submitResp, err := client.SubmitCommand(context.Background(), BloodCommandRequest{
		Command: "run_swarm",
		Swarms:  2,
		Workers: 4,
	})
	if err != nil {
		t.Fatalf("SubmitCommand: %v", err)
	}
	if submitResp.CommandID != "cmd-101" || submitResp.Status != "pending" {
		t.Fatalf("unexpected submit response: %+v", submitResp)
	}

	pollResp, err := client.PollResult(context.Background(), submitResp.CommandID, 5*time.Millisecond)
	if err != nil {
		t.Fatalf("PollResult: %v", err)
	}
	if pollResp.Status != "completed" || pollResp.CommandID != "cmd-101" {
		t.Fatalf("unexpected poll response: %+v", pollResp)
	}
	if pollCount.Load() != 3 {
		t.Fatalf("expected 3 poll attempts, got %d", pollCount.Load())
	}
}

func TestBloodComputeTransient503RetryRecovery(t *testing.T) {
	var submitAttempts atomic.Int32
	var pollAttempts atomic.Int32
	var badReqAttempts atomic.Int32

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/command":
			var req BloodCommandRequest
			_ = json.NewDecoder(r.Body).Decode(&req)
			if req.Command == "bad_cmd" {
				badReqAttempts.Add(1)
				http.Error(w, "bad command", http.StatusBadRequest)
				return
			}
			if submitAttempts.Add(1) <= 2 {
				http.Error(w, "service unavailable", http.StatusServiceUnavailable)
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-503",
				"status":    "queued",
			})
		case "/api/result":
			if pollAttempts.Add(1) <= 2 {
				http.Error(w, "temporary overload", http.StatusServiceUnavailable)
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "cmd-503",
				"status":    "completed",
			})
		default:
			http.Error(w, "not found", http.StatusNotFound)
		}
	}))
	defer srv.Close()

	client := NewBloodComputeClient(srv.URL, "room-503", "k503")
	resp, err := client.SubmitCommand(context.Background(), BloodCommandRequest{
		Command: "run_math",
		Limit:   50,
	})
	if err != nil {
		t.Fatalf("SubmitCommand failed to recover from 503: %v", err)
	}
	if resp.CommandID != "cmd-503" || submitAttempts.Load() != 3 {
		t.Fatalf("expected recovery on 3rd attempt, got resp=%+v attempts=%d", resp, submitAttempts.Load())
	}

	polled, err := client.PollResult(context.Background(), resp.CommandID, 5*time.Millisecond)
	if err != nil {
		t.Fatalf("PollResult failed to recover from 503: %v", err)
	}
	if polled.Status != "completed" || pollAttempts.Load() != 3 {
		t.Fatalf("expected poll recovery on 3rd attempt, got resp=%+v attempts=%d", polled, pollAttempts.Load())
	}

	// Non-retryable 400 error must fail immediately on first attempt.
	if _, err := client.SubmitCommand(context.Background(), BloodCommandRequest{Command: "bad_cmd"}); err == nil {
		t.Fatalf("expected 400 error for bad_cmd")
	}
	if badReqAttempts.Load() != 1 {
		t.Fatalf("expected 400 not to be retried, got %d attempts", badReqAttempts.Load())
	}
}

func TestBloodComputeRunMathScreenEnforcesPruningHeuristic(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch r.URL.Path {
		case "/api/command":
			var req BloodCommandRequest
			if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
				http.Error(w, "bad json", http.StatusBadRequest)
				return
			}
			if req.Command != "run_math" || req.Limit != 256 || req.Swarms != 4 {
				http.Error(w, "unexpected run_math payload", http.StatusBadRequest)
				return
			}
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId": "math-42",
				"status":    "pending",
			})
		case "/api/result":
			// Even if the remote Blood server tries to claim "certified",
			// RunMathScreen MUST enforce PruningClass == PruningHeuristic.
			_ = json.NewEncoder(w).Encode(map[string]any{
				"commandId":     "math-42",
				"status":        "completed",
				"pruning_class": PruningCertified,
				"candidates":    12,
			})
		default:
			http.Error(w, "not found", http.StatusNotFound)
		}
	}))
	defer srv.Close()

	client := NewBloodComputeClient(srv.URL, "room-math", "kmath")
	summary, err := client.RunMathScreen(context.Background(), 256, 4)
	if err != nil {
		t.Fatalf("RunMathScreen: %v", err)
	}
	if summary.Command != "run_math" || summary.CommandID != "math-42" || !summary.Completed || summary.Status != "completed" {
		t.Fatalf("unexpected summary: %+v", summary)
	}
	if summary.PruningClass != PruningHeuristic {
		t.Fatalf("expected PruningClass=%q, got %q", PruningHeuristic, summary.PruningClass)
	}
}
