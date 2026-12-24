// Package mcp implements Noether's zero-dependency Streamable-HTTP MCP server
// ("The Black Widow Web") + embedded one-way Speaking Code Cockpit.
//
// Any external AI agent (Claude, Gemini, GPT, Qwen, local agents) can connect
// to `noether mcp serve` over standard MCP JSON-RPC 2.0, invoke proof-gated
// tools, read the Pinned Truth & Failure Sink, save/restore Flashbacks, and
// feed verified discoveries into Noether's SHA-256 ledger.
package mcp

import (
	"context"
	_ "embed"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"noether/internal/eval"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/narrate"
	"noether/internal/types"
	"noether/internal/vade"
	"noether/internal/value"
	"noether/internal/vm"
)

//go:embed cockpit.html
var cockpitHTML string

const (
	protocolVersion = "2025-03-26"
	serverName      = "noether-mcp"
	serverVersion   = "5.0.0"
	maxBodyBytes    = 4 << 20 // 4 MiB safety cap
)

// CommandRecord logs every MCP tool call and its TCB verdict.
type CommandRecord struct {
	Seq       int            `json:"seq"`
	Timestamp string         `json:"timestamp"`
	Tool      string         `json:"tool"`
	Status    string         `json:"status"`
	ElapsedMs int64          `json:"elapsed_ms"`
	Summary   string         `json:"summary"`
	Args      map[string]any `json:"args,omitempty"`
}

// Config configures a Noether MCP Server.
type Config struct {
	WorkspaceDir string
	Persona      narrate.Persona
	SpeakLocal   bool
	CrossCheck   bool
}

// Server serves Streamable-HTTP MCP JSON-RPC, SSE one-way narration, and the
// embedded Speaking Code Cockpit.
type Server struct {
	cfg    Config
	hub    *narrate.Hub
	mu     sync.Mutex
	cmdSeq int
	cmdLog []CommandRecord
}

// NewServer initializes a Noether MCP Server rooted at cfg.WorkspaceDir.
func NewServer(cfg Config) (*Server, error) {
	if cfg.WorkspaceDir == "" {
		cfg.WorkspaceDir = "noether_mcp_workspace"
	}
	if err := os.MkdirAll(cfg.WorkspaceDir, 0o755); err != nil {
		return nil, fmt.Errorf("mcp: mkdir workspace: %w", err)
	}
	if cfg.Persona == "" {
		cfg.Persona = narrate.PersonaSimple
	}
	return &Server{
		cfg: cfg,
		hub: narrate.NewHub(cfg.Persona, 200),
	}, nil
}

// Hub exposes the server's one-way narration Hub.
func (s *Server) Hub() *narrate.Hub { return s.hub }

// Handler returns the http.Handler serving /, /mcp, /events/narrate, and /api/*.
func (s *Server) Handler() http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("/", s.handleCockpit)
	mux.HandleFunc("/mcp", s.handleMCP)
	mux.HandleFunc("/events/narrate", s.handleNarrateSSE)
	mux.HandleFunc("/api/sink", s.handleSinkAPI)
	mux.HandleFunc("/api/log", s.handleLogAPI)
	mux.HandleFunc("/api/persona", s.handlePersonaAPI)
	mux.HandleFunc("/api/flashback/save", s.handleFlashbackSaveAPI)
	return mux
}

func (s *Server) publish(kind, status, title, detail string, meta map[string]any) narrate.Event {
	ev := s.hub.Publish(kind, status, title, detail, meta)
	if s.cfg.SpeakLocal {
		go narrate.SpeakLocal(ev.Spoken)
	}
	return ev
}

func (s *Server) recordCmd(tool, status, summary string, elapsedMs int64, args map[string]any) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.cmdSeq++
	s.cmdLog = append(s.cmdLog, CommandRecord{
		Seq:       s.cmdSeq,
		Timestamp: time.Now().UTC().Format(time.RFC3339),
		Tool:      tool,
		Status:    status,
		ElapsedMs: elapsedMs,
		Summary:   summary,
		Args:      args,
	})
	if len(s.cmdLog) > 500 {
		s.cmdLog = s.cmdLog[len(s.cmdLog)-500:]
	}
}

func (s *Server) handleCockpit(w http.ResponseWriter, r *http.Request) {
	if r.URL.Path != "/" {
		http.NotFound(w, r)
		return
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	_, _ = io.WriteString(w, cockpitHTML)
}

func (s *Server) handleNarrateSSE(w http.ResponseWriter, r *http.Request) {
	flusher, ok := w.(http.Flusher)
	if !ok {
		http.Error(w, "streaming unsupported", http.StatusInternalServerError)
		return
	}
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-cache")
	w.Header().Set("Connection", "keep-alive")

	for _, ev := range s.hub.History() {
		fmt.Fprintf(w, "event: history\ndata: %s\n\n", ev.FormatJSONLine())
	}
	flusher.Flush()

	ch, unsub := s.hub.Subscribe()
	defer unsub()

	keepalive := time.NewTicker(20 * time.Second)
	defer keepalive.Stop()

	for {
		select {
		case <-r.Context().Done():
			return
		case ev, open := <-ch:
			if !open {
				return
			}
			fmt.Fprintf(w, "event: narrate\ndata: %s\n\n", ev.FormatJSONLine())
			flusher.Flush()
		case <-keepalive.C:
			fmt.Fprintf(w, ": keepalive\n\n")
			flusher.Flush()
		}
	}
}

func (s *Server) handleSinkAPI(w http.ResponseWriter, r *http.Request) {
	sink, err := vade.BuildTruthSink(s.cfg.WorkspaceDir, 32)
	if err != nil {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	writeHTTPJSON(w, http.StatusOK, sink)
}

func (s *Server) handleLogAPI(w http.ResponseWriter, r *http.Request) {
	s.mu.Lock()
	out := make([]CommandRecord, len(s.cmdLog))
	copy(out, s.cmdLog)
	s.mu.Unlock()
	writeHTTPJSON(w, http.StatusOK, out)
}

func (s *Server) handlePersonaAPI(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		Persona string `json:"persona"`
	}
	if err := json.NewDecoder(io.LimitReader(r.Body, 4096)).Decode(&req); err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	p, err := narrate.ParsePersona(req.Persona)
	if err != nil {
		http.Error(w, err.Error(), http.StatusBadRequest)
		return
	}
	s.hub.SetPersona(p)
	ev := s.publish("mcp_call", "OK", "Persona updated", fmt.Sprintf("Switched speaking persona to %s.", p), map[string]any{"persona": p})
	writeHTTPJSON(w, http.StatusOK, ev)
}

func (s *Server) handleFlashbackSaveAPI(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	var req struct {
		Label string `json:"label"`
	}
	_ = json.NewDecoder(io.LimitReader(r.Body, 4096)).Decode(&req)
	meta, err := vade.SaveFlashback(s.cfg.WorkspaceDir, req.Label)
	if err != nil {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	s.publish("flashback", "OK", "Flashback saved", fmt.Sprintf("Saved checkpoint %s (%d ledger entries)", meta.ID, meta.LedgerEntries), map[string]any{"id": meta.ID})
	writeHTTPJSON(w, http.StatusOK, meta)
}

// --- JSON-RPC 2.0 Streamable-HTTP MCP Protocol ---

type rpcRequest struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method"`
	Params  json.RawMessage `json:"params,omitempty"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type rpcResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Result  any             `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

func (s *Server) handleMCP(w http.ResponseWriter, r *http.Request) {
	if r.Method == http.MethodGet {
		// Streamable HTTP spec allows GET /mcp for SSE event streams.
		s.handleNarrateSSE(w, r)
		return
	}
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	body, err := io.ReadAll(io.LimitReader(r.Body, maxBodyBytes))
	if err != nil {
		writeHTTPJSON(w, http.StatusBadRequest, rpcResponse{JSONRPC: "2.0", Error: &rpcError{Code: -32700, Message: err.Error()}})
		return
	}
	var req rpcRequest
	if err := json.Unmarshal(body, &req); err != nil {
		writeHTTPJSON(w, http.StatusBadRequest, rpcResponse{JSONRPC: "2.0", Error: &rpcError{Code: -32700, Message: "invalid JSON: " + err.Error()}})
		return
	}
	if req.JSONRPC != "" && req.JSONRPC != "2.0" {
		writeHTTPJSON(w, http.StatusBadRequest, rpcResponse{JSONRPC: "2.0", ID: req.ID, Error: &rpcError{Code: -32600, Message: "unsupported jsonrpc version"}})
		return
	}

	// Notifications have no ID and receive 202 Accepted.
	if len(req.ID) == 0 || string(req.ID) == "null" {
		if strings.HasPrefix(req.Method, "notifications/") {
			w.WriteHeader(http.StatusAccepted)
			return
		}
	}

	res, rpcErr := s.dispatchRPC(r.Context(), req.Method, req.Params)
	resp := rpcResponse{JSONRPC: "2.0", ID: req.ID, Result: res, Error: rpcErr}
	writeHTTPJSON(w, http.StatusOK, resp)
}

func (s *Server) dispatchRPC(ctx context.Context, method string, params json.RawMessage) (any, *rpcError) {
	switch method {
	case "initialize":
		return map[string]any{
			"protocolVersion": protocolVersion,
			"capabilities": map[string]any{
				"tools":     map[string]any{},
				"resources": map[string]any{},
			},
			"serverInfo": map[string]any{
				"name":    serverName,
				"version": serverVersion,
			},
			"instructions": "Noether proof-gated MCP server. Call noether_truth_sink first to load pinned TCB rules and refuted counterexamples before proposing conjectures.",
		}, nil

	case "ping":
		return map[string]any{}, nil

	case "tools/list":
		return map[string]any{"tools": mcpToolDefinitions()}, nil

	case "tools/call":
		var p struct {
			Name      string         `json:"name"`
			Arguments map[string]any `json:"arguments"`
		}
		if err := json.Unmarshal(params, &p); err != nil {
			return nil, &rpcError{Code: -32602, Message: "invalid tools/call params: " + err.Error()}
		}
		return s.callTool(ctx, p.Name, p.Arguments)

	case "resources/list":
		return map[string]any{
			"resources": []map[string]any{
				{
					"uri":         "noether://truth-sink",
					"name":        "Noether Pinned Truth & Failure Sink",
					"description": "Compact pinned TCB rules, proved infinite theorems, verified frontier, and refuted counterexamples.",
					"mimeType":    "text/plain",
				},
				{
					"uri":         "noether://command-log",
					"name":        "Noether MCP Command Log",
					"description": "Recent MCP tool calls and their TCB verification verdicts.",
					"mimeType":    "application/json",
				},
			},
		}, nil

	case "resources/read":
		var p struct {
			URI string `json:"uri"`
		}
		if err := json.Unmarshal(params, &p); err != nil {
			return nil, &rpcError{Code: -32602, Message: "invalid resources/read params: " + err.Error()}
		}
		switch p.URI {
		case "noether://truth-sink":
			sink, err := vade.BuildTruthSink(s.cfg.WorkspaceDir, 32)
			if err != nil {
				return nil, &rpcError{Code: -32000, Message: err.Error()}
			}
			return map[string]any{
				"contents": []map[string]any{
					{"uri": p.URI, "mimeType": "text/plain", "text": sink.PromptBlock},
				},
			}, nil
		case "noether://command-log":
			s.mu.Lock()
			b, _ := json.MarshalIndent(s.cmdLog, "", "  ")
			s.mu.Unlock()
			return map[string]any{
				"contents": []map[string]any{
					{"uri": p.URI, "mimeType": "application/json", "text": string(b)},
				},
			}, nil
		default:
			return nil, &rpcError{Code: -32602, Message: fmt.Sprintf("unknown resource URI %q", p.URI)}
		}

	default:
		return nil, &rpcError{Code: -32601, Message: fmt.Sprintf("method %q not found", method)}
	}
}

func mcpToolDefinitions() []map[string]any {
	return []map[string]any{
		{
			"name":        "noether_truth_sink",
			"description": "Return the Pinned Truth & Failure Sink (TCB rules, proved theorems, verified finite frontier, and refuted counterexamples) to prevent session drift.",
			"inputSchema": map[string]any{
				"type": "object",
				"properties": map[string]any{
					"max_counterexamples": map[string]any{"type": "integer", "description": "Maximum counterexamples to include (default 32)."},
				},
			},
		},
		{
			"name":        "noether_check_program",
			"description": "Typecheck and execute a Noether (.noe) source program via the bytecode VM and return obligations, final value, and spoken narration.",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"source"},
				"properties": map[string]any{
					"name":   map[string]any{"type": "string", "description": "Optional virtual filename (e.g. snippet.noe)."},
					"source": map[string]any{"type": "string", "description": "Noether (.noe) source code."},
				},
			},
		},
		{
			"name":        "noether_algebra_check",
			"description": "Prove or refute a multivariate polynomial identity (kind='poly_eq') or verify an exact Q-SOS lower bound (kind='sos') through Noether's frozen internal/kernel, logging the .cert.json into the SHA-256 ledger.",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"name", "kind"},
				"properties": map[string]any{
					"name":        map[string]any{"type": "string"},
					"kind":        map[string]any{"type": "string", "enum": []string{"poly_eq", "sos"}},
					"lhs":         map[string]any{"type": "string"},
					"rhs":         map[string]any{"type": "string"},
					"poly":        map[string]any{"type": "string"},
					"lower_bound": map[string]any{"type": "string"},
					"vars":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"sos_terms": map[string]any{
						"type": "array",
						"items": map[string]any{
							"type": "object",
							"properties": map[string]any{
								"coeff": map[string]any{"type": "string"},
								"poly":  map[string]any{"type": "string"},
							},
						},
					},
				},
			},
		},
		{
			"name":        "noether_vade_probe",
			"description": "Run a TCB-verified SAT portfolio probe on a shifted linear Rado/Schur family a*x + b*y + k*c = d*z and record verified exact values and mined laws into the workspace SHA-256 ledger.",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"name", "a", "b", "colors", "shifts"},
				"properties": map[string]any{
					"name":       map[string]any{"type": "string"},
					"a":          map[string]any{"type": "integer"},
					"b":          map[string]any{"type": "integer"},
					"d":          map[string]any{"type": "integer"},
					"shift_step": map[string]any{"type": "integer"},
					"colors":     map[string]any{"type": "integer"},
					"distinct":   map[string]any{"type": "boolean"},
					"shifts":     map[string]any{"type": "array", "items": map[string]any{"type": "integer"}},
					"max_n":      map[string]any{"type": "integer"},
					"auto_lift":  map[string]any{"type": "boolean"},
				},
			},
		},
		{
			"name":        "noether_ledger_audit",
			"description": "Independently verify the workspace SHA-256 hash chain, every artifact digest, stored DRAT proofs (internal/drat + optional drat-trim), .cert.json kernel certs, and pure-kernel Lean 4 proofs.",
			"inputSchema": map[string]any{
				"type": "object",
				"properties": map[string]any{
					"check_drat":  map[string]any{"type": "boolean"},
					"cross_check": map[string]any{"type": "boolean"},
					"check_lean":  map[string]any{"type": "boolean"},
				},
			},
		},
		{
			"name":        "noether_flashback",
			"description": "Save, list, or restore integrity-verified workspace flashbacks (ledger.jsonl, memory.json, genomes.json).",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"action"},
				"properties": map[string]any{
					"action": map[string]any{"type": "string", "enum": []string{"save", "list", "restore"}},
					"label":  map[string]any{"type": "string"},
					"id":     map[string]any{"type": "string"},
				},
			},
		},
	}
}

func toolJSONResult(v any, isErr bool) map[string]any {
	b, _ := json.MarshalIndent(v, "", "  ")
	return map[string]any{
		"content": []map[string]any{
			{"type": "text", "text": string(b)},
		},
		"isError": isErr,
	}
}

func (s *Server) callTool(ctx context.Context, name string, args map[string]any) (any, *rpcError) {
	t0 := time.Now()
	switch name {
	case "noether_truth_sink":
		maxCX := intArg(args, "max_counterexamples", 32)
		sink, err := vade.BuildTruthSink(s.cfg.WorkspaceDir, maxCX)
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		s.recordCmd(name, "OK", fmt.Sprintf("entries=%d", sink.LedgerEntries), time.Since(t0).Milliseconds(), args)
		return toolJSONResult(sink, false), nil

	case "noether_check_program":
		src := strArg(args, "source", "")
		if strings.TrimSpace(src) == "" {
			return toolJSONResult(map[string]any{"error": "source is required"}, true), nil
		}
		fname := strArg(args, "name", "snippet.noe")
		if !strings.HasSuffix(fname, ".noe") {
			fname += ".noe"
		}
		fname = filepath.Base(fname)
		tmpDir, err := os.MkdirTemp("", "noether-mcp-run-*")
		if err != nil {
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		defer os.RemoveAll(tmpDir)
		p := filepath.Join(tmpDir, fname)
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		g, lbag := loader.Load(p)
		if lbag != nil && lbag.HasErrors() {
			msg := lbag.Render(g.Sources)
			ev := s.publish("program_run", "ERROR", fname, msg, map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", msg, time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return toolJSONResult(map[string]any{"status": "ERROR", "error": msg, "spoken": ev.Spoken}, true), nil
		}
		prog, tbag := types.CheckProgram(g, types.Options{})
		if tbag != nil && tbag.HasErrors() {
			msg := tbag.Render(g.Sources)
			ev := s.publish("program_run", "ERROR", fname, msg, map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", msg, time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return toolJSONResult(map[string]any{"status": "ERROR", "error": msg, "spoken": ev.Spoken}, true), nil
		}
		var stdoutBuf strings.Builder
		res, rerr := vm.Run(prog, vm.Options{
			MaxSteps: value.DefaultMaxSteps,
			MaxDepth: eval.DefaultMaxCallDepth,
			Stdout:   func(line string) { stdoutBuf.WriteString(line + "\n") },
		})
		if rerr != nil {
			ev := s.publish("program_run", "ERROR", fname, rerr.Error(), map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", rerr.Error(), time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return toolJSONResult(map[string]any{"status": "ERROR", "error": rerr.Error(), "spoken": ev.Spoken}, true), nil
		}
		valStr := value.FormatRepr(res.Value)
		provedCount := 0
		for _, ob := range res.Obligations {
			if ob.Status == kernel.StatusProved {
				provedCount++
			}
		}
		ev := s.publish("program_run", "OK", fname, fmt.Sprintf("value=%s obligations=%d", valStr, len(res.Obligations)), map[string]any{
			"file": fname, "value": valStr, "obligations": len(res.Obligations),
		})
		s.recordCmd(name, "OK", fmt.Sprintf("value=%s obligations=%d", valStr, len(res.Obligations)), time.Since(t0).Milliseconds(), map[string]any{"name": fname})
		return toolJSONResult(map[string]any{
			"status":      "OK",
			"value":       valStr,
			"stdout":      stdoutBuf.String(),
			"obligations": len(res.Obligations),
			"proved":      provedCount,
			"spoken":      ev.Spoken,
		}, false), nil

	case "noether_algebra_check":
		raw, _ := json.Marshal(args)
		var task vade.AlgebraTask
		if err := json.Unmarshal(raw, &task); err != nil {
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		if task.Name == "" {
			task.Name = fmt.Sprintf("mcp_alg_%d", time.Now().UnixNano())
		}
		sum, err := vade.RunCampaign(ctx, vade.CampaignSpec{
			Name:         "mcp_algebra_" + task.Name,
			Backend:      "builtin",
			AlgebraTasks: []vade.AlgebraTask{task},
		}, s.cfg.WorkspaceDir, nil)
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		var out vade.AlgebraOutcome
		if len(sum.AlgebraOutcomes) > 0 {
			out = sum.AlgebraOutcomes[0]
		}
		ev := s.publish("algebra_cert", out.EpistemicStatus, out.Name, out.Detail, map[string]any{"goal": out.Goal})
		s.recordCmd(name, out.EpistemicStatus, out.Detail, time.Since(t0).Milliseconds(), args)
		return toolJSONResult(map[string]any{"outcome": out, "spoken": ev.Spoken}, false), nil

	case "noether_vade_probe":
		fam := vade.FamilySpec{
			Name:      strArg(args, "name", "mcp_family"),
			A:         intArg(args, "a", 1),
			B:         intArg(args, "b", 1),
			D:         intArg(args, "d", 1),
			ShiftStep: intArg(args, "shift_step", 1),
			Colors:    intArg(args, "colors", 2),
			Distinct:  boolArg(args, "distinct", false),
			Shifts:    intSliceArg(args, "shifts"),
			MaxN:      intArg(args, "max_n", 120),
		}
		if len(fam.Shifts) == 0 {
			fam.Shifts = []int{0}
		}
		spec := vade.CampaignSpec{
			Name:              "mcp_probe_" + fam.Name,
			Backend:           "portfolio",
			PortfolioBackends: []string{"kissat", "cadical", "builtin"},
			CrossCheck:        s.cfg.CrossCheck,
			AutoLift:          boolArg(args, "auto_lift", false),
			LeanCheck:         boolArg(args, "auto_lift", false),
			TimeoutSec:        20,
			Families:          []vade.FamilySpec{fam},
		}
		sum, err := vade.RunCampaign(ctx, spec, s.cfg.WorkspaceDir, nil)
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		var spokenLines []string
		for sh, val := range sum.Results[fam.Name] {
			ev := s.publish("exact_value", "PROVED", fam.Name, fmt.Sprintf("shift=%d exact=%d", sh, val), map[string]any{
				"family": fam.Name, "shift": sh, "exact": val, "solver": "portfolio",
			})
			spokenLines = append(spokenLines, ev.Spoken)
		}
		for _, th := range sum.InfiniteTheorems {
			if th.LeanVerified {
				ev := s.publish("infinite_theorem", "PROVED", fam.Name, th.Formula, map[string]any{
					"formula": th.Formula, "min_shift": th.MinShift, "engine": th.ProofEngine, "literature_status": "candidate-novel-unconfirmed",
				})
				spokenLines = append(spokenLines, ev.Spoken)
			}
		}
		s.recordCmd(name, "PROVED", fmt.Sprintf("exact=%d results=%v", sum.ExactFound, sum.Results[fam.Name]), time.Since(t0).Milliseconds(), args)
		return toolJSONResult(map[string]any{"summary": sum, "spoken": spokenLines}, false), nil

	case "noether_ledger_audit":
		ledgerPath := filepath.Join(s.cfg.WorkspaceDir, "ledger.jsonl")
		rep, err := vade.AuditLedger(ledgerPath, vade.AuditOptions{
			BaseDir:    s.cfg.WorkspaceDir,
			CheckDRAT:  boolArg(args, "check_drat", true),
			CrossCheck: boolArg(args, "cross_check", false),
			CheckLean:  boolArg(args, "check_lean", false),
		})
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
		}
		st := "OK"
		if !rep.Valid {
			st = "ERROR"
		}
		detail := fmt.Sprintf("entries=%d artifacts=%d drat=%d certs=%d lean=%d errors=%d",
			rep.EntriesChecked, rep.ArtifactsChecked, rep.DRATChecked, rep.CertsChecked, rep.LeanChecked, len(rep.Errors))
		ev := s.publish("ledger_audit", st, "Ledger Audit", detail, nil)
		s.recordCmd(name, st, detail, time.Since(t0).Milliseconds(), args)
		return toolJSONResult(map[string]any{"report": rep, "spoken": ev.Spoken}, !rep.Valid), nil

	case "noether_flashback":
		action := strArg(args, "action", "list")
		switch action {
		case "save":
			meta, err := vade.SaveFlashback(s.cfg.WorkspaceDir, strArg(args, "label", "mcp_checkpoint"))
			if err != nil {
				return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
			}
			ev := s.publish("flashback", "OK", "Flashback saved", fmt.Sprintf("Saved %s (%d entries)", meta.ID, meta.LedgerEntries), nil)
			s.recordCmd(name, "OK", "saved "+meta.ID, time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"flashback": meta, "spoken": ev.Spoken}, false), nil
		case "list":
			list, err := vade.ListFlashbacks(s.cfg.WorkspaceDir)
			if err != nil {
				return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
			}
			s.recordCmd(name, "OK", fmt.Sprintf("count=%d", len(list)), time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"flashbacks": list}, false), nil
		case "restore":
			meta, err := vade.RestoreFlashback(s.cfg.WorkspaceDir, strArg(args, "id", ""))
			if err != nil {
				return toolJSONResult(map[string]any{"error": err.Error()}, true), nil
			}
			ev := s.publish("flashback", "OK", "Flashback restored", fmt.Sprintf("Restored %s (%d entries)", meta.ID, meta.LedgerEntries), nil)
			s.recordCmd(name, "OK", "restored "+meta.ID, time.Since(t0).Milliseconds(), args)
			return toolJSONResult(map[string]any{"flashback": meta, "spoken": ev.Spoken}, false), nil
		default:
			return toolJSONResult(map[string]any{"error": "action must be save, list, or restore"}, true), nil
		}

	default:
		return nil, &rpcError{Code: -32601, Message: fmt.Sprintf("unknown tool %q", name)}
	}
}

func writeHTTPJSON(w http.ResponseWriter, code int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(code)
	_ = json.NewEncoder(w).Encode(v)
}

func strArg(m map[string]any, k, def string) string {
	if m == nil {
		return def
	}
	if v, ok := m[k].(string); ok {
		return v
	}
	return def
}

func intArg(m map[string]any, k string, def int) int {
	if m == nil {
		return def
	}
	switch v := m[k].(type) {
	case float64:
		return int(v)
	case int:
		return v
	}
	return def
}

func boolArg(m map[string]any, k string, def bool) bool {
	if m == nil {
		return def
	}
	if v, ok := m[k].(bool); ok {
		return v
	}
	return def
}

func intSliceArg(m map[string]any, k string) []int {
	if m == nil {
		return nil
	}
	arr, ok := m[k].([]any)
	if !ok {
		return nil
	}
	out := make([]int, 0, len(arr))
	for _, x := range arr {
		if f, ok := x.(float64); ok {
			out = append(out, int(f))
		}
	}
	return out
}
