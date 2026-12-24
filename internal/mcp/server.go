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
	WorkspaceDir       string
	Persona            narrate.Persona
	SpeakLocal         bool
	CrossCheck         bool
	MaxOutputChars     int
	DefaultToolTimeout time.Duration
}

// Server serves Streamable-HTTP MCP JSON-RPC, SSE one-way narration, and the
// embedded Speaking Code Cockpit.
type Server struct {
	cfg    Config
	hub    *narrate.Hub
	mu     sync.Mutex
	outSeq int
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
	if cfg.MaxOutputChars <= 0 {
		cfg.MaxOutputChars = envMaxOutputChars()
	}
	if cfg.DefaultToolTimeout <= 0 {
		cfg.DefaultToolTimeout = defaultToolTimeout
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
	mux.HandleFunc("/api/escalation", s.handleEscalationAPI)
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

func (s *Server) escalationPacketJSON() string {
	pktPath := filepath.Join(s.cfg.WorkspaceDir, "escalation_packet.json")
	if data, err := os.ReadFile(pktPath); err == nil {
		return string(data)
	}
	return `{"schema":"noether-escalation/v1","status":"clear","stuck_tasks":[]}`
}

func (s *Server) handleEscalationAPI(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(http.StatusOK)
	_, _ = w.Write([]byte(s.escalationPacketJSON()))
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
			"instructions": "Proof-gated math MCP server. Exactly 6 tools: noether_truth_sink, noether_check_program, noether_algebra_check, noether_vade_probe, noether_ledger_audit, noether_flashback. Call noether_truth_sink first. Only frozen TCB marks PROVED/REFUTED.",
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
					"description": "Pinned TCB rules, proved theorems, finite frontier, and refuted counterexamples.",
					"mimeType":    "text/plain",
				},
				{
					"uri":         "noether://escalation-packet",
					"name":        "Noether Tier 2 Escalation Packet",
					"description": "Stuck BOUNDED/UNKNOWN/lift tasks handed off from Tier 1 for frontier AI assistance.",
					"mimeType":    "application/json",
				},
				{
					"uri":         "noether://command-log",
					"name":        "Noether MCP Command Log",
					"description": "Recent MCP tool calls and TCB verdicts.",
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
		case "noether://escalation-packet":
			return map[string]any{
				"contents": []map[string]any{
					{"uri": p.URI, "mimeType": "application/json", "text": s.escalationPacketJSON()},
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
			"description": "Pinned TCB rules, proved theorems, frontier, and refuted counterexamples.",
			"inputSchema": map[string]any{
				"type": "object",
				"properties": map[string]any{
					"max_counterexamples": map[string]any{"type": "integer"},
				},
			},
		},
		{
			"name":        "noether_check_program",
			"description": "Typecheck and run a .noe program on the VM (returns value, obligations, spoken).",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"source"},
				"properties": map[string]any{
					"name":        map[string]any{"type": "string"},
					"source":      map[string]any{"type": "string"},
					"timeout_sec": map[string]any{"type": "integer"},
				},
			},
		},
		{
			"name":        "noether_algebra_check",
			"description": "Prove/refute poly_eq or verify exact Q-SOS via frozen kernel (.cert.json in ledger).",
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
			"description": "TCB-verified SAT portfolio probe for a*x+b*y+k*c=d*z logged to ledger.",
			"inputSchema": map[string]any{
				"type":     "object",
				"required": []string{"name", "a", "b", "colors", "shifts"},
				"properties": map[string]any{
					"name":        map[string]any{"type": "string"},
					"a":           map[string]any{"type": "integer"},
					"b":           map[string]any{"type": "integer"},
					"d":           map[string]any{"type": "integer"},
					"shift_step":  map[string]any{"type": "integer"},
					"colors":      map[string]any{"type": "integer"},
					"distinct":    map[string]any{"type": "boolean"},
					"shifts":      map[string]any{"type": "array", "items": map[string]any{"type": "integer"}},
					"max_n":       map[string]any{"type": "integer"},
					"auto_lift":   map[string]any{"type": "boolean"},
					"timeout_sec": map[string]any{"type": "integer"},
				},
			},
		},
		{
			"name":        "noether_ledger_audit",
			"description": "Audit SHA-256 chain, digests, DRAT proofs, .cert.json, and Lean 4 proofs.",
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
			"description": "Save, list, or restore SHA-256 workspace checkpoints.",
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

func (s *Server) toolResult(v any, isErr bool) map[string]any {
	b, _ := json.MarshalIndent(v, "", "  ")
	s.mu.Lock()
	s.outSeq++
	seq := s.outSeq
	s.mu.Unlock()
	text := FormatToolOutput(string(b), s.cfg.WorkspaceDir, seq, s.cfg.MaxOutputChars)
	return map[string]any{
		"content": []map[string]any{
			{"type": "text", "text": text},
		},
		"isError": isErr,
	}
}

func (s *Server) callTool(ctx context.Context, name string, rawArgs map[string]any) (any, *rpcError) {
	t0 := time.Now()
	args := normalizeToolArgs(name, rawArgs)
	timeout := resolveToolTimeout(s.cfg.DefaultToolTimeout, args)
	callCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	// Fast pre-check: if caller context is already dead, return recovery hint immediately.
	if callCtx.Err() == context.DeadlineExceeded {
		s.recordCmd(name, "TIMEOUT", "deadline exceeded before start", time.Since(t0).Milliseconds(), args)
		return s.toolResult(timeoutRecoveryError(name, timeout), true), nil
	}

	switch name {
	case "noether_truth_sink":
		maxCX := intArg(args, "max_counterexamples", 32)
		sink, err := vade.BuildTruthSink(s.cfg.WorkspaceDir, maxCX)
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
		}
		s.recordCmd(name, "OK", fmt.Sprintf("entries=%d", sink.LedgerEntries), time.Since(t0).Milliseconds(), args)
		return s.toolResult(sink, false), nil

	case "noether_check_program":
		src := strArg(args, "source", "")
		if strings.TrimSpace(src) == "" {
			return s.toolResult(missingArgError(name, "missing required parameter 'source'"), true), nil
		}
		fname := strArg(args, "name", "snippet.noe")
		if !strings.HasSuffix(fname, ".noe") {
			fname += ".noe"
		}
		fname = filepath.Base(fname)
		tmpDir, err := os.MkdirTemp("", "noether-mcp-run-*")
		if err != nil {
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
		}
		defer os.RemoveAll(tmpDir)
		p := filepath.Join(tmpDir, fname)
		if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
		}
		g, lbag := loader.Load(p)
		if lbag != nil && lbag.HasErrors() {
			msg := lbag.Render(g.Sources)
			ev := s.publish("program_run", "ERROR", fname, msg, map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", msg, time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return s.toolResult(map[string]any{"status": "ERROR", "error": msg, "spoken": ev.Spoken}, true), nil
		}
		prog, tbag := types.CheckProgram(g, types.Options{})
		if tbag != nil && tbag.HasErrors() {
			msg := tbag.Render(g.Sources)
			ev := s.publish("program_run", "ERROR", fname, msg, map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", msg, time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return s.toolResult(map[string]any{"status": "ERROR", "error": msg, "spoken": ev.Spoken}, true), nil
		}
		type vmOutcome struct {
			res *vm.RunResult
			err error
		}
		done := make(chan vmOutcome, 1)
		var stdoutBuf strings.Builder
		var stdoutMu sync.Mutex
		go func() {
			res, rerr := vm.Run(prog, vm.Options{
				MaxSteps: value.DefaultMaxSteps,
				MaxDepth: eval.DefaultMaxCallDepth,
				Stdout: func(line string) {
					stdoutMu.Lock()
					stdoutBuf.WriteString(line + "\n")
					stdoutMu.Unlock()
				},
			})
			done <- vmOutcome{res: res, err: rerr}
		}()
		var res *vm.RunResult
		var rerr error
		select {
		case o := <-done:
			res, rerr = o.res, o.err
		case <-callCtx.Done():
			s.recordCmd(name, "TIMEOUT", fmt.Sprintf("exceeded %s", timeout), time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return s.toolResult(timeoutRecoveryError(name, timeout), true), nil
		}
		if rerr != nil {
			ev := s.publish("program_run", "ERROR", fname, rerr.Error(), map[string]any{"file": fname})
			s.recordCmd(name, "ERROR", rerr.Error(), time.Since(t0).Milliseconds(), map[string]any{"name": fname})
			return s.toolResult(map[string]any{"status": "ERROR", "error": rerr.Error(), "spoken": ev.Spoken}, true), nil
		}
		valStr := value.FormatRepr(res.Value)
		provedCount := 0
		for _, ob := range res.Obligations {
			if ob.Status == kernel.StatusProved {
				provedCount++
			}
		}
		stdoutMu.Lock()
		stdoutStr := stdoutBuf.String()
		stdoutMu.Unlock()
		ev := s.publish("program_run", "OK", fname, fmt.Sprintf("value=%s obligations=%d", valStr, len(res.Obligations)), map[string]any{
			"file": fname, "value": valStr, "obligations": len(res.Obligations),
		})
		s.recordCmd(name, "OK", fmt.Sprintf("value=%s obligations=%d", valStr, len(res.Obligations)), time.Since(t0).Milliseconds(), map[string]any{"name": fname})
		return s.toolResult(map[string]any{
			"status":      "OK",
			"value":       valStr,
			"stdout":      stdoutStr,
			"obligations": len(res.Obligations),
			"proved":      provedCount,
			"spoken":      ev.Spoken,
		}, false), nil

	case "noether_algebra_check":
		kind := strArg(args, "kind", "")
		if kind != "poly_eq" && kind != "sos" {
			return s.toolResult(missingArgError(name, "missing or invalid required parameter 'kind' (want 'poly_eq' or 'sos')"), true), nil
		}
		if kind == "poly_eq" && (strings.TrimSpace(strArg(args, "lhs", "")) == "" || strings.TrimSpace(strArg(args, "rhs", "")) == "") {
			return s.toolResult(missingArgError(name, "poly_eq requires both 'lhs' and 'rhs'"), true), nil
		}
		if kind == "sos" && strings.TrimSpace(strArg(args, "poly", "")) == "" {
			return s.toolResult(missingArgError(name, "sos requires 'poly'"), true), nil
		}
		raw, _ := json.Marshal(args)
		var task vade.AlgebraTask
		if err := json.Unmarshal(raw, &task); err != nil {
			return s.toolResult(missingArgError(name, "invalid arguments: "+err.Error()), true), nil
		}
		if task.Name == "" {
			task.Name = fmt.Sprintf("mcp_alg_%d", time.Now().UnixNano())
		}
		sum, err := vade.RunCampaign(callCtx, vade.CampaignSpec{
			Name:         "mcp_algebra_" + task.Name,
			Backend:      "builtin",
			AlgebraTasks: []vade.AlgebraTask{task},
		}, s.cfg.WorkspaceDir, nil)
		if callCtx.Err() == context.DeadlineExceeded {
			s.recordCmd(name, "TIMEOUT", fmt.Sprintf("exceeded %s", timeout), time.Since(t0).Milliseconds(), args)
			return s.toolResult(timeoutRecoveryError(name, timeout), true), nil
		}
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
		}
		var out vade.AlgebraOutcome
		if len(sum.AlgebraOutcomes) > 0 {
			out = sum.AlgebraOutcomes[0]
		}
		ev := s.publish("algebra_cert", out.EpistemicStatus, out.Name, out.Detail, map[string]any{"goal": out.Goal})
		s.recordCmd(name, out.EpistemicStatus, out.Detail, time.Since(t0).Milliseconds(), args)
		return s.toolResult(map[string]any{"outcome": out, "spoken": ev.Spoken}, false), nil

	case "noether_vade_probe":
		if strings.TrimSpace(strArg(args, "name", "")) == "" {
			return s.toolResult(missingArgError(name, "missing required parameter 'name'"), true), nil
		}
		perInstanceSec := int(timeout / time.Second)
		if perInstanceSec < 1 {
			perInstanceSec = 1
		}
		if perInstanceSec > 20 {
			perInstanceSec = 20
		}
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
			TimeoutSec:        perInstanceSec,
			Families:          []vade.FamilySpec{fam},
		}
		sum, err := vade.RunCampaign(callCtx, spec, s.cfg.WorkspaceDir, nil)
		if callCtx.Err() == context.DeadlineExceeded {
			s.recordCmd(name, "TIMEOUT", fmt.Sprintf("exceeded %s", timeout), time.Since(t0).Milliseconds(), args)
			return s.toolResult(timeoutRecoveryError(name, timeout), true), nil
		}
		if err != nil {
			s.recordCmd(name, "ERROR", err.Error(), time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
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
		return s.toolResult(map[string]any{"summary": sum, "spoken": spokenLines}, false), nil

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
			return s.toolResult(map[string]any{"error": err.Error()}, true), nil
		}
		st := "OK"
		if !rep.Valid {
			st = "ERROR"
		}
		detail := fmt.Sprintf("entries=%d artifacts=%d drat=%d certs=%d lean=%d errors=%d",
			rep.EntriesChecked, rep.ArtifactsChecked, rep.DRATChecked, rep.CertsChecked, rep.LeanChecked, len(rep.Errors))
		ev := s.publish("ledger_audit", st, "Ledger Audit", detail, nil)
		s.recordCmd(name, st, detail, time.Since(t0).Milliseconds(), args)
		return s.toolResult(map[string]any{"report": rep, "spoken": ev.Spoken}, !rep.Valid), nil

	case "noether_flashback":
		action := strArg(args, "action", "")
		if action == "" {
			return s.toolResult(missingArgError(name, "missing required parameter 'action'"), true), nil
		}
		switch action {
		case "save":
			meta, err := vade.SaveFlashback(s.cfg.WorkspaceDir, strArg(args, "label", "mcp_checkpoint"))
			if err != nil {
				return s.toolResult(map[string]any{"error": err.Error()}, true), nil
			}
			ev := s.publish("flashback", "OK", "Flashback saved", fmt.Sprintf("Saved %s (%d entries)", meta.ID, meta.LedgerEntries), nil)
			s.recordCmd(name, "OK", "saved "+meta.ID, time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"flashback": meta, "spoken": ev.Spoken}, false), nil
		case "list":
			list, err := vade.ListFlashbacks(s.cfg.WorkspaceDir)
			if err != nil {
				return s.toolResult(map[string]any{"error": err.Error()}, true), nil
			}
			s.recordCmd(name, "OK", fmt.Sprintf("count=%d", len(list)), time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"flashbacks": list}, false), nil
		case "restore":
			id := strArg(args, "id", "")
			if id == "" {
				return s.toolResult(missingArgError(name, "restore requires parameter 'id'"), true), nil
			}
			meta, err := vade.RestoreFlashback(s.cfg.WorkspaceDir, id)
			if err != nil {
				return s.toolResult(map[string]any{"error": err.Error()}, true), nil
			}
			ev := s.publish("flashback", "OK", "Flashback restored", fmt.Sprintf("Restored %s (%d entries)", meta.ID, meta.LedgerEntries), nil)
			s.recordCmd(name, "OK", "restored "+meta.ID, time.Since(t0).Milliseconds(), args)
			return s.toolResult(map[string]any{"flashback": meta, "spoken": ev.Spoken}, false), nil
		default:
			return s.toolResult(missingArgError(name, fmt.Sprintf("invalid action %q (want save, list, or restore)", action)), true), nil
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
