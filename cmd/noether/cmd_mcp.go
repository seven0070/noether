package main

import (
	"context"
	"flag"
	"fmt"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"

	"noether/internal/mcp"
	"noether/internal/narrate"
)

func cmdMCP(args []string) int {
	if len(args) == 0 {
		mcpUsage()
		return 2
	}
	switch args[0] {
	case "serve":
		return cmdMCPServe(args[1:])
	case "help", "-h", "--help":
		mcpUsage()
		return 0
	default:
		fmt.Fprintf(os.Stderr, "unknown mcp subcommand %q\n", args[0])
		mcpUsage()
		return 2
	}
}

func mcpUsage() {
	fmt.Fprintln(os.Stderr, "usage: noether mcp serve [flags]")
	fmt.Fprintln(os.Stderr, "  serve  --addr=127.0.0.1:8765 --workspace=<dir> [--persona=simple|referee|researcher] [--speak] [--cross-check]")
}

func cmdMCPServe(args []string) int {
	fs := flag.NewFlagSet("mcp serve", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	addr := fs.String("addr", "127.0.0.1:8765", "listen address (localhost-only recommended)")
	workspace := fs.String("workspace", "noether_mcp_workspace", "workspace directory for ledger, memory, and flashbacks")
	personaRaw := fs.String("persona", "simple", "one-way narration persona (simple|referee|researcher)")
	speakLocal := fs.Bool("speak", false, "also speak narration locally via host TTS (say / espeak-ng)")
	crossCheck := fs.Bool("cross-check", true, "cross-check SAT DRAT proofs with drat-trim when available")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	persona, err := narrate.ParsePersona(*personaRaw)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		return 2
	}
	srv, err := mcp.NewServer(mcp.Config{
		WorkspaceDir: *workspace,
		Persona:      persona,
		SpeakLocal:   *speakLocal,
		CrossCheck:   *crossCheck,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "mcp init error: %v\n", err)
		return 1
	}

	httpSrv := &http.Server{
		Addr:              *addr,
		Handler:           srv.Handler(),
		ReadHeaderTimeout: 10 * time.Second,
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	go func() {
		<-ctx.Done()
		shCtx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		_ = httpSrv.Shutdown(shCtx)
	}()

	fmt.Printf("Noether Black Widow MCP Server + Speaking Code Cockpit listening on http://%s\n", *addr)
	fmt.Printf("  MCP endpoint (Streamable HTTP): http://%s/mcp\n", *addr)
	fmt.Printf("  Speaking Code Cockpit UI:       http://%s/\n", *addr)
	fmt.Printf("  One-Way Narration SSE:          http://%s/events/narrate\n", *addr)
	fmt.Printf("  Workspace: %s | Persona: %s\n", *workspace, persona)

	if err := httpSrv.ListenAndServe(); err != nil && err != http.ErrServerClosed {
		fmt.Fprintf(os.Stderr, "mcp server error: %v\n", err)
		return 1
	}
	return 0
}
