package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"time"
)

// PendingLibraryProposal binds a chamber-ui human-gate item ID to its Lean module spec.
type PendingLibraryProposal struct {
	GateID int               `json:"gate_id"`
	Spec   LibraryModuleSpec `json:"spec"`
}

func pendingSpecsPath(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "chamber", "pending_specs.json")
}

func loadPendingSpecs(home string) ([]PendingLibraryProposal, error) {
	p := pendingSpecsPath(home)
	raw, err := os.ReadFile(p)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return []PendingLibraryProposal{}, nil
		}
		return nil, err
	}
	if len(raw) == 0 {
		return []PendingLibraryProposal{}, nil
	}
	var list []PendingLibraryProposal
	if err := json.Unmarshal(raw, &list); err != nil {
		return nil, err
	}
	return list, nil
}

func savePendingSpecs(home string, list []PendingLibraryProposal) error {
	data, err := json.MarshalIndent(list, "", "  ")
	if err != nil {
		return err
	}
	return grWriteFileAtomic(pendingSpecsPath(home), append(data, '\n'))
}

// ConvertOTLPToWireSpans converts AgentTelemetryTracer's OTLP/JSON envelope
// into wire spans for ChamberUIServer and protobuf/waterfall tools.
func ConvertOTLPToWireSpans(env OTLPResourceSpansEnvelope) []OTLPWireSpan {
	out := make([]OTLPWireSpan, 0)
	for _, rs := range env.ResourceSpans {
		svc := extractServiceAttr(rs.Resource.Attributes)
		for _, ss := range rs.ScopeSpans {
			for _, sp := range ss.Spans {
				startNS, _ := strconv.ParseUint(sp.StartTimeUnixNano, 10, 64)
				endNS, _ := strconv.ParseUint(sp.EndTimeUnixNano, 10, 64)
				out = append(out, OTLPWireSpan{
					TraceID:      sp.TraceID,
					SpanID:       sp.SpanID,
					ParentSpanID: sp.ParentSpanID,
					Name:         sp.Name,
					Service:      svc,
					Kind:         sp.Kind,
					StartNS:      startNS,
					EndNS:        endNS,
					StatusCode:   sp.Status.Code,
				})
			}
		}
	}
	return out
}

// StreamTracerToChamber bridges AgentTelemetryTracer (v39.0) directly into
// ChamberUIServer (v40.0) and broadcasts an SSE update.
func StreamTracerToChamber(tracer *AgentTelemetryTracer, srv *ChamberUIServer) int {
	if tracer == nil || srv == nil {
		return 0
	}
	wire := ConvertOTLPToWireSpans(tracer.BuildTracesEnvelope())
	if len(wire) == 0 {
		return 0
	}
	srv.mu.Lock()
	srv.spans = append(srv.spans, wire...)
	srv.mu.Unlock()
	srv.publish("otlp_stream", map[string]any{
		"trace_id": tracer.TraceID(),
		"spans":    len(wire),
		"label":    ObservationalOnlyLabel,
	})
	return len(wire)
}

// RefreshChamberFromLibrary populates ChamberUIServer's lemma explorer and
// SVG proof dependency graph directly from $NOETHER_HOME/library/current
// (and optional pinned substrate/ directory).
func RefreshChamberFromLibrary(srv *ChamberUIServer, home, lakeDir string) (int, error) {
	if srv == nil {
		return 0, errors.New("vade: chamber server required")
	}
	resolved := ResolveNoetherHome(home)
	nodes := make([]ChamberLemmaNode, 0)

	// 1. Optional pinned substrate modules (marked PINNED_SUBSTRATE).
	if lakeDir != "" {
		subDir := filepath.Join(lakeDir, "NoetherSubstrate")
		if entries, err := os.ReadDir(subDir); err == nil {
			for _, e := range entries {
				if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
					continue
				}
				name := strings.TrimSuffix(e.Name(), ".lean")
				raw, rErr := os.ReadFile(filepath.Join(subDir, e.Name()))
				if rErr != nil {
					continue
				}
				deps := extractLeanImportDeps(string(raw))
				nodes = append(nodes, ChamberLemmaNode{
					Name:      name,
					Statement: "pinned substrate module",
					Status:    "PINNED_SUBSTRATE",
					DependsOn: deps,
				})
			}
		}
	}

	// 2. Active runtime verified library modules under $NOETHER_HOME/library/current.
	status := InspectVerifiedLibrary(resolved)
	if status != nil && status.Initialized && status.ActiveLibraryHash != "" {
		modDir := filepath.Join(VerifiedLibraryRoot(resolved), "versions", status.ActiveLibraryHash, "NoetherLib")
		entries, err := os.ReadDir(modDir)
		if err != nil {
			return 0, fmt.Errorf("vade: read active library dir: %w", err)
		}
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
				continue
			}
			name := strings.TrimSuffix(e.Name(), ".lean")
			raw, rErr := os.ReadFile(filepath.Join(modDir, e.Name()))
			if rErr != nil {
				continue
			}
			deps := extractLeanImportDeps(string(raw))
			nodes = append(nodes, ChamberLemmaNode{
				Name:      name,
				Statement: "verified runtime module (" + status.ActiveLibraryHash[:12] + ")",
				Status:    "VERIFIED_LIBRARY",
				DependsOn: deps,
			})
		}
	}

	sort.Slice(nodes, func(i, j int) bool { return nodes[i].Name < nodes[j].Name })
	srv.SetLemmas(nodes)
	srv.publish("library_refresh", map[string]any{
		"modules": len(nodes),
	})
	return len(nodes), nil
}

func extractLeanImportDeps(src string) []string {
	deps := make([]string, 0)
	seen := make(map[string]bool)
	for _, line := range strings.Split(src, "\n") {
		line = strings.TrimSpace(line)
		if !strings.HasPrefix(line, "import ") {
			continue
		}
		target := strings.TrimSpace(strings.TrimPrefix(line, "import "))
		if idx := strings.LastIndexByte(target, '.'); idx >= 0 {
			target = target[idx+1:]
		}
		if target != "" && !seen[target] {
			seen[target] = true
			deps = append(deps, target)
		}
	}
	sort.Strings(deps)
	return deps
}

// EnqueueLibraryApproval queues a Lean module candidate into chamber-ui's
// persisted human-approval gate and stores its source under pending_specs.json.
func EnqueueLibraryApproval(srv *ChamberUIServer, spec LibraryModuleSpec) (ChamberGateItem, error) {
	if srv == nil {
		return ChamberGateItem{}, errors.New("vade: chamber server required")
	}
	if err := vlValidateModuleName(spec.Name); err != nil {
		return ChamberGateItem{}, err
	}
	srv.mu.Lock()
	item := ChamberGateItem{
		ID:        srv.nextGateID,
		Title:     "Promote " + spec.Name,
		Detail:    fmt.Sprintf("domain=%s receipt=%s", spec.Domain, spec.ReceiptRef),
		Status:    "PENDING",
		CreatedAt: currentRFC3339(),
	}
	srv.nextGateID++
	srv.gateItems = append(srv.gateItems, item)
	err := srv.saveGateLocked()
	srv.mu.Unlock()
	if err != nil {
		return ChamberGateItem{}, err
	}
	list, err := loadPendingSpecs(srv.home)
	if err != nil {
		return ChamberGateItem{}, err
	}
	list = append(list, PendingLibraryProposal{GateID: item.ID, Spec: spec})
	if err := savePendingSpecs(srv.home, list); err != nil {
		return ChamberGateItem{}, err
	}
	srv.publish("gate_added", item)
	return item, nil
}

// DecideLibraryApproval resolves a queued library promotion gate item.
// APPROVED triggers cold Lean 4.37.1 verification with RequireHumanApproval=true
// and HumanApproved=true, then refreshes chamber-ui's proof graph.
// REJECTED marks the gate REJECTED without touching $NOETHER_HOME/library/.
func DecideLibraryApproval(
	ctx context.Context,
	srv *ChamberUIServer,
	gateID int,
	decision string,
	home string,
	opts LibraryPromoteOptions,
) (*LibraryPromoteResult, error) {
	if srv == nil {
		return nil, errors.New("vade: chamber server required")
	}
	dec := strings.ToUpper(strings.TrimSpace(decision))
	if dec != "APPROVED" && dec != "REJECTED" {
		return nil, fmt.Errorf("vade: invalid decision %q (expected APPROVED or REJECTED)", decision)
	}
	list, err := loadPendingSpecs(home)
	if err != nil {
		return nil, err
	}
	var found *PendingLibraryProposal
	for i := range list {
		if list[i].GateID == gateID {
			cp := list[i]
			found = &cp
			break
		}
	}
	if found == nil {
		return nil, fmt.Errorf("vade: no pending library proposal for gate id %d", gateID)
	}

	var promoteRes *LibraryPromoteResult
	if dec == "APPROVED" {
		opts.RequireHumanApproval = true
		opts.HumanApproved = true
		res, pErr := PromoteLibraryModule(ctx, home, found.Spec, opts)
		if pErr != nil {
			return res, pErr
		}
		promoteRes = res
	}

	srv.mu.Lock()
	matched := false
	for i := range srv.gateItems {
		if srv.gateItems[i].ID == gateID && srv.gateItems[i].Status == "PENDING" {
			srv.gateItems[i].Status = dec
			srv.gateItems[i].DecidedAt = currentRFC3339()
			matched = true
			break
		}
	}
	var saveErr error
	if matched {
		saveErr = srv.saveGateLocked()
	}
	srv.mu.Unlock()
	if !matched {
		return promoteRes, fmt.Errorf("vade: gate item %d is not PENDING", gateID)
	}
	if saveErr != nil {
		return promoteRes, saveErr
	}
	if dec == "APPROVED" {
		_, _ = RefreshChamberFromLibrary(srv, home, opts.LakeDir)
	}
	srv.publish("gate_decided", map[string]any{"id": gateID, "decision": dec, "module": found.Spec.Name})
	return promoteRes, nil
}

func currentRFC3339() string {
	return time.Now().UTC().Format("2006-01-02T15:04:05Z07:00")
}
