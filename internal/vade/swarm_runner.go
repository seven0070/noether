package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"sync/atomic"
	"time"
)

const srReportSchema = "noether.swarm-run/v1"

// SwarmWorkItem is one disjoint synthesis/verification task assigned to a worker.
type SwarmWorkItem struct {
	ID         string `json:"id"`
	Domain     string `json:"domain"`
	ModuleName string `json:"module_name"`
	Source     string `json:"source"`
}

// SwarmWorkerTrace records execution telemetry for one completed work item.
type SwarmWorkerTrace struct {
	WorkerID        int    `json:"worker_id"`
	ItemID          string `json:"item_id"`
	Domain          string `json:"domain"`
	ModuleName      string `json:"module_name"`
	Branch          string `json:"branch"`
	WorkerSnapHash  string `json:"worker_snap_hash,omitempty"`
	Merged          bool   `json:"merged"`
	ConflictRetries int    `json:"conflict_retries"`
	NonStdAxioms    int    `json:"non_std_axioms"`
	ElapsedMs       int64  `json:"elapsed_ms"`
	Error           string `json:"error,omitempty"`
}

// SwarmRunOptions configures RunSwarmDiscovery.
type SwarmRunOptions struct {
	Home               string `json:"home,omitempty"`
	OutDir             string `json:"out_dir,omitempty"`
	LakeDir            string `json:"lake_dir,omitempty"`
	LeanBin            string `json:"lean_bin,omitempty"`
	Workers            int    `json:"workers"`
	ESMinPrime         int    `json:"es_min_prime"`
	ESCount            int    `json:"es_count"`
	CollatzMaxK        int    `json:"collatz_max_k"`
	VerifyLean         bool   `json:"verify_lean"`
	InjectConflictTest bool   `json:"inject_conflict_test,omitempty"`
	ExportBundlePath   string `json:"export_bundle_path,omitempty"`
	Tracer             *AgentTelemetryTracer
	Chamber            *ChamberUIServer
}

// SwarmRunReport summarizes a concurrent multi-branch discovery run.
type SwarmRunReport struct {
	Schema                string             `json:"schema"`
	GeneratedAt           string             `json:"generated_at"`
	Workers               int                `json:"workers"`
	TotalItems            int                `json:"total_items"`
	MergedItems           int                `json:"merged_items"`
	FailedItems           int                `json:"failed_items"`
	TotalConflictRetries  int                `json:"total_conflict_retries"`
	ActiveLibraryHash     string             `json:"active_library_hash,omitempty"`
	MainBranchHead        string             `json:"main_branch_head,omitempty"`
	NonStandardAxioms     int                `json:"non_standard_axioms"`
	LeanVerified          bool               `json:"lean_verified"`
	ExportedBundlePath    string             `json:"exported_bundle_path,omitempty"`
	ExportedBundleSHA256  string             `json:"exported_bundle_sha256,omitempty"`
	OpenConjectureCount   int                `json:"open_conjecture_count"`
	OpenConjectureHonesty bool               `json:"open_conjecture_honesty"`
	WorkerTraces          []SwarmWorkerTrace `json:"worker_traces"`
	ReportPath            string             `json:"report_path,omitempty"`
	ElapsedMs             int64              `json:"elapsed_ms"`
}

// RunSwarmDiscovery partitions disjoint Erdős–Straus p ≡ 1 (mod 4) and Collatz
// mod 2^k work items across N worker goroutines. Each worker synthesizes and
// cold-verifies onto an isolated BranchDAGStore branch and merges back into
// "main" via KernelGatedThreeWayMerge (when VerifyLean=true) or ThreeWayMerge
// (when VerifyLean=false), deterministically retrying on merge conflicts.
func RunSwarmDiscovery(ctx context.Context, opts SwarmRunOptions) (*SwarmRunReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	home := ResolveNoetherHome(opts.Home)
	workers := opts.Workers
	if workers <= 0 {
		workers = 2
	}
	if workers > 16 {
		workers = 16
	}
	esMinPrime := opts.ESMinPrime
	if esMinPrime <= 0 {
		esMinPrime = 137
	}
	esCount := opts.ESCount
	if esCount <= 0 {
		esCount = 2
	}
	collatzMaxK := opts.CollatzMaxK
	if collatzMaxK <= 0 {
		collatzMaxK = 4
	}
	if collatzMaxK < 2 {
		collatzMaxK = 2
	}

	tracer := opts.Tracer
	if tracer == nil {
		tracer = NewAgentTelemetryTracer("noether", "44.0.0", 68)
	}
	rootSpan := tracer.StartSpan("", "swarm.run", map[string]any{
		"workers":       workers,
		"es_min_prime":  esMinPrime,
		"es_count":      esCount,
		"collatz_max_k": collatzMaxK,
		"verify_lean":   opts.VerifyLean,
	})

	dag, err := InitBranchDAG(home)
	if err != nil {
		rootSpan.End(false, err.Error(), nil)
		return nil, err
	}
	if dag.Head("main") == "" {
		if st := InspectVerifiedLibrary(home); st != nil && st.Initialized {
			if _, sErr := SyncVerifiedLibraryToDAG(home, dag, "main", "swarm-run initial sync"); sErr != nil {
				rootSpan.End(false, sErr.Error(), nil)
				return nil, sErr
			}
		} else {
			if _, cErr := dag.CommitBranchSnapshot(map[string]string{}, nil, "main", "swarm-run genesis"); cErr != nil {
				rootSpan.End(false, cErr.Error(), nil)
				return nil, cErr
			}
		}
	}

	// Build disjoint, self-contained work items (prevModule="" so workers run fully in parallel).
	esSpecs, err := DiscoverESMod1Primes(esMinPrime, esCount)
	if err != nil {
		rootSpan.End(false, err.Error(), nil)
		return nil, err
	}
	items := make([]SwarmWorkItem, 0, len(esSpecs)+collatzMaxK-1)
	for _, spec := range esSpecs {
		modName, src := EmitESMod1LeanModule(spec, "")
		items = append(items, SwarmWorkItem{
			ID:         fmt.Sprintf("es_%d", spec.Prime),
			Domain:     "erdos_straus",
			ModuleName: modName,
			Source:     src,
		})
	}
	for k := 2; k <= collatzMaxK; k++ {
		lv, cErr := SynthesizeCollatzMod2kSpec(k)
		if cErr != nil {
			rootSpan.End(false, cErr.Error(), nil)
			return nil, cErr
		}
		modName, src := EmitCollatzMod2kLeanModule(lv, "")
		items = append(items, SwarmWorkItem{
			ID:         fmt.Sprintf("collatz_mod%d", lv.Modulus),
			Domain:     "collatz",
			ModuleName: modName,
			Source:     src,
		})
	}

	promoteOpts := LibraryPromoteOptions{
		LeanBin: opts.LeanBin,
		LakeDir: opts.LakeDir,
		Timeout: 90 * time.Second,
	}

	jobs := make(chan SwarmWorkItem, len(items))
	for _, it := range items {
		jobs <- it
	}
	close(jobs)

	var (
		mergeMu       sync.Mutex
		tracesMu      sync.Mutex
		conflictOnce  atomic.Bool
		traces        = make([]SwarmWorkerTrace, 0, len(items))
		mergedCount   atomic.Int64
		failedCount   atomic.Int64
		totalRetries  atomic.Int64
		nonStdTotal   atomic.Int64
		wg            sync.WaitGroup
	)

	recordTrace := func(tr SwarmWorkerTrace) {
		tracesMu.Lock()
		traces = append(traces, tr)
		tracesMu.Unlock()
	}

	for w := 1; w <= workers; w++ {
		wg.Add(1)
		go func(workerID int) {
			defer wg.Done()
			for item := range jobs {
				wStart := time.Now()
				wSpan := tracer.StartSpan(rootSpan.SpanID, "swarm.worker", map[string]any{
					"worker_id": workerID,
					"item_id":   item.ID,
					"module":    item.ModuleName,
					"domain":    item.Domain,
				})
				branch := fmt.Sprintf("worker-%d/%s", workerID, item.ID)
				tr := SwarmWorkerTrace{
					WorkerID:   workerID,
					ItemID:     item.ID,
					Domain:     item.Domain,
					ModuleName: item.ModuleName,
					Branch:     branch,
				}

				// Optional parallel pre-verification in an isolated per-worker temp home.
				if opts.VerifyLean {
					wHome, mkErr := os.MkdirTemp("", fmt.Sprintf("noether-worker-%d-*", workerID))
					if mkErr != nil {
						tr.Error = mkErr.Error()
						tr.ElapsedMs = time.Since(wStart).Milliseconds()
						wSpan.End(false, tr.Error, nil)
						failedCount.Add(1)
						recordTrace(tr)
						continue
					}
					pRes, pErr := PromoteLibraryModule(ctx, wHome, LibraryModuleSpec{
						Name:   item.ModuleName,
						Source: item.Source,
						Domain: item.Domain,
					}, promoteOpts)
					_ = os.RemoveAll(wHome)
					if pErr != nil || pRes == nil || !pRes.Promoted {
						if pErr != nil {
							tr.Error = pErr.Error()
						} else if pRes != nil {
							tr.Error = pRes.Error
						} else {
							tr.Error = "worker Lean pre-verification failed"
						}
						tr.ElapsedMs = time.Since(wStart).Milliseconds()
						wSpan.End(false, tr.Error, nil)
						failedCount.Add(1)
						recordTrace(tr)
						continue
					}
					for _, ax := range pRes.Axioms {
						if !isStandardLeanAxiom(ax) {
							tr.NonStdAxioms++
							nonStdTotal.Add(1)
						}
					}
				}

				// Fork isolated worker branch from current "main" head and commit module.
				mergeMu.Lock()
				baseHead := dag.Head("main")
				baseSnap, gErr := dag.GetSnapshot(baseHead)
				if gErr != nil {
					mergeMu.Unlock()
					tr.Error = gErr.Error()
					tr.ElapsedMs = time.Since(wStart).Milliseconds()
					wSpan.End(false, tr.Error, nil)
					failedCount.Add(1)
					recordTrace(tr)
					continue
				}
				workerSnap := make(map[string]string, len(baseSnap)+1)
				for k, v := range baseSnap {
					workerSnap[k] = v
				}
				workerSnap[item.ModuleName] = item.Source
				workerHead, cErr := dag.CommitBranchSnapshot(workerSnap, []string{baseHead}, branch, "swarm worker "+item.ID)
				if cErr != nil {
					mergeMu.Unlock()
					tr.Error = cErr.Error()
					tr.ElapsedMs = time.Since(wStart).Milliseconds()
					wSpan.End(false, tr.Error, nil)
					failedCount.Add(1)
					recordTrace(tr)
					continue
				}
				tr.WorkerSnapHash = workerHead

				// Deterministically merge back onto "main", retrying on 3-way conflict.
				const maxMergeAttempts = 3
				var resolutions map[string]string
				for attempt := 0; attempt < maxMergeAttempts; attempt++ {
					mainHead := dag.Head("main")
					if opts.InjectConflictTest && attempt == 0 && conflictOnce.CompareAndSwap(false, true) {
						mainSnap, msErr := dag.GetSnapshot(mainHead)
						if msErr == nil {
							conflictSnap := make(map[string]string, len(mainSnap)+1)
							for k, v := range mainSnap {
								conflictSnap[k] = v
							}
							conflictSnap[item.ModuleName] = item.Source + "\n-- simulated concurrent update\n"
							if newMain, nmErr := dag.CommitBranchSnapshot(conflictSnap, []string{mainHead}, "main", "injected conflict"); nmErr == nil {
								mainHead = newMain
							}
						}
					}

					var mErr error
					var conflicts []MergeConflict
					if opts.VerifyLean {
						km, kErr := KernelGatedThreeWayMerge(ctx, home, dag, mainHead, workerHead, "main", resolutions, promoteOpts)
						if km != nil && km.DAGMerge != nil && !km.DAGMerge.Merged {
							conflicts = km.DAGMerge.Conflicts
						}
						mErr = kErr
					} else {
						dm, dErr := dag.ThreeWayMerge(mainHead, workerHead, "main", resolutions)
						if dErr != nil {
							mErr = dErr
						} else if !dm.Merged {
							conflicts = dm.Conflicts
							mErr = fmt.Errorf("3-way merge conflict (%d conflicts)", len(dm.Conflicts))
						}
					}

					if mErr == nil {
						tr.Merged = true
						tr.Error = ""
						break
					}
					if len(conflicts) > 0 && attempt < maxMergeAttempts-1 {
						tr.ConflictRetries++
						totalRetries.Add(1)
						// Build deterministic resolution: worker owns item.ModuleName; keep main for any other key.
						if resolutions == nil {
							resolutions = make(map[string]string, len(conflicts))
						}
						for _, c := range conflicts {
							if c.Lemma == item.ModuleName {
								resolutions[c.Lemma] = item.Source
							} else {
								resolutions[c.Lemma] = c.Ours
							}
						}
						continue
					}
					tr.Error = mErr.Error()
					break
				}
				mergeMu.Unlock()

				tr.ElapsedMs = time.Since(wStart).Milliseconds()
				if tr.Merged {
					mergedCount.Add(1)
				} else {
					failedCount.Add(1)
				}
				wSpan.End(tr.Merged, tr.Error, map[string]any{
					"worker_id":        workerID,
					"module":           item.ModuleName,
					"conflict_retries": tr.ConflictRetries,
					"merged":           tr.Merged,
				})
				recordTrace(tr)
			}
		}(w)
	}
	wg.Wait()

	sort.Slice(traces, func(i, j int) bool {
		if traces[i].ItemID != traces[j].ItemID {
			return traces[i].ItemID < traces[j].ItemID
		}
		return traces[i].WorkerID < traces[j].WorkerID
	})

	activeHash := ""
	if st := InspectVerifiedLibrary(home); st != nil && st.Initialized {
		activeHash = st.ActiveLibraryHash
	}

	reg := NewConjectureRegistry()
	report := &SwarmRunReport{
		Schema:                srReportSchema,
		GeneratedAt:           time.Now().UTC().Format(time.RFC3339),
		Workers:               workers,
		TotalItems:            len(items),
		MergedItems:           int(mergedCount.Load()),
		FailedItems:           int(failedCount.Load()),
		TotalConflictRetries:  int(totalRetries.Load()),
		ActiveLibraryHash:     activeHash,
		MainBranchHead:        dag.Head("main"),
		NonStandardAxioms:     int(nonStdTotal.Load()),
		LeanVerified:          opts.VerifyLean,
		OpenConjectureCount:   len(reg.StatusMap()),
		OpenConjectureHonesty: reg.AllOpenUnsolved(),
		WorkerTraces:          traces,
	}

	if opts.ExportBundlePath != "" && opts.VerifyLean && report.FailedItems == 0 {
		exp, eErr := ExportAuditBundle(AuditExportOptions{
			Home:    home,
			OutPath: opts.ExportBundlePath,
			LakeDir: opts.LakeDir,
		})
		if eErr != nil {
			rootSpan.End(false, eErr.Error(), nil)
			return report, eErr
		}
		report.ExportedBundlePath = exp.OutPath
		report.ExportedBundleSHA256 = exp.Manifest.BundleSHA256
	}

	rootSpan.End(report.FailedItems == 0, "swarm discovery complete", map[string]any{
		"workers":          workers,
		"merged_items":     report.MergedItems,
		"failed_items":     report.FailedItems,
		"conflict_retries": report.TotalConflictRetries,
	})

	if opts.Chamber != nil {
		StreamTracerToChamber(tracer, opts.Chamber)
		if opts.VerifyLean {
			_, _ = RefreshChamberFromLibrary(opts.Chamber, home, opts.LakeDir)
		}
	}

	report.ElapsedMs = time.Since(start).Milliseconds()
	if opts.OutDir != "" {
		if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
			return report, err
		}
		rp := filepath.Join(opts.OutDir, "swarm-run-report.json")
		data, _ := json.MarshalIndent(report, "", "  ")
		if err := grWriteFileAtomic(rp, append(data, '\n')); err != nil {
			return report, err
		}
		report.ReportPath = rp
	}
	if report.FailedItems > 0 {
		return report, fmt.Errorf("vade: swarm-run completed with %d failed item(s)", report.FailedItems)
	}
	return report, nil
}
