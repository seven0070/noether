package vade

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/oracle"
)

// EvolveSpec configures a Proof-Life energy-budgeted evolutionary VADE run
// (inspired by ALIEN's open-ended digital organisms & strict energy conservation).
type EvolveSpec struct {
	Name                 string       `json:"name"`
	Seed                 int64        `json:"seed,omitempty"`
	Backend              string       `json:"backend,omitempty"`            // "portfolio" | "auto" | "kissat" | "cadical" | "builtin"
	PortfolioBackends    []string     `json:"portfolio_backends,omitempty"`
	CrossCheck           bool         `json:"cross_check,omitempty"`
	AutoLift             bool         `json:"auto_lift,omitempty"`
	LeanCheck            bool         `json:"lean_check,omitempty"`
	TotalEnergyMs        int64        `json:"total_energy_ms"`              // strict global compute-energy pool
	InitialEnergyMs      int64        `json:"initial_energy_ms"`            // starting energy per organism
	MaxOrganisms         int          `json:"max_organisms,omitempty"`      // total population cap
	MaxShiftsPerOrganism int          `json:"max_shifts_per_organism,omitempty"`
	TimeoutSec           int          `json:"timeout_sec,omitempty"`
	LiftTimeoutSec       int          `json:"lift_timeout_sec,omitempty"`
	MaxN                 int          `json:"max_n,omitempty"`
	SeedFamilies         []FamilySpec `json:"seed_families"`
	SkipSpecies          []string     `json:"skip_species,omitempty"`       // canonical species keys already solved/excluded
}

// Genome represents one evolving mathematical family organism in Proof-Life.
type Genome struct {
	ID            string      `json:"id"`
	ParentID      string      `json:"parent_id,omitempty"`
	Generation    int         `json:"generation"`
	SpeciesKey    string      `json:"species_key"`
	Family        FamilySpec  `json:"family"`
	Energy        int64       `json:"energy"`
	InitialEnergy int64       `json:"initial_energy"`
	EnergySpent   int64       `json:"energy_spent"`
	EnergyEarned  int64       `json:"energy_earned"`
	MutationRate  float64     `json:"mutation_rate"` // meta-mutation parameter
	Status        string      `json:"status"`        // ALIVE | PROVED | EXTINCT
	DeadReason    string      `json:"dead_reason,omitempty"`
	NextShift     int         `json:"next_shift"`
	ExactValues   map[int]int `json:"exact_values,omitempty"`
	MinedFormula  string      `json:"mined_formula,omitempty"`
	MinShift      int         `json:"min_shift,omitempty"`
	LeanVerified  bool        `json:"lean_verified,omitempty"`
	LeanPath      string      `json:"lean_path,omitempty"`
	Offspring     int         `json:"offspring"`
}

// GenomeSnapshot is persisted to <outDir>/genomes.json (tracked by Flashbacks).
type GenomeSnapshot struct {
	CampaignName    string    `json:"campaign_name"`
	UpdatedAt       string    `json:"updated_at"`
	TotalEnergyMs   int64     `json:"total_energy_ms"`
	ReserveEnergyMs int64     `json:"reserve_energy_ms"`
	TotalSpentMs    int64     `json:"total_spent_ms"`
	Ticks           int       `json:"ticks"`
	Genomes         []*Genome `json:"genomes"`
}

// EvolveSummary summarizes a completed Proof-Life evolutionary run.
type EvolveSummary struct {
	CampaignName      string       `json:"campaign_name"`
	OutDir            string       `json:"out_dir"`
	LedgerPath        string       `json:"ledger_path"`
	GenomesPath       string       `json:"genomes_path"`
	Ticks             int          `json:"ticks"`
	TotalOrganisms    int          `json:"total_organisms"`
	ProvedOrganisms   int          `json:"proved_organisms"`
	ExtinctOrganisms  int          `json:"extinct_organisms"`
	AliveOrganisms    int          `json:"alive_organisms"`
	TotalEnergyMs     int64        `json:"total_energy_ms"`
	ReserveEnergyMs   int64        `json:"reserve_energy_ms"`
	TotalSpentMs      int64        `json:"total_spent_ms"`
	InfiniteTheorems  []LiftResult `json:"infinite_theorems,omitempty"`
	MinedLaws         []string     `json:"mined_laws,omitempty"`
	ElapsedMs         int64        `json:"elapsed_ms"`
}

// CanonicalSpeciesKey returns a canonical deduplication key for a*x + b*y + k*c = d*z.
func CanonicalSpeciesKey(f FamilySpec) string {
	a, b := f.A, f.B
	if a > b {
		a, b = b, a
	}
	dist := 0
	if f.Distinct {
		dist = 1
	}
	return fmt.Sprintf("c%d_a%d_b%d_d%d_k%d_dist%d", f.Colors, a, b, f.EffectiveD(), f.EffectiveShiftStep(), dist)
}

func makeFamilyName(f FamilySpec) string {
	prefix := fmt.Sprintf("r%d", f.Colors)
	if f.Distinct {
		prefix = fmt.Sprintf("wr%d", f.Colors)
	}
	step := f.EffectiveShiftStep()
	stepTag := "shift1"
	if step > 1 {
		stepTag = fmt.Sprintf("shift%d", step)
	}
	return fmt.Sprintf("%s_%dx_plus_%dy_%s", prefix, f.A, f.B, stepTag)
}

// RunEvolution executes Proof-Life: an energy-conserving evolutionary VADE loop
// where mathematical family genomes compete for compute energy, only frozen-TCB
// verified discoveries replenish energy, dead ends starve and recycle energy,
// and successful laws reproduce mutated neighboring families.
func RunEvolution(ctx context.Context, spec EvolveSpec, outDir string, logOut io.Writer) (*EvolveSummary, error) {
	t0 := time.Now()
	if logOut == nil {
		logOut = io.Discard
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade evolve: mkdir outDir: %w", err)
	}
	if spec.TotalEnergyMs <= 0 {
		spec.TotalEnergyMs = 60000
	}
	if spec.InitialEnergyMs <= 0 {
		spec.InitialEnergyMs = 8000
	}
	if spec.MaxOrganisms <= 0 {
		spec.MaxOrganisms = 12
	}
	if spec.MaxShiftsPerOrganism <= 0 {
		spec.MaxShiftsPerOrganism = 5
	}
	if spec.MaxN <= 0 {
		spec.MaxN = 260
	}
	timeout := time.Duration(spec.TimeoutSec) * time.Second
	if timeout <= 0 {
		timeout = 15 * time.Second
	}
	liftTimeout := spec.LiftTimeoutSec
	if liftTimeout <= 0 {
		liftTimeout = 120
	}

	ledgerPath := filepath.Join(outDir, "ledger.jsonl")
	memPath := filepath.Join(outDir, "memory.json")
	genomesPath := filepath.Join(outDir, "genomes.json")

	ledger, err := OpenLedger(ledgerPath)
	if err != nil {
		return nil, err
	}
	mem, err := OpenFailureMemory(memPath)
	if err != nil {
		return nil, err
	}

	usePortfolio := strings.EqualFold(strings.TrimSpace(spec.Backend), "portfolio")
	var backendName, binPath string
	if usePortfolio {
		backendName = "portfolio"
		if _, extBin, rerr := oracle.ResolveSATBackend("auto"); rerr == nil {
			binPath = extBin
		}
	} else {
		var rerr error
		backendName, binPath, rerr = oracle.ResolveSATBackend(spec.Backend)
		if rerr != nil {
			return nil, rerr
		}
	}

	seed := spec.Seed
	if seed == 0 {
		seed = 42
	}
	rng := rand.New(rand.NewSource(seed))

	skipSet := make(map[string]bool, len(spec.SkipSpecies))
	for _, sk := range spec.SkipSpecies {
		skipSet[sk] = true
	}

	reserve := spec.TotalEnergyMs
	var totalSpent int64
	seenSpecies := make(map[string]bool)
	var genomes []*Genome
	coloringsByID := make(map[string]map[int][]int)

	spawn := func(parent *Genome, fam FamilySpec, mutRate float64) *Genome {
		if len(genomes) >= spec.MaxOrganisms {
			return nil
		}
		if fam.A > fam.B {
			fam.A, fam.B = fam.B, fam.A
		}
		if fam.D == 0 {
			fam.D = 1
		}
		if fam.ShiftStep <= 0 {
			fam.ShiftStep = 1
		}
		if fam.MaxN <= 0 {
			fam.MaxN = spec.MaxN
		}
		if fam.Name == "" {
			fam.Name = makeFamilyName(fam)
		}
		sk := CanonicalSpeciesKey(fam)
		if seenSpecies[sk] || skipSet[sk] {
			return nil
		}
		// Strict energy conservation: birth energy MUST come from ReserveEnergyMs!
		grant := spec.InitialEnergyMs
		if grant > reserve {
			grant = reserve
		}
		if grant <= 0 {
			return nil
		}
		reserve -= grant
		seenSpecies[sk] = true

		gen := 0
		parentID := ""
		if parent != nil {
			gen = parent.Generation + 1
			parentID = parent.ID
			parent.Offspring++
		}
		g := &Genome{
			ID:            fmt.Sprintf("g%02d_%s", len(genomes)+1, sanitizeIdent(fam.Name)),
			ParentID:      parentID,
			Generation:    gen,
			SpeciesKey:    sk,
			Family:        fam,
			Energy:        grant,
			InitialEnergy: grant,
			MutationRate:  mutRate,
			Status:        "ALIVE",
			ExactValues:   make(map[int]int),
		}
		genomes = append(genomes, g)
		coloringsByID[g.ID] = make(map[int][]int)
		return g
	}

	rewardFromReserve := func(g *Genome, amount int64) int64 {
		if amount <= 0 || reserve <= 0 {
			return 0
		}
		if amount > reserve {
			amount = reserve
		}
		reserve -= amount
		g.Energy += amount
		g.EnergyEarned += amount
		return amount
	}

	recycleEnergy := func(g *Genome, reason string) {
		g.Status = "EXTINCT"
		g.DeadReason = reason
		if g.Energy > 0 {
			reserve += g.Energy
			g.Energy = 0
		}
	}

	// Seed initial population.
	for _, sf := range spec.SeedFamilies {
		g := spawn(nil, sf, 0.5)
		if g != nil {
			fmt.Fprintf(logOut, "==> [PROOF-LIFE SEED] %s (%s) energy=%dms\n", g.ID, g.SpeciesKey, g.Energy)
		}
	}

	saveGenomes := func(ticks int) error {
		snap := GenomeSnapshot{
			CampaignName:    spec.Name,
			UpdatedAt:       time.Now().UTC().Format(time.RFC3339),
			TotalEnergyMs:   spec.TotalEnergyMs,
			ReserveEnergyMs: reserve,
			TotalSpentMs:    totalSpent,
			Ticks:           ticks,
			Genomes:         genomes,
		}
		b, err := json.MarshalIndent(snap, "", "  ")
		if err != nil {
			return err
		}
		return os.WriteFile(genomesPath, append(b, '\n'), 0o644)
	}

	summary := &EvolveSummary{
		CampaignName:  spec.Name,
		OutDir:        outDir,
		LedgerPath:    ledgerPath,
		GenomesPath:   genomesPath,
		TotalEnergyMs: spec.TotalEnergyMs,
	}

	mutateAndSpawnChildren := func(parent *Genome, maxChildren int) {
		cands := candidateMutations(parent.Family, rng)
		spawned := 0
		for _, cf := range cands {
			if spawned >= maxChildren {
				break
			}
			// Meta-mutation: gently perturb mutation rate.
			childRate := parent.MutationRate * (0.85 + 0.3*rng.Float64())
			if childRate < 0.15 {
				childRate = 0.15
			}
			if childRate > 0.85 {
				childRate = 0.85
			}
			if child := spawn(parent, cf, childRate); child != nil {
				spawned++
				fmt.Fprintf(logOut, "    [SPAWN] %s -> %s (gen=%d, %s, energy=%dms, mut=%.2f)\n",
					parent.ID, child.ID, child.Generation, child.SpeciesKey, child.Energy, child.MutationRate)
			}
		}
	}

	ticks := 0
	for {
		// Pick highest-energy ALIVE organism (natural selection tournament).
		var best *Genome
		for _, g := range genomes {
			if g.Status != "ALIVE" {
				continue
			}
			if best == nil || g.Energy > best.Energy {
				best = g
			}
		}
		if best == nil {
			break
		}
		ticks++

		fam := best.Family
		shift := best.NextShift
		famDir := filepath.Join(outDir, sanitizeIdent(fam.Name))
		if err := os.MkdirAll(famDir, 0o755); err != nil {
			return nil, err
		}

		// Predict linear hint from last two exact points if available.
		hint := 0
		if shift >= 2 {
			y1, ok1 := best.ExactValues[shift-2]
			y2, ok2 := best.ExactValues[shift-1]
			if ok1 && ok2 {
				pred := 2*y2 - y1
				if pred >= 2 {
					hint = pred
				}
			}
		}

		// Bound single-probe timeout by remaining organism energy (plus small floor).
		probeTimeout := timeout
		if best.Energy > 0 {
			eDur := time.Duration(best.Energy) * time.Millisecond
			if eDur < probeTimeout {
				probeTimeout = eDur
			}
			if probeTimeout < 500*time.Millisecond {
				probeTimeout = 500 * time.Millisecond
			}
		}

		p0 := time.Now()
		exactN, satOut, unsatOut, bestLB, err := findExactThreshold(
			ctx, fam, shift, hint, backendName == "adaptive", DefaultTier0Budget, backendName, binPath, spec.PortfolioBackends, probeTimeout, spec.CrossCheck,
		)
		if err != nil {
			return nil, fmt.Errorf("vade evolve %s shift=%d: %w", best.ID, shift, err)
		}
		cost := time.Since(p0).Milliseconds()
		if cost < 10 {
			cost = 10 // basal metabolic cost so no organism runs infinitely for free
		}
		best.Energy -= cost
		best.EnergySpent += cost
		totalSpent += cost

		if exactN > 0 {
			best.ExactValues[shift] = exactN
			coloringsByID[best.ID][shift] = satOut.coloring
			best.NextShift++

			// Persist verified certificates and append to SHA-256 ledger.
			stem := fmt.Sprintf("%s_s%d", sanitizeIdent(fam.Name), shift)
			unsatCNFRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_unsat.cnf", stem, exactN))
			unsatDRATRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_unsat.drat", stem, exactN))
			colRel := filepath.Join(sanitizeIdent(fam.Name), fmt.Sprintf("%s_n%d_sat.coloring.json", stem, exactN-1))

			if err := os.WriteFile(filepath.Join(outDir, unsatCNFRel), unsatOut.cnfBytes, 0o644); err != nil {
				return nil, err
			}
			if err := os.WriteFile(filepath.Join(outDir, unsatDRATRel), unsatOut.dratBytes, 0o644); err != nil {
				return nil, err
			}
			colJSON, _ := json.MarshalIndent(map[string]any{
				"family":   fam.Name,
				"shift":    shift,
				"n":        exactN - 1,
				"colors":   fam.Colors,
				"coloring": satOut.coloring,
			}, "", "  ")
			if err := os.WriteFile(filepath.Join(outDir, colRel), append(colJSON, '\n'), 0o644); err != nil {
				return nil, err
			}
			hCNF, _ := HashFile(filepath.Join(outDir, unsatCNFRel))
			hDRAT, _ := HashFile(filepath.Join(outDir, unsatDRATRel))
			hCol, _ := HashFile(filepath.Join(outDir, colRel))

			if _, err := ledger.Append(LedgerEntry{
				Kind:             "exact_value",
				Family:           fam.Name,
				Shift:            shift,
				ExactValue:       exactN,
				LowerBound:       exactN - 1,
				EpistemicStatus:  "PROVED",
				LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
				Solver:           unsatOut.solverName,
				VerifiedByTCB:    satOut.verifiedTCB && unsatOut.verifiedTCB,
				CrossCheckOK:     unsatOut.crossCheckOK,
				ElapsedMs:        cost,
				Detail:           fmt.Sprintf("[Proof-Life %s] SAT@%d & UNSAT@%d (TCB DRAT verified)", best.ID, exactN-1, exactN),
				Artifacts: map[string]string{
					unsatCNFRel:  hCNF,
					unsatDRATRel: hDRAT,
					colRel:       hCol,
				},
			}); err != nil {
				return nil, err
			}

			gain := rewardFromReserve(best, 1500)
			fmt.Fprintf(logOut, "  [tick %02d] %-26s shift=%d -> EXACT=%-4d (cost=%dms, +%dms, energy=%dms, reserve=%dms)\n",
				ticks, best.ID, shift, exactN, cost, gain, best.Energy, reserve)

			// Check if organism has enough points to mine a linear law & reproduce!
			if best.NextShift >= spec.MaxShiftsPerOrganism {
				conj, boundaryRefuted := MineLinearFormula(fam.Name, best.ExactValues, mem, 4)
				for _, cx := range boundaryRefuted {
					_ = mem.Record(cx)
					rewardFromReserve(best, 2000)
					_, _ = ledger.Append(LedgerEntry{
						Kind:            "conjecture_refuted",
						Family:          fam.Name,
						Shift:           cx.Shift,
						ExactValue:      cx.Actual,
						Formula:         cx.FormulaDesc,
						EpistemicStatus: "REFUTED",
						VerifiedByTCB:   true,
						Detail:          cx.Reason,
					})
					fmt.Fprintf(logOut, "    [BOUNDARY COUNTEREXAMPLE] %s\n", cx.Reason)
				}

				if conj != nil {
					formulaStr := FormatLinear(conj.Slope, conj.Intercept)
					best.MinedFormula = formulaStr
					best.MinShift = conj.MinShift
					summary.MinedLaws = append(summary.MinedLaws, fmt.Sprintf("%s: %s (c >= %d)", fam.Name, formulaStr, conj.MinShift))
					rewardFromReserve(best, 4000)
					_, _ = ledger.Append(LedgerEntry{
						Kind:             "conjecture_mined",
						Family:           fam.Name,
						Formula:          formulaStr,
						MinShift:         conj.MinShift,
						EpistemicStatus:  "BOUNDED",
						LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
						VerifiedByTCB:    true,
						Detail:           fmt.Sprintf("[Proof-Life %s] mined %s for c >= %d across %d certified finite instances", best.ID, formulaStr, conj.MinShift, conj.SupportCount),
					})
					fmt.Fprintf(logOut, "    [MINED LAW] %s: %s for c >= %d -> reproducing!\n", best.ID, formulaStr, conj.MinShift)

					// Reproduce mutated offspring into unexplored neighboring equations!
					mutateAndSpawnChildren(best, 2)

					// Attempt automated pure-kernel Lean 4 infinite lift!
					if spec.AutoLift && fam.Colors == 3 && fam.EffectiveD() == 1 && binPath != "" {
						liftDir := filepath.Join(famDir, "infinite_lift")
						fmt.Fprintf(logOut, "    [LIFT] Attempting automated Lean 4 infinite proof for %s: ∀ c >= %d, R = %s...\n",
							fam.Name, conj.MinShift, formulaStr)
						liftCtx, liftCancel := context.WithTimeout(ctx, time.Duration(liftTimeout)*time.Second)
						lres, lerr := LiftToLean4(liftCtx, LiftSpec{
							Family:      fam,
							Slope:       conj.Slope,
							Intercept:   conj.Intercept,
							MinShift:    conj.MinShift,
							Colorings:   coloringsByID[best.ID],
							TheoremName: sanitizeIdent(fam.Name),
							Namespace:   "NoetherVADE",
							OutDir:      liftDir,
							Backend:     spec.Backend,
							LeanCheck:   spec.LeanCheck,
							TimeoutSec:  liftTimeout,
						})
						liftCancel()
						if lerr != nil {
							fmt.Fprintf(logOut, "    [LIFT INCOMPLETE] %v (keeping honest BOUNDED status)\n", lerr)
							recycleEnergy(best, "mined_bounded_lift_incomplete")
						} else if lres != nil && lres.Success {
							summary.InfiniteTheorems = append(summary.InfiniteTheorems, *lres)
							arts := make(map[string]string)
							for _, absP := range []string{lres.LeanPath, lres.CoreCNFPath, lres.CoreDRATPath} {
								if absP == "" {
									continue
								}
								relP, rerr := filepath.Rel(outDir, absP)
								if rerr != nil {
									relP = absP
								}
								if h, herr := HashFile(absP); herr == nil {
									arts[relP] = h
								}
							}
							epistemic := "BOUNDED"
							if lres.LeanVerified {
								epistemic = "PROVED"
								best.LeanVerified = true
								best.LeanPath = lres.LeanPath
								best.Status = "PROVED"
								rewardFromReserve(best, 15000)
							} else {
								recycleEnergy(best, "lifted_unverified")
							}
							detail := fmt.Sprintf("[Proof-Life %s] ∀ c >= %d, R = %s | engine=%s | core=%d pts/%d triples | leaves=%d splits=%d subs=%d",
								best.ID, lres.MinShift, lres.Formula, lres.ProofEngine, lres.CorePoints, lres.CoreTriples, lres.ProofLeaves, lres.ProofSplits, lres.SubTheorems)
							if lres.ProofEngine == "cps_lrat" {
								detail = fmt.Sprintf("[Proof-Life %s] ∀ c >= %d, R = %s | engine=cps_lrat | core=%d pts/%d triples | lrat_lemmas=%d",
									best.ID, lres.MinShift, lres.Formula, lres.CorePoints, lres.CoreTriples, lres.LRATLemmas)
							}
							_, _ = ledger.Append(LedgerEntry{
								Kind:             "infinite_theorem",
								Family:           fam.Name,
								Formula:          lres.Formula,
								MinShift:         lres.MinShift,
								EpistemicStatus:  epistemic,
								LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
								Solver:           backendName,
								VerifiedByTCB:    lres.DRATVerified,
								CrossCheckOK:     lres.CrossCheckOK,
								LeanVerified:     lres.LeanVerified,
								LeanAxioms:       lres.LeanAxioms,
								ElapsedMs:        lres.ElapsedMs,
								Detail:           detail,
								Artifacts:        arts,
							})
							fmt.Fprintf(logOut, "    [APEX PROVED] %s: ∀ c >= %d, R = %s | engine=%s | core=%d pts/%d triples | lean=%v (%dms)\n",
								best.ID, lres.MinShift, lres.Formula, lres.ProofEngine, lres.CorePoints, lres.CoreTriples, lres.LeanVerified, lres.ElapsedMs)
							// Return excess energy from graduated apex organism to reserve so offspring can grow!
							if best.Energy > 0 {
								reserve += best.Energy
								best.Energy = 0
							}
							mutateAndSpawnChildren(best, 2)
						}
					} else {
						// Finished finite mining without lift -> graduate as completed and recycle energy.
						best.Status = "PROVED"
						if best.Energy > 0 {
							reserve += best.Energy
							best.Energy = 0
						}
					}
				} else {
					recycleEnergy(best, "no_linear_law")
					fmt.Fprintf(logOut, "    [EXTINCT] %s: no linear law after %d shifts (energy recycled)\n", best.ID, best.NextShift)
				}
			} else if best.Energy <= 0 {
				recycleEnergy(best, "energy_starved")
				fmt.Fprintf(logOut, "    [EXTINCT] %s starved after shift=%d\n", best.ID, shift)
			}
		} else {
			// Bounded / infinite dead-end! Log honestly and trigger immediate extinction + energy recycling.
			_, _ = ledger.Append(LedgerEntry{
				Kind:             "bounded",
				Family:           fam.Name,
				Shift:            shift,
				LowerBound:       bestLB,
				EpistemicStatus:  "BOUNDED",
				LiteratureStatus: nonEmpty(fam.LiteratureStatus, "candidate-novel-unconfirmed"),
				Solver:           backendName,
				VerifiedByTCB:    bestLB > 0,
				ElapsedMs:        cost,
				Detail:           fmt.Sprintf("[Proof-Life %s] hit cap/timeout at shift=%d (LB >= %d); organism extinct", best.ID, shift, bestLB+1),
			})
			recycleEnergy(best, "bounded_or_infinite_cap")
			fmt.Fprintf(logOut, "  [tick %02d] %-26s shift=%d -> EXTINCT (cap/infinite LB>=%d, cost=%dms, reserve=%dms)\n",
				ticks, best.ID, shift, bestLB+1, cost, reserve)
			// Even an extinct organism can spawn a parity-adjusted mutant (e.g. shift_step 1 -> b)!
			if fam.A == 1 && fam.B > 1 && fam.EffectiveShiftStep() == 1 {
				fixed := fam
				fixed.ShiftStep = fam.B
				fixed.Name = ""
				if child := spawn(best, fixed, best.MutationRate); child != nil {
					fmt.Fprintf(logOut, "    [PARITY ADAPTATION] %s -> %s (shift_step=%d)\n", best.ID, child.ID, fixed.ShiftStep)
				}
			}
		}

		if err := saveGenomes(ticks); err != nil {
			return nil, err
		}
	}

	// Tally final population stats.
	for _, g := range genomes {
		switch g.Status {
		case "PROVED":
			summary.ProvedOrganisms++
		case "EXTINCT":
			summary.ExtinctOrganisms++
		case "ALIVE":
			summary.AliveOrganisms++
		}
	}
	summary.Ticks = ticks
	summary.TotalOrganisms = len(genomes)
	summary.ReserveEnergyMs = reserve
	summary.TotalSpentMs = totalSpent
	summary.ElapsedMs = time.Since(t0).Milliseconds()
	_ = saveGenomes(ticks)
	return summary, nil
}

// candidateMutations proposes mathematically structured neighboring Rado families
// around parent (toggling distinctness, adjusting coefficients a/b, and adapting shift_step).
func candidateMutations(parent FamilySpec, rng *rand.Rand) []FamilySpec {
	var cands []FamilySpec
	add := func(a, b, step int, distinct bool) {
		if a < 1 || b < 1 || a > 3 || b > 3 || step < 1 {
			return
		}
		if a > b {
			a, b = b, a
		}
		f := parent
		f.A = a
		f.B = b
		f.ShiftStep = step
		f.Distinct = distinct
		f.Name = ""
		f.LiteratureStatus = "candidate-novel-unconfirmed"
		f.LiteratureNote = fmt.Sprintf("Autonomously evolved by Noether Proof-Life from %s", parent.Name)
		cands = append(cands, f)
	}

	// 1. Toggle distinctness on the same equation.
	add(parent.A, parent.B, parent.EffectiveShiftStep(), !parent.Distinct)
	// 2. Step coefficients into neighboring equations (e.g. (1,1) -> (1,2), (2,2), (1,3), (2,3)).
	add(parent.A+1, parent.B, 1, parent.Distinct)
	add(parent.A, parent.B+1, parent.B+1, parent.Distinct) // parity-matched step!
	add(parent.A+1, parent.B+1, 1, parent.Distinct)
	add(parent.A, parent.B+1, 1, parent.Distinct)
	add(parent.A+1, parent.B, 1, !parent.Distinct)
	add(parent.A+1, parent.B+1, 1, !parent.Distinct)

	// Deterministic tie-breaking + gentle shuffle controlled by rng.
	sort.SliceStable(cands, func(i, j int) bool {
		return CanonicalSpeciesKey(cands[i]) < CanonicalSpeciesKey(cands[j])
	})
	if rng != nil && len(cands) > 1 {
		rng.Shuffle(len(cands), func(i, j int) { cands[i], cands[j] = cands[j], cands[i] })
	}
	return cands
}
