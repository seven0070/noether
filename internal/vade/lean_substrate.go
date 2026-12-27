package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

const lsProbeTimeout = 15 * time.Second

// MathlibPin captures an optional pinned Lake / Mathlib workspace configuration
// alongside core Lean 4 toolchain metadata.
type MathlibPin struct {
	LakeDir       string `json:"lake_dir,omitempty"`
	LeanToolchain string `json:"lean_toolchain,omitempty"`
	MathlibRev    string `json:"mathlib_rev,omitempty"`
	MathlibURL    string `json:"mathlib_url,omitempty"`
	HasMathlib    bool   `json:"has_mathlib"`
	LeanPath      string `json:"lean_path,omitempty"`
}

// DomainCoverage summarizes available proof infrastructure vs. missing gaps for
// a mathematical domain under the active Lean 4 substrate.
type DomainCoverage struct {
	Domain              string   `json:"domain"`
	AvailableViaCore    []string `json:"available_via_core"`
	AvailableViaMathlib []string `json:"available_via_mathlib,omitempty"`
	MissingGaps         []string `json:"missing_gaps"`
	Status              string   `json:"status"` // "covered_core" | "covered_mathlib" | "partial" | "missing"
}

// SubstrateAuditReport captures a pinned Lean 4 / Lake substrate probe and
// domain coverage audit across Noether's core libraries and optional Mathlib.
type SubstrateAuditReport struct {
	LeanBin             string           `json:"lean_bin"`
	LakeBin             string           `json:"lake_bin,omitempty"`
	LeanVersion         string           `json:"lean_version"`
	LakeVersion         string           `json:"lake_version,omitempty"`
	ToolchainID         string           `json:"toolchain_id"` // deterministic fingerprint of lean version + optional mathlib pin
	Pin                 MathlibPin       `json:"pin"`
	PreludeDeclCount    int              `json:"prelude_decl_count"`
	LibraryDeclCount    int              `json:"library_decl_count"`
	OpenFrontierCount   int              `json:"open_frontier_count"`
	SymbolicEngineCount int              `json:"symbolic_engine_count"`
	DomainCoverage      []DomainCoverage `json:"domain_coverage"`
	AuditedAt           string           `json:"audited_at"`
}

type lsLakePackage struct {
	Name string `json:"name"`
	Rev  string `json:"rev"`
	URL  string `json:"url"`
}

type lsLakeManifest struct {
	Packages []lsLakePackage `json:"packages"`
}

// ParseLakeManifestMathlib parses a Lean 4 lake-manifest.json payload and extracts any
// pinned "mathlib" package rev & url without external dependencies.
func ParseLakeManifestMathlib(data []byte) (rev, url string, found bool, err error) {
	trimmed := strings.TrimSpace(string(data))
	if trimmed == "" {
		return "", "", false, errors.New("vade: empty lake-manifest.json payload")
	}
	var manifest lsLakeManifest
	if err := json.Unmarshal([]byte(trimmed), &manifest); err != nil {
		return "", "", false, fmt.Errorf("vade: parse lake-manifest.json: %w", err)
	}
	for _, pkg := range manifest.Packages {
		if strings.EqualFold(strings.TrimSpace(pkg.Name), "mathlib") {
			return strings.TrimSpace(pkg.Rev), strings.TrimSpace(pkg.URL), true, nil
		}
	}
	return "", "", false, nil
}

// ProbeLeanSubstrate probes the pinned Lean 4 / Lake binaries and optional Lake/Mathlib
// workspace directory (lakeDir may be empty for pure core Lean 4 mode).
// Parses `lean-toolchain` and `lake-manifest.json` (JSON packages list looking for "mathlib")
// and resolves `lake env printenv LEAN_PATH` with a 15s subprocess timeout when lakeDir != "".
func ProbeLeanSubstrate(ctx context.Context, leanBin, lakeDir string) (*SubstrateAuditReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}

	resolvedLean, err := lsResolveBinary(leanBin, "lean")
	if err != nil {
		return nil, fmt.Errorf("vade: resolve lean binary: %w", err)
	}

	leanOut, err := lsRunCmd(ctx, "", lsProbeTimeout, resolvedLean, []string{"--version"})
	if err != nil {
		return nil, fmt.Errorf("vade: probe lean --version: %w (%s)", err, strings.TrimSpace(string(leanOut)))
	}
	leanVersion := lsFirstLine(string(leanOut))
	if leanVersion == "" {
		return nil, errors.New("vade: lean --version returned empty output")
	}

	resolvedLake := lsResolveSiblingOrPath(resolvedLean, "lake")
	var lakeVersion string
	if resolvedLake != "" {
		if out, lerr := lsRunCmd(ctx, "", lsProbeTimeout, resolvedLake, []string{"--version"}); lerr == nil {
			lakeVersion = lsFirstLine(string(out))
		}
	}

	lakeDir = strings.TrimSpace(lakeDir)
	pin := MathlibPin{
		LakeDir: lakeDir,
	}

	if lakeDir != "" {
		if tcBytes, rerr := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); rerr == nil {
			pin.LeanToolchain = lsFirstLine(string(tcBytes))
		}
		manifestPath := filepath.Join(lakeDir, "lake-manifest.json")
		if mfBytes, rerr := os.ReadFile(manifestPath); rerr == nil {
			rev, url, found, perr := ParseLakeManifestMathlib(mfBytes)
			if perr != nil {
				return nil, fmt.Errorf("vade: invalid %s: %w", manifestPath, perr)
			}
			if found {
				pin.HasMathlib = true
				pin.MathlibRev = rev
				pin.MathlibURL = url
			}
		} else if !os.IsNotExist(rerr) {
			return nil, fmt.Errorf("vade: read %s: %w", manifestPath, rerr)
		}

		if resolvedLake != "" {
			if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
				if lpOut, lperr := lsRunCmd(ctx, lakeDir, lsProbeTimeout, resolvedLake, []string{"env", "printenv", "LEAN_PATH"}); lperr == nil {
					pin.LeanPath = strings.TrimSpace(string(lpOut))
				}
			}
		}
	}

	report := &SubstrateAuditReport{
		LeanBin:             resolvedLean,
		LakeBin:             resolvedLake,
		LeanVersion:         leanVersion,
		LakeVersion:         lakeVersion,
		ToolchainID:         lsComputeToolchainID(leanVersion, pin),
		Pin:                 pin,
		PreludeDeclCount:    len(NoetherPrelude()),
		LibraryDeclCount:    0,
		OpenFrontierCount:   len(OpenFrontierRegistry()),
		SymbolicEngineCount: len(SymbolicEngineNames()),
		AuditedAt:           time.Now().UTC().Format(time.RFC3339),
	}
	report.DomainCoverage = AuditLibraryCoverage(report, nil)
	return report, nil
}

// AuditLibraryCoverage builds the declaration & domain coverage audit across core Noether
// (NoetherPrelude, lib, SymbolicEngineNames, OpenFrontierRegistry) and optional Mathlib pin,
// documenting available infrastructure vs. missing gaps across:
// "real_complex_analysis", "number_theory", "algebra_geometry", "ergodic_measure",
// "combinatorics_graphs", and "adt_containers".
func AuditLibraryCoverage(report *SubstrateAuditReport, lib *LemmaLibrary) []DomainCoverage {
	prelude := NoetherPrelude()
	engines := SymbolicEngineNames()
	frontier := OpenFrontierRegistry()
	var libLemmas []VerifiedLemma
	if lib != nil {
		libLemmas = lib.All()
	}

	hasMathlib := report != nil && report.Pin.HasMathlib
	if report != nil {
		report.PreludeDeclCount = len(prelude)
		report.LibraryDeclCount = len(libLemmas)
		report.OpenFrontierCount = len(frontier)
		report.SymbolicEngineCount = len(engines)
	}

	engineSet := make(map[string]bool, len(engines))
	for _, e := range engines {
		engineSet[e] = true
	}

	preludeByDomain := lsBucketDomains(prelude)
	libByDomain := lsBucketDomains(libLemmas)

	coverage := []DomainCoverage{
		lsBuildDomainCoverage(
			"real_complex_analysis",
			hasMathlib,
			lsSelectEngines(engineSet, SymbolicEngineAnalysis, SymbolicEngineRatField),
			preludeByDomain["real_complex_analysis"],
			libByDomain["real_complex_analysis"],
			[]string{"core:Rat_interval_bounds", "core:Cauchy_rational_approximations"},
			[]string{
				"Mathlib.Analysis.SpecialFunctions",
				"Mathlib.Analysis.Complex.Basic",
				"Mathlib.Topology.MetricSpace.Basic",
				"Mathlib.MeasureTheory.Integral.Bochner",
			},
			[]string{
				"complete_real_field_R",
				"complex_analytic_functions_C",
				"metric_topological_limits",
				"riemann_lebesgue_integration",
			},
			[]string{"analytic_continuation_zeta_L_functions"},
		),
		lsBuildDomainCoverage(
			"number_theory",
			hasMathlib,
			lsSelectEngines(engineSet, SymbolicEnginePrimeNTField, SymbolicEngineGCDDescent, SymbolicEngineOrderDivDescent, SymbolicEngineQuotientRing),
			preludeByDomain["number_theory"],
			libByDomain["number_theory"],
			[]string{fmt.Sprintf("open_frontier:%d_number_theory_problems", len(frontier))},
			[]string{
				"Mathlib.Data.Nat.Prime.Basic",
				"Mathlib.NumberTheory.Primality",
				"Mathlib.NumberTheory.LSeries",
				"Mathlib.NumberTheory.ModularForms",
			},
			[]string{
				"prime_number_theorem_asymptotics",
				"dirichlet_characters_L_functions",
				"quadratic_reciprocity_general",
				"algebraic_number_fields",
			},
			[]string{"analytic_sieve_methods_selberg_bombieri"},
		),
		lsBuildDomainCoverage(
			"algebra_geometry",
			hasMathlib,
			lsSelectEngines(engineSet, SymbolicEngineAlgebraicGapCone, SymbolicEngineRatField, SymbolicEngineAlgebraList, SymbolicEngineQuotientRing),
			preludeByDomain["algebra_geometry"],
			libByDomain["algebra_geometry"],
			[]string{"core:polynomial_sos_gap_certificates"},
			[]string{
				"Mathlib.RingTheory.Ideal.Basic",
				"Mathlib.FieldTheory.Galois.Basic",
				"Mathlib.AlgebraicGeometry.Scheme",
				"Mathlib.LinearAlgebra.Matrix.Determinant",
			},
			[]string{
				"general_commutative_rings_ideals",
				"galois_theory_field_extensions",
				"algebraic_varieties_schemes",
				"homological_algebra",
			},
			[]string{"etale_cohomology_stacks"},
		),
		lsBuildDomainCoverage(
			"ergodic_measure",
			hasMathlib,
			nil,
			preludeByDomain["ergodic_measure"],
			libByDomain["ergodic_measure"],
			nil,
			[]string{
				"Mathlib.MeasureTheory.Measure.MeasureSpace",
				"Mathlib.Dynamics.Ergodic.Ergodic",
				"Mathlib.Probability.Independence.Basic",
			},
			[]string{
				"sigma_algebras_measurable_spaces",
				"lebesgue_measure_integration",
				"birkhoff_ergodic_theorem",
				"probability_spaces_martingales",
			},
			[]string{"furstenberg_correspondence_szemeredi"},
		),
		lsBuildDomainCoverage(
			"combinatorics_graphs",
			hasMathlib,
			lsSelectEngines(engineSet, SymbolicEngineCombGraph, SymbolicEngineThresholdInduction),
			preludeByDomain["combinatorics_graphs"],
			libByDomain["combinatorics_graphs"],
			[]string{"core:finite_pigeonhole_ramsey_recurrences"},
			[]string{
				"Mathlib.Combinatorics.SimpleGraph.Basic",
				"Mathlib.Combinatorics.Additive.Energy",
				"Mathlib.Combinatorics.Pigeonhole",
			},
			[]string{
				"szemeredi_regularity_lemma",
				"additive_combinatorics_freiman_balog",
				"probabilistic_method_lovasz_local",
			},
			[]string{"hypergraph_regularity_containers"},
		),
		lsBuildDomainCoverage(
			"adt_containers",
			hasMathlib,
			lsSelectEngines(engineSet, SymbolicEngineADTStruct, SymbolicEngineHOQuantifier, SymbolicEngineAlgebraList),
			preludeByDomain["adt_containers"],
			libByDomain["adt_containers"],
			[]string{"core:Init.Data.List_Array_Option_Prod_Sum", "core:inductive_structure_well_founded_recursion"},
			[]string{
				"Mathlib.Data.Finset.Basic",
				"Mathlib.Data.Fintype.Basic",
				"Mathlib.Data.Multiset.Basic",
			},
			nil,
			nil,
		),
	}

	if report != nil {
		report.DomainCoverage = coverage
	}
	return coverage
}

func lsBuildDomainCoverage(
	domain string,
	hasMathlib bool,
	engines []string,
	preludeCount int,
	libCount int,
	coreExtras []string,
	mathlibModules []string,
	coreGaps []string,
	mathlibGaps []string,
) DomainCoverage {
	availCore := make([]string, 0, len(engines)+len(coreExtras)+2)
	for _, e := range engines {
		availCore = append(availCore, "symbolic_engine:"+e)
	}
	if preludeCount > 0 {
		availCore = append(availCore, fmt.Sprintf("prelude:%d_lemmas", preludeCount))
	}
	if libCount > 0 {
		availCore = append(availCore, fmt.Sprintf("library:%d_lemmas", libCount))
	}
	availCore = append(availCore, coreExtras...)

	var availMathlib []string
	var gaps []string
	if hasMathlib {
		availMathlib = append([]string(nil), mathlibModules...)
		if len(mathlibGaps) > 0 {
			gaps = append([]string(nil), mathlibGaps...)
		} else {
			gaps = []string{}
		}
	} else {
		if len(coreGaps) > 0 {
			gaps = append([]string(nil), coreGaps...)
		} else {
			gaps = []string{}
		}
	}

	status := "missing"
	switch {
	case len(coreGaps) == 0 && len(availCore) > 0:
		status = "covered_core"
	case hasMathlib && len(availMathlib) > 0:
		status = "covered_mathlib"
	case len(availCore) > 0:
		status = "partial"
	default:
		status = "missing"
	}

	return DomainCoverage{
		Domain:              domain,
		AvailableViaCore:    availCore,
		AvailableViaMathlib: availMathlib,
		MissingGaps:         gaps,
		Status:              status,
	}
}

func lsSelectEngines(engineSet map[string]bool, names ...string) []string {
	out := make([]string, 0, len(names))
	for _, n := range names {
		if engineSet[n] {
			out = append(out, n)
		}
	}
	return out
}

func lsBucketDomains(lemmas []VerifiedLemma) map[string]int {
	counts := make(map[string]int)
	for _, l := range lemmas {
		d := strings.ToLower(strings.TrimSpace(l.Domain))
		switch {
		case strings.Contains(d, "analysis") || strings.Contains(d, "complex") || strings.Contains(d, "real"):
			counts["real_complex_analysis"]++
		case strings.Contains(d, "number") || strings.Contains(d, "prime") || strings.Contains(d, "arith") || strings.Contains(d, "nt"):
			counts["number_theory"]++
		case strings.Contains(d, "algebra") || strings.Contains(d, "poly") || strings.Contains(d, "ring") || strings.Contains(d, "geom") || strings.Contains(d, "sos") || strings.Contains(d, "rat"):
			counts["algebra_geometry"]++
		case strings.Contains(d, "ergodic") || strings.Contains(d, "measure") || strings.Contains(d, "prob"):
			counts["ergodic_measure"]++
		case strings.Contains(d, "comb") || strings.Contains(d, "graph") || strings.Contains(d, "ramsey") || strings.Contains(d, "recur"):
			counts["combinatorics_graphs"]++
		case strings.Contains(d, "adt") || strings.Contains(d, "list") || strings.Contains(d, "struct") || strings.Contains(d, "container"):
			counts["adt_containers"]++
		}
	}
	return counts
}

func lsComputeToolchainID(leanVersion string, pin MathlibPin) string {
	canonical := fmt.Sprintf(
		"v1|lean=%s|tc=%s|has_mathlib=%t|rev=%s|url=%s",
		strings.TrimSpace(leanVersion),
		strings.TrimSpace(pin.LeanToolchain),
		pin.HasMathlib,
		strings.TrimSpace(pin.MathlibRev),
		strings.TrimSpace(pin.MathlibURL),
	)
	sum := sha256.Sum256([]byte(canonical))
	tag := hex.EncodeToString(sum[:])[:16]
	if pin.HasMathlib {
		return "lean4-mathlib-" + tag
	}
	return "lean4-core-" + tag
}

func lsFirstLine(s string) string {
	norm := strings.ReplaceAll(s, "\r\n", "\n")
	for _, line := range strings.Split(norm, "\n") {
		if t := strings.TrimSpace(line); t != "" {
			return t
		}
	}
	return ""
}

func lsResolveBinary(explicit, name string) (string, error) {
	if explicit = strings.TrimSpace(explicit); explicit != "" {
		return explicit, nil
	}
	if p, err := exec.LookPath(name); err == nil {
		return p, nil
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		cand := filepath.Join(home, ".elan", "bin", name)
		if info, serr := os.Stat(cand); serr == nil && !info.IsDir() {
			return cand, nil
		}
	}
	return "", fmt.Errorf("%s binary not found in PATH or $HOME/.elan/bin", name)
}

func lsResolveSiblingOrPath(siblingBin, name string) string {
	if siblingBin != "" {
		cand := filepath.Join(filepath.Dir(siblingBin), name)
		if info, err := os.Stat(cand); err == nil && !info.IsDir() {
			return cand
		}
	}
	if p, err := lsResolveBinary("", name); err == nil {
		return p
	}
	return ""
}

func lsRunCmd(ctx context.Context, dir string, timeout time.Duration, bin string, args []string) ([]byte, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if timeout <= 0 {
		timeout = lsProbeTimeout
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	cmd := exec.CommandContext(runCtx, bin, args...)
	if dir != "" {
		cmd.Dir = dir
	}
	configureSubprocessGroup(cmd)
	cmd.WaitDelay = 3 * time.Second

	out, err := cmd.CombinedOutput()
	if errors.Is(runCtx.Err(), context.DeadlineExceeded) {
		return out, fmt.Errorf("subprocess %s timed out after %s: %w", filepath.Base(bin), timeout, context.DeadlineExceeded)
	}
	if errors.Is(runCtx.Err(), context.Canceled) {
		return out, fmt.Errorf("subprocess %s canceled: %w", filepath.Base(bin), context.Canceled)
	}
	return out, err
}
