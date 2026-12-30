package vade

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	fsLedgerSchema = "noether.frontier-coverage/v1"
	fsReportSchema = "noether.frontier-synth/v1"
	fsGenesisPrev  = "0000000000000000000000000000000000000000000000000000000000000000"
)

// ---------------------------------------------------------------- Erdős–Straus p ≡ 1 (mod 4) synthesizer

// ESMod1Divisor stores a Mordell-mod-1 factorization B = D * E with D ≡ 2 (mod 3),
// covering the infinite residue class n ≡ Residue (mod p) (intersected with n ≡ 1 mod 3).
type ESMod1Divisor struct {
	D       int `json:"d"`
	E       int `json:"e"`
	Residue int `json:"residue"`
}

// ESMod1PrimeSpec holds the discovered parametric proof witness for a prime p ≡ 1 (mod 4).
type ESMod1PrimeSpec struct {
	Prime          int             `json:"prime"`
	B              int             `json:"b"`
	Mod3           int             `json:"mod3"`
	WitnessX       int             `json:"witness_x"`
	WitnessY       int             `json:"witness_y"`
	WitnessZ       int             `json:"witness_z"`
	Divisors       []ESMod1Divisor `json:"divisors"`
	CoveredClasses int             `json:"covered_classes"`
}

// ExactCoverageRatio reports exact rational covering density computed via math/big.Rat.
type ExactCoverageRatio struct {
	UncoveredRat  string  `json:"uncovered_rat"`
	CoveredRat    string  `json:"covered_rat"`
	CoveredPct    float64 `json:"covered_pct"`
	ModulusDigits int     `json:"modulus_digits"`
}

// DiscoverESMod1Primes searches primes p >= minPrime with p ≡ 1 (mod 4) that have
// at least one Mordell-mod-1 divisor d | B (where 3p + 1 = 4B, d ≡ 2 mod 3) and
// a verified exact Egyptian triple (x, y, z) for 4/p.
func DiscoverESMod1Primes(minPrime, count int) ([]ESMod1PrimeSpec, error) {
	if minPrime < 5 {
		minPrime = 5
	}
	if count <= 0 {
		return nil, errors.New("vade: es-count must be >= 1")
	}
	out := make([]ESMod1PrimeSpec, 0, count)
	for p := minPrime; len(out) < count; p++ {
		if p > minPrime+200000 {
			return nil, fmt.Errorf("vade: exceeded search bound before finding %d primes from %d", count, minPrime)
		}
		if p%4 != 1 || p%3 == 0 || !ptIsPrime(p) {
			continue
		}
		b := (3*p + 1) / 4
		divs := ptDivisors(b)
		seenRes := map[int]bool{0: true}
		chosen := make([]ESMod1Divisor, 0)
		for _, d := range divs {
			if d%3 != 2 || d <= 0 || b%d != 0 {
				continue
			}
			e := b / d
			res := (p - (d % p)) % p
			if seenRes[res] {
				continue
			}
			seenRes[res] = true
			chosen = append(chosen, ESMod1Divisor{D: d, E: e, Residue: res})
		}
		if len(chosen) == 0 {
			continue
		}
		sort.Slice(chosen, func(i, j int) bool { return chosen[i].Residue < chosen[j].Residue })
		x, y, z, err := fsFindESWitness(p)
		if err != nil {
			continue
		}
		if !ptVerifyESWitness(p, x, y, z) {
			continue
		}
		out = append(out, ESMod1PrimeSpec{
			Prime:          p,
			B:              b,
			Mod3:           p % 3,
			WitnessX:       x,
			WitnessY:       y,
			WitnessZ:       z,
			Divisors:       chosen,
			CoveredClasses: 1 + len(chosen),
		})
	}
	return out, nil
}

// fsFindESWitness searches for a compact positive integer solution (x, y, z) to
// 4*x*y*z = p*(y*z + x*z + x*y) for any prime p >= 5 (including p ≡ 1 mod 4).
func fsFindESWitness(p int) (int, int, int, error) {
	if p < 5 {
		return 0, 0, 0, fmt.Errorf("vade: p must be >= 5, got %d", p)
	}
	xStart := p/4 + 1
	for x := xStart; x <= p; x++ {
		num := 4*x - p
		if num <= 0 {
			continue
		}
		px := int64(p) * int64(x)
		yMin := int(px/int64(num)) + 1
		yMax := int((2*px)/int64(num)) + 2
		for y := yMin; y <= yMax; y++ {
			den := int64(num)*int64(y) - px
			if den <= 0 {
				continue
			}
			pxy := px * int64(y)
			if pxy%den == 0 {
				z64 := pxy / den
				if z64 >= int64(y) && z64 <= int64(1<<30) {
					z := int(z64)
					if ptVerifyESWitness(p, x, y, z) {
						return x, y, z, nil
					}
				}
			}
		}
	}
	return 0, 0, 0, fmt.Errorf("vade: no compact ES witness found for p=%d", p)
}

// EmitESMod1LeanModule generates a pure-core Lean 4.37.1 module SynthESMod<p>
// importing pinned NoetherSubstrate.MordellMod1 (and optional previous module).
func EmitESMod1LeanModule(spec ESMod1PrimeSpec, prevModule string) (string, string) {
	p := spec.Prime
	modName := fmt.Sprintf("SynthESMod%d", p)
	var sb strings.Builder
	sb.WriteString("import NoetherSubstrate.MordellErdosStraus\n")
	sb.WriteString("import NoetherSubstrate.MordellExtended\n")
	sb.WriteString("import NoetherSubstrate.MordellMod1\n")
	if prevModule != "" {
		fmt.Fprintf(&sb, "import NoetherLib.%s\n", prevModule)
	}
	sb.WriteString("\nopen NoetherSubstrate.MordellErdosStraus\n")
	sb.WriteString("open NoetherSubstrate.MordellExtended\n")
	sb.WriteString("open NoetherSubstrate.MordellMod1\n\n")

	fmt.Fprintf(&sb, "theorem es_synth_mod%d_0 (n : Nat) (hn : n ≥ 2) (h : n %% %d = 0) : ErdosStraus n := by\n", p, p)
	fmt.Fprintf(&sb, "  have hp : ErdosStraus %d := ⟨%d, %d, %d, by omega, by omega, by omega, rfl⟩\n",
		p, spec.WitnessX, spec.WitnessY, spec.WitnessZ)
	fmt.Fprintf(&sb, "  have heq : n = %d * (n / %d) := by omega\n", p, p)
	sb.WriteString("  rw [heq]\n")
	fmt.Fprintf(&sb, "  exact erdos_straus_mul %d (n / %d) (by omega) hp\n\n", p, p)

	hp3Proof := "Or.inl rfl"
	if spec.Mod3 == 2 {
		hp3Proof = "Or.inr rfl"
	}
	disj := []string{fmt.Sprintf("n %% %d = 0", p)}
	cases := []string{fmt.Sprintf("h0")}
	calls := []string{fmt.Sprintf("es_synth_mod%d_0 n hn h0", p)}
	for _, dv := range spec.Divisors {
		fmt.Fprintf(&sb, "theorem es_synth_mod%d_r%d (n : Nat) (hn : n ≥ 2) (hn3 : n %% 3 = 1) (h : n %% %d = %d) : ErdosStraus n :=\n",
			p, dv.Residue, p, dv.Residue)
		fmt.Fprintf(&sb, "  erdos_straus_mordell_mod1_family %d %d %d %d n rfl (%s) rfl (by omega) (by omega) rfl hn3 (by omega) hn\n\n",
			p, spec.B, dv.D, dv.E, hp3Proof)
		disj = append(disj, fmt.Sprintf("n %% %d = %d", p, dv.Residue))
		hname := fmt.Sprintf("hr%d", dv.Residue)
		cases = append(cases, hname)
		calls = append(calls, fmt.Sprintf("es_synth_mod%d_r%d n hn hn3 %s", p, dv.Residue, hname))
	}

	fmt.Fprintf(&sb, "theorem es_synth_mod%d_covered (n : Nat) (hn : n ≥ 2) (hn3 : n %% 3 = 1)\n", p)
	fmt.Fprintf(&sb, "    (h : %s) : ErdosStraus n := by\n", strings.Join(disj, " ∨ "))
	if len(cases) == 1 {
		fmt.Fprintf(&sb, "  exact %s\n", calls[0])
	} else {
		fmt.Fprintf(&sb, "  rcases h with %s\n", strings.Join(cases, " | "))
		for _, c := range calls {
			fmt.Fprintf(&sb, "  · exact %s\n", c)
		}
	}
	return modName, sb.String()
}

// ComputeBase30TowerUncoveredRat dynamically computes the exact big.Rat uncovered
// fraction of the v37.0 30-prime Mordell tower (base 840 + 20 mod-3 + 10 mod-1 primes).
func ComputeBase30TowerUncoveredRat() (*big.Rat, *big.Int) {
	totalMod := big.NewInt(fdBaseModulus)
	uncov := big.NewInt(fdBaseUncoveredCount)

	for _, p := range DefaultDeepPrimeTowerPrimes() {
		b := (p + 1) / 4
		resSet := map[int]bool{0: true}
		for _, d := range fdDivisors(b) {
			resSet[p-d] = true
		}
		totalMod.Mul(totalMod, big.NewInt(int64(p)))
		uncov.Mul(uncov, big.NewInt(int64(p-len(resSet))))
	}
	for _, p := range DefaultMod1PrimeTowerPrimes() {
		b := (3*p + 1) / 4
		resSet := map[int]bool{0: true}
		for _, d := range ptDivisors(b) {
			if d%3 == 2 {
				resSet[(p-(d%p))%p] = true
			}
		}
		totalMod.Mul(totalMod, big.NewInt(int64(p)))
		uncov.Mul(uncov, big.NewInt(int64(p-len(resSet))))
	}
	return new(big.Rat).SetFrac(uncov, totalMod), totalMod
}

// ComputeExactESCoverage returns both standalone newly-verified Mordell-base coverage
// and combined 30-prime + newly-verified coverage using exact math/big.Rat arithmetic.
func ComputeExactESCoverage(verified []ESMod1PrimeSpec) (standalone ExactCoverageRatio, combined ExactCoverageRatio) {
	sMod := big.NewInt(fdBaseModulus)
	sUnc := big.NewInt(fdBaseUncoveredCount)
	cRat, cMod := ComputeBase30TowerUncoveredRat()
	cModCopy := new(big.Int).Set(cMod)

	for _, sp := range verified {
		pBig := big.NewInt(int64(sp.Prime))
		rem := int64(sp.Prime - sp.CoveredClasses)
		if rem < 0 {
			rem = 0
		}
		factor := big.NewRat(rem, int64(sp.Prime))
		sMod.Mul(sMod, pBig)
		sUnc.Mul(sUnc, big.NewInt(rem))
		cRat.Mul(cRat, factor)
		cModCopy.Mul(cModCopy, pBig)
	}

	sRat := new(big.Rat).SetFrac(sUnc, sMod)
	one := big.NewRat(1, 1)
	sCov := new(big.Rat).Sub(one, sRat)
	cCov := new(big.Rat).Sub(one, cRat)

	sPct, _ := new(big.Rat).Mul(sCov, big.NewRat(100, 1)).Float64()
	cPct, _ := new(big.Rat).Mul(cCov, big.NewRat(100, 1)).Float64()

	standalone = ExactCoverageRatio{
		UncoveredRat:  sRat.RatString(),
		CoveredRat:    sCov.RatString(),
		CoveredPct:    math.Round(sPct*1e6) / 1e6,
		ModulusDigits: len(sMod.String()),
	}
	combined = ExactCoverageRatio{
		UncoveredRat:  cRat.RatString(),
		CoveredRat:    cCov.RatString(),
		CoveredPct:    math.Round(cPct*1e6) / 1e6,
		ModulusDigits: len(cModCopy.String()),
	}
	return standalone, combined
}

// ---------------------------------------------------------------- Collatz mod 2^k descent synthesizer

// CollatzResidueCert certifies that every n ≡ Residue (mod Modulus) with n ≥ MinN
// drops strictly below n after Steps applications of collatzStep.
type CollatzResidueCert struct {
	Modulus int    `json:"modulus"`
	Residue int    `json:"residue"`
	Steps   int    `json:"steps"`
	MinN    int    `json:"min_n"`
	Trace   []bool `json:"trace"` // true = even (/2), false = odd (3n+1)
}

// CollatzMod2kSpec summarizes exact Terras stopping-time coverage at modulus 2^k.
type CollatzMod2kSpec struct {
	K            int                  `json:"k"`
	Modulus      int                  `json:"modulus"`
	TotalCovered int                  `json:"total_covered"`
	NewAtLevel   int                  `json:"new_at_level"`
	CoveredRat   string               `json:"covered_rat"`
	CoveredPct   float64              `json:"covered_pct"`
	NewCerts     []CollatzResidueCert `json:"new_certs"`
}

func findCollatzDescent(mod, r, maxSteps int) (CollatzResidueCert, bool) {
	// Track affine representation n_t = (a * q + b) where n_0 = mod * q + r.
	a := int64(mod)
	b := int64(r)
	trace := make([]bool, 0, maxSteps)
	for step := 1; step <= maxSteps; step++ {
		if a%2 != 0 {
			// Parity depends on q mod 2 — undecided at modulus mod.
			return CollatzResidueCert{}, false
		}
		if b%2 == 0 {
			a /= 2
			b /= 2
			trace = append(trace, true)
		} else {
			a *= 3
			b = 3*b + 1
			trace = append(trace, false)
		}
		if a < int64(mod) {
			// We need a*q + b < mod*q + r <=> b - r < (mod - a)*q.
			diff := int64(mod) - a
			var minQ int64
			if b >= int64(r) {
				minQ = (b-int64(r))/diff + 1
			}
			minN := int(int64(mod)*minQ + int64(r))
			if minN < 2 {
				minN = 2
			}
			return CollatzResidueCert{
				Modulus: mod,
				Residue: r,
				Steps:   step,
				MinN:    minN,
				Trace:   trace,
			}, true
		}
	}
	return CollatzResidueCert{}, false
}

// SynthesizeCollatzMod2kSpec computes exact Terras stopping-time residue certificates
// at modulus 2^k, separating newly covered classes from those already covered at k-1.
func SynthesizeCollatzMod2kSpec(k int) (CollatzMod2kSpec, error) {
	if k < 2 || k > 10 {
		return CollatzMod2kSpec{}, fmt.Errorf("vade: collatz k must be in [2..10], got %d", k)
	}
	mod := 1 << k
	prevMod := 1 << (k - 1)
	maxSteps := 2 * k

	prevCovered := make(map[int]bool, prevMod)
	if k > 1 {
		for r := 0; r < prevMod; r++ {
			if _, ok := findCollatzDescent(prevMod, r, 2*(k-1)); ok {
				prevCovered[r] = true
			}
		}
	}

	totalCov := 0
	newCerts := make([]CollatzResidueCert, 0)
	for r := 0; r < mod; r++ {
		cert, ok := findCollatzDescent(mod, r, maxSteps)
		if !ok {
			continue
		}
		totalCov++
		if !prevCovered[r%prevMod] {
			newCerts = append(newCerts, cert)
		}
	}
	rat := big.NewRat(int64(totalCov), int64(mod))
	pct, _ := new(big.Rat).Mul(rat, big.NewRat(100, 1)).Float64()
	return CollatzMod2kSpec{
		K:            k,
		Modulus:      mod,
		TotalCovered: totalCov,
		NewAtLevel:   len(newCerts),
		CoveredRat:   rat.RatString(),
		CoveredPct:   math.Round(pct*1e4) / 1e4,
		NewCerts:     newCerts,
	}, nil
}

func nestedCollatzExpr(steps int) string {
	expr := "n"
	for i := 0; i < steps; i++ {
		expr = "synthCollatzStep (" + expr + ")"
	}
	return expr
}

// EmitCollatzMod2kLeanModule generates a warning-free pure-core Lean 4.37.1 module
// SynthCollatzMod<2^k> proving every newly covered descent class at level k.
func EmitCollatzMod2kLeanModule(spec CollatzMod2kSpec, prevModule string) (string, string) {
	modName := fmt.Sprintf("SynthCollatzMod%d", spec.Modulus)
	var sb strings.Builder
	if prevModule != "" {
		fmt.Fprintf(&sb, "import NoetherLib.%s\n\n", prevModule)
		fmt.Fprintf(&sb, "theorem collatz_synth_mod%d_lift (n r : Nat) (h : n %% %d = r) : n %% %d = r %% %d := by omega\n\n",
			spec.Modulus, spec.Modulus, spec.Modulus/2, spec.Modulus/2)
	} else {
		sb.WriteString("def synthCollatzStep (n : Nat) : Nat :=\n  if n % 2 = 0 then n / 2 else 3 * n + 1\n\n")
	}

	for _, c := range spec.NewCerts {
		fmt.Fprintf(&sb, "theorem collatz_synth_mod%d_r%d (n : Nat) (h : n %% %d = %d) (_hmin : n ≥ %d) :\n",
			c.Modulus, c.Residue, c.Modulus, c.Residue, c.MinN)
		fmt.Fprintf(&sb, "    %s < n := by\n", nestedCollatzExpr(c.Steps))
		fmt.Fprintf(&sb, "  let q := n / %d\n", c.Modulus)
		fmt.Fprintf(&sb, "  have hq : n = %d * q + %d := by omega\n", c.Modulus, c.Residue)
		fmt.Fprintf(&sb, "  rw [hq]\n")
		a := int64(c.Modulus)
		b := int64(c.Residue)
		curExpr := fmt.Sprintf("%d * q + %d", a, b)
		rwList := make([]string, 0, len(c.Trace))
		for i, isEven := range c.Trace {
			var nextA, nextB int64
			if isEven {
				nextA, nextB = a/2, b/2
			} else {
				nextA, nextB = 3*a, 3*b+1
			}
			nextExpr := fmt.Sprintf("%d * q + %d", nextA, nextB)
			fmt.Fprintf(&sb, "  have h%d : synthCollatzStep (%s) = %s := by unfold synthCollatzStep; split <;> omega\n",
				i+1, curExpr, nextExpr)
			rwList = append(rwList, fmt.Sprintf("h%d", i+1))
			a, b, curExpr = nextA, nextB, nextExpr
		}
		fmt.Fprintf(&sb, "  rw [%s]\n", strings.Join(rwList, ", "))
		sb.WriteString("  omega\n\n")
	}
	if len(spec.NewCerts) == 0 {
		fmt.Fprintf(&sb, "theorem collatz_synth_mod%d_noop : (0 : Nat) = 0 := rfl\n", spec.Modulus)
	}
	return modName, sb.String()
}

// ---------------------------------------------------------------- Unified Frontier Coverage Ledger

// FrontierSynthOptions configures RunFrontierSynthesis.
type FrontierSynthOptions struct {
	Home           string
	OutDir         string
	LakeDir        string
	LeanBin        string
	ESMinPrime     int
	ESCount        int
	ESTypeIIPrimes []int
	CollatzMaxK    int
	SieveCount     int
	VerifyLean     bool
	Tracer         *AgentTelemetryTracer
	Chamber        *ChamberUIServer
}

// FrontierCoverageEntry is one SHA-256 hash-chained row in frontier_coverage.jsonl.
type FrontierCoverageEntry struct {
	Seq                     int                 `json:"seq"`
	Timestamp               string              `json:"timestamp"`
	ActiveLibraryHash       string              `json:"active_library_hash,omitempty"`
	ESPrimes                []int               `json:"es_primes"`
	ESVerifiedModules       []string            `json:"es_verified_modules"`
	ESTypeIIPrimes          []int               `json:"es_type2_primes,omitempty"`
	ESTypeIIVerifiedModules []string            `json:"es_type2_verified_modules,omitempty"`
	ESStandaloneCoverage    ExactCoverageRatio  `json:"es_standalone_coverage"`
	ESTowerCombined         ExactCoverageRatio  `json:"es_tower_combined"`
	CollatzMaxK             int                 `json:"collatz_max_k"`
	CollatzModulus          int                 `json:"collatz_modulus"`
	CollatzCoveredClasses   int                 `json:"collatz_covered_classes"`
	CollatzCoveredPct       float64             `json:"collatz_covered_pct"`
	CollatzVerifiedModules  []string            `json:"collatz_verified_modules"`
	SievePrimes             []int               `json:"sieve_primes,omitempty"`
	SieveVerifiedModules    []string            `json:"sieve_verified_modules,omitempty"`
	SieveCoverage           *ExactCoverageRatio `json:"sieve_coverage,omitempty"`
	LeanVerified            bool                `json:"lean_verified"`
	NonStandardAxioms       int                 `json:"non_standard_axioms"`
	OpenConjectureCount     int                 `json:"open_conjecture_count"`
	OpenConjectureHonesty   bool                `json:"open_conjecture_honesty"`
	PrevHash                string              `json:"prev_hash"`
	EntryHash               string              `json:"entry_hash"`
	SignerKeyID             string              `json:"signer_key_id,omitempty"`
	SignerPub               string              `json:"signer_pub,omitempty"`
	Signature               string              `json:"signature,omitempty"`
}

// FrontierSynthReport wraps the synthesis output and sealed ledger entry.
type FrontierSynthReport struct {
	Schema        string                `json:"schema"`
	GeneratedAt   string                `json:"generated_at"`
	ESSpecs       []ESMod1PrimeSpec     `json:"es_specs"`
	ESTypeIISpecs []ESTypeIIPrimeSpec   `json:"es_type2_specs,omitempty"`
	CollatzLevels []CollatzMod2kSpec    `json:"collatz_levels"`
	SieveSpec     *SieveFrontierSpec    `json:"sieve_spec,omitempty"`
	LedgerEntry   FrontierCoverageEntry `json:"ledger_entry"`
	LedgerPath    string                `json:"ledger_path"`
	DAGSyncHash   string                `json:"dag_sync_hash,omitempty"`
	ReportPath    string                `json:"report_path,omitempty"`
}

func computeCoverageEntryHash(e FrontierCoverageEntry) string {
	cp := e
	cp.EntryHash = ""
	raw, _ := json.Marshal(cp)
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}

func coverageLedgerPath(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "ledger", "frontier_coverage.jsonl")
}

// VerifyFrontierCoverageLedger checks the full SHA-256 hash chain of frontier_coverage.jsonl.
func VerifyFrontierCoverageLedger(home string) (int, bool, error) {
	path := coverageLedgerPath(home)
	f, err := os.Open(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return 0, true, nil
		}
		return 0, false, err
	}
	defer f.Close()

	prev := fsGenesisPrev
	count := 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var e FrontierCoverageEntry
		if err := json.Unmarshal([]byte(line), &e); err != nil {
			return count, false, fmt.Errorf("vade: corrupt ledger line %d: %w", count+1, err)
		}
		if e.PrevHash != prev || e.EntryHash != computeCoverageEntryHash(e) {
			return count, false, fmt.Errorf("vade: ledger hash chain broken at seq=%d", e.Seq)
		}
		if err := verifyCoverageLedgerEntrySignature(e); err != nil {
			return count, false, fmt.Errorf("vade: coverage ledger signature invalid at seq=%d: %w", e.Seq, err)
		}
		prev = e.EntryHash
		count++
	}
	if err := sc.Err(); err != nil {
		return count, false, err
	}
	return count, true, nil
}

func appendCoverageLedgerEntry(home string, e FrontierCoverageEntry) (FrontierCoverageEntry, string, error) {
	path := coverageLedgerPath(home)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return e, path, err
	}
	prev := fsGenesisPrev
	seq := 1
	if raw, err := os.ReadFile(path); err == nil {
		lines := strings.Split(strings.TrimSpace(string(raw)), "\n")
		for _, ln := range lines {
			ln = strings.TrimSpace(ln)
			if ln == "" {
				continue
			}
			var old FrontierCoverageEntry
			if json.Unmarshal([]byte(ln), &old) == nil && old.EntryHash != "" {
				prev = old.EntryHash
				seq = old.Seq + 1
			}
		}
	}
	e.Seq = seq
	e.PrevHash = prev
	if err := maybeSignCoverageLedgerEntry(home, &e); err != nil {
		return e, path, err
	}
	e.EntryHash = computeCoverageEntryHash(e)
	line, err := json.Marshal(e)
	if err != nil {
		return e, path, err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return e, path, err
	}
	defer f.Close()
	if _, err := f.Write(append(line, '\n')); err != nil {
		return e, path, err
	}
	return e, path, nil
}

// RunFrontierSynthesis runs both parametric synthesizers (Erdős–Straus p ≡ 1 mod 4
// and Collatz mod 2^k), optionally cold-verifies and compounds all emitted Lean 4.37.1
// modules inside $NOETHER_HOME/library/, syncs to BranchDAGStore, appends a SHA-256
// hash-chained FrontierCoverageEntry, and streams OTLP/graph updates if attached.
func RunFrontierSynthesis(ctx context.Context, opts FrontierSynthOptions) (*FrontierSynthReport, error) {
	home := ResolveNoetherHome(opts.Home)
	if opts.ESMinPrime <= 0 {
		opts.ESMinPrime = 137
	}
	if opts.ESCount <= 0 {
		opts.ESCount = 2
	}
	if opts.CollatzMaxK <= 0 {
		opts.CollatzMaxK = 5
	}
	tracer := opts.Tracer
	if tracer == nil {
		tracer = NewAgentTelemetryTracer("noether", "43.0.0", 67)
	}
	rootSpan := tracer.StartSpan("", "frontier.synth", map[string]any{
		"es_min_prime":  opts.ESMinPrime,
		"es_count":      opts.ESCount,
		"collatz_max_k": opts.CollatzMaxK,
		"verify_lean":   opts.VerifyLean,
	})

	esSpecs, err := DiscoverESMod1Primes(opts.ESMinPrime, opts.ESCount)
	if err != nil {
		rootSpan.End(false, err.Error(), nil)
		return nil, err
	}
	colLevels := make([]CollatzMod2kSpec, 0)
	for k := 2; k <= opts.CollatzMaxK; k++ {
		lv, err := SynthesizeCollatzMod2kSpec(k)
		if err != nil {
			rootSpan.End(false, err.Error(), nil)
			return nil, err
		}
		colLevels = append(colLevels, lv)
	}

	esVerified := make([]ESMod1PrimeSpec, 0, len(esSpecs))
	esModules := make([]string, 0, len(esSpecs))
	colModules := make([]string, 0, len(colLevels))
	nonStdAxioms := 0
	promoteOpts := LibraryPromoteOptions{
		LeanBin: opts.LeanBin,
		LakeDir: opts.LakeDir,
		Timeout: 90 * time.Second,
	}

	batch := make([]LibraryModuleSpec, 0, len(esSpecs)+len(colLevels)+len(opts.ESTypeIIPrimes)+opts.SieveCount+2)
	prevESMod := ""
	for _, spec := range esSpecs {
		modName, src := EmitESMod1LeanModule(spec, prevESMod)
		if opts.VerifyLean {
			batch = append(batch, LibraryModuleSpec{
				Name:   modName,
				Source: src,
				Domain: "erdos_straus",
			})
			esModules = append(esModules, modName)
			prevESMod = modName
		}
		esVerified = append(esVerified, spec)
	}

	prevColMod := ""
	for _, lv := range colLevels {
		modName, src := EmitCollatzMod2kLeanModule(lv, prevColMod)
		if opts.VerifyLean {
			batch = append(batch, LibraryModuleSpec{
				Name:   modName,
				Source: src,
				Domain: "collatz",
			})
			colModules = append(colModules, modName)
			prevColMod = modName
		}
	}

	// Optional Type-II Salez–Mordell primes (cracking p = 137+ without touching substrate/).
	typeIISpecs := make([]ESTypeIIPrimeSpec, 0, len(opts.ESTypeIIPrimes))
	typeIIModules := make([]string, 0, len(opts.ESTypeIIPrimes)+1)
	if len(opts.ESTypeIIPrimes) > 0 {
		for _, p := range opts.ESTypeIIPrimes {
			sp2, t2Err := SynthesizeESTypeIIPrime(p)
			if t2Err != nil {
				rootSpan.End(false, t2Err.Error(), nil)
				return nil, t2Err
			}
			typeIISpecs = append(typeIISpecs, sp2)
		}
		if opts.VerifyLean {
			baseName, baseSrc := EmitMordellTypeIILeanModule()
			batch = append(batch, LibraryModuleSpec{
				Name:   baseName,
				Source: baseSrc,
				Domain: "erdos_straus_type2",
			})
			typeIIModules = append(typeIIModules, baseName)
			for _, sp2 := range typeIISpecs {
				modName, src := EmitESTypeIILeanModule(sp2)
				batch = append(batch, LibraryModuleSpec{
					Name:   modName,
					Source: src,
					Domain: "erdos_straus_type2",
				})
				typeIIModules = append(typeIIModules, modName)
			}
		}
	}

	// Optional third frontier: modular prime-sieve composite helpers.
	var sieveSpec *SieveFrontierSpec
	var sieveModules []string
	if opts.SieveCount > 0 {
		sPrimes := DefaultSievePrimes(opts.SieveCount)
		sc := ComputeExactSieveCoverage(sPrimes)
		sieveSpec = &sc
		if opts.VerifyLean {
			baseName, baseSrc := EmitSieveBaseLeanModule()
			batch = append(batch, LibraryModuleSpec{
				Name:   baseName,
				Source: baseSrc,
				Domain: "prime_sieve",
			})
			sieveModules = append(sieveModules, baseName)
			for _, p := range sPrimes {
				modName, src := EmitSievePrimeLeanModule(p)
				batch = append(batch, LibraryModuleSpec{
					Name:   modName,
					Source: src,
					Domain: "prime_sieve",
				})
				sieveModules = append(sieveModules, modName)
			}
		}
	}

	if opts.VerifyLean && len(batch) > 0 {
		res, pErr := PromoteLibraryBatch(ctx, home, batch, promoteOpts)
		if pErr != nil || res == nil || !res.Promoted {
			rootSpan.End(false, "frontier batch promote failed", nil)
			return nil, fmt.Errorf("vade: promote frontier batch failed: %w", pErr)
		}
		for _, ax := range res.Axioms {
			if !isStandardLeanAxiom(ax) {
				nonStdAxioms++
			}
		}
	}

	standalone, combined := ComputeExactESCoverage(esVerified)
	if len(typeIISpecs) > 0 {
		combined = ComputeExactESCombinedWithTypeII(esVerified, typeIISpecs)
	}
	esPrimes := make([]int, len(esVerified))
	for i, s := range esVerified {
		esPrimes[i] = s.Prime
	}
	typeIIPrimeIDs := make([]int, len(typeIISpecs))
	for i, s := range typeIISpecs {
		typeIIPrimeIDs[i] = s.Prime
	}
	var sieveCov *ExactCoverageRatio
	var sievePrimes []int
	if sieveSpec != nil {
		sievePrimes = sieveSpec.Primes
		sieveCov = &ExactCoverageRatio{
			UncoveredRat:  sieveSpec.UncoveredRat,
			CoveredRat:    sieveSpec.CoveredRat,
			CoveredPct:    sieveSpec.CoveredPct,
			ModulusDigits: sieveSpec.ModulusDigits,
		}
	}
	lastCol := colLevels[len(colLevels)-1]
	activeHash := ""
	dagHash := ""
	if st := InspectVerifiedLibrary(home); st != nil && st.Initialized {
		activeHash = st.ActiveLibraryHash
		if dag, dErr := InitBranchDAG(home); dErr == nil {
			dagHash, _ = SyncVerifiedLibraryToDAG(home, dag, "main", "frontier-synth v45.0")
		}
	}

	reg := NewConjectureRegistry()
	entry := FrontierCoverageEntry{
		Timestamp:               time.Now().UTC().Format(time.RFC3339),
		ActiveLibraryHash:       activeHash,
		ESPrimes:                esPrimes,
		ESVerifiedModules:       esModules,
		ESTypeIIPrimes:          typeIIPrimeIDs,
		ESTypeIIVerifiedModules: typeIIModules,
		ESStandaloneCoverage:    standalone,
		ESTowerCombined:         combined,
		CollatzMaxK:             lastCol.K,
		CollatzModulus:          lastCol.Modulus,
		CollatzCoveredClasses:   lastCol.TotalCovered,
		CollatzCoveredPct:       lastCol.CoveredPct,
		CollatzVerifiedModules:  colModules,
		SievePrimes:             sievePrimes,
		SieveVerifiedModules:    sieveModules,
		SieveCoverage:           sieveCov,
		LeanVerified:            opts.VerifyLean,
		NonStandardAxioms:       nonStdAxioms,
		OpenConjectureCount:     len(reg.StatusMap()),
		OpenConjectureHonesty:   reg.AllOpenUnsolved(),
	}
	sealedEntry, ledgerPath, err := appendCoverageLedgerEntry(home, entry)
	if err != nil {
		rootSpan.End(false, err.Error(), nil)
		return nil, err
	}
	rootSpan.End(true, "frontier synthesis complete", map[string]any{
		"es_combined_pct": combined.CoveredPct,
		"collatz_pct":     lastCol.CoveredPct,
		"es_modules":      len(esModules),
		"type2_modules":   len(typeIIModules),
		"collatz_modules": len(colModules),
		"sieve_modules":   len(sieveModules),
	})
	if opts.Chamber != nil {
		StreamTracerToChamber(tracer, opts.Chamber)
		_, _ = RefreshChamberFromLibrary(opts.Chamber, home, opts.LakeDir)
	}

	report := &FrontierSynthReport{
		Schema:        fsReportSchema,
		GeneratedAt:   sealedEntry.Timestamp,
		ESSpecs:       esSpecs,
		ESTypeIISpecs: typeIISpecs,
		CollatzLevels: colLevels,
		SieveSpec:     sieveSpec,
		LedgerEntry:   sealedEntry,
		LedgerPath:    ledgerPath,
		DAGSyncHash:   dagHash,
	}
	if opts.OutDir != "" {
		if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
			return report, err
		}
		rp := filepath.Join(opts.OutDir, "frontier-synth-report.json")
		data, _ := json.MarshalIndent(report, "", "  ")
		if err := grWriteFileAtomic(rp, append(data, '\n')); err != nil {
			return report, err
		}
		report.ReportPath = rp
	}
	return report, nil
}
