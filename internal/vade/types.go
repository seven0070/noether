// Package vade implements Noether's Verified Autonomous Discovery Engine (VADE).
//
// Core architectural principle:
//   - Generators (pattern miners, SAT/SMT oracles, symbolic lifters, AI proposers)
//     are strictly UNTRUSTED.
//   - Judges (Noether's frozen TCB internal/drat, drat-trim, and pure-kernel Lean 4)
//     are independent and unforgiving.
//   - Every verified fact is appended to a SHA-256-chained JSONL ledger with
//     honest epistemic status (PROVED | REFUTED | BOUNDED | UNKNOWN) and explicit
//     literature attribution.
package vade

// FamilySpec describes a parametric linear Rado/Schur family:
//   a*x + b*y + s = d*z   (1 <= x, y, z <= N)
// where the shift parameter s varies over Shifts (or [StartShift..EndShift]).
type FamilySpec struct {
	Name             string `json:"name"`
	Colors           int    `json:"colors"`
	A                int    `json:"a"`
	B                int    `json:"b"`
	D                int    `json:"d"`          // coefficient on z (default 1)
	ShiftStep        int    `json:"shift_step"` // multiplier k in a*x + b*y + k*c = d*z (default 1)
	Distinct         bool   `json:"distinct"`
	Shifts           []int  `json:"shifts,omitempty"`
	StartShift       int    `json:"start_shift,omitempty"`
	EndShift         int    `json:"end_shift,omitempty"`
	MaxN             int    `json:"max_n,omitempty"`             // safety cap per instance
	SymBreak         bool   `json:"sym_break,omitempty"`         // append RGS color-symmetry-breaking clauses
	SymRace          bool   `json:"sym_race,omitempty"`          // race raw vs sym-broken CNF concurrently
	LiteratureStatus string `json:"literature_status,omitempty"` // e.g. "published-formalized", "candidate-novel-unconfirmed"
	LiteratureNote   string `json:"literature_note,omitempty"`
}

// EffectiveShiftStep returns f.ShiftStep if > 0, otherwise 1.
func (f FamilySpec) EffectiveShiftStep() int {
	if f.ShiftStep <= 0 {
		return 1
	}
	return f.ShiftStep
}

// ResolvedShifts returns the ordered list of shift parameters to evaluate.
func (f FamilySpec) ResolvedShifts() []int {
	if len(f.Shifts) > 0 {
		out := make([]int, len(f.Shifts))
		copy(out, f.Shifts)
		return out
	}
	if f.EndShift < f.StartShift {
		return nil
	}
	out := make([]int, 0, f.EndShift-f.StartShift+1)
	for s := f.StartShift; s <= f.EndShift; s++ {
		out = append(out, s)
	}
	return out
}

// EffectiveD returns f.D if non-zero, otherwise 1.
func (f FamilySpec) EffectiveD() int {
	if f.D == 0 {
		return 1
	}
	return f.D
}

// AlgebraTask specifies a non-combinatorial algebraic/SOS conjecture for VADE
// to prove or refute through Noether's frozen internal/kernel (RulePolyEq / RuleSOS).
type AlgebraTask struct {
	Name             string       `json:"name"`
	Kind             string       `json:"kind"` // "poly_eq" | "sos"
	Goal             string       `json:"goal,omitempty"`
	LHS              string       `json:"lhs,omitempty"`
	RHS              string       `json:"rhs,omitempty"`
	Poly             string       `json:"poly,omitempty"`
	LowerBound       string       `json:"lower_bound,omitempty"`
	Vars             []string     `json:"vars,omitempty"`
	SOSTerms         []SOSTermSpec `json:"sos_terms,omitempty"`
	LiteratureStatus string       `json:"literature_status,omitempty"`
}

// SOSTermSpec mirrors kernel.SOSTerm for JSON campaign files.
type SOSTermSpec struct {
	Coeff string `json:"coeff"`
	Poly  string `json:"poly"`
}

// CombinatorialTask specifies a native Graph Ramsey R(r,s) or van der Waerden
// W(k; colors) / W(k_1, ..., k_r) threshold discovery task executed through
// Noether's SAT encoders, adaptive solver escalation, and frozen DRAT/model TCB.
type CombinatorialTask struct {
	Name             string `json:"name"`
	Kind             string `json:"kind"` // "graph_ramsey" | "vdw"
	R                int    `json:"r,omitempty"`
	S                int    `json:"s,omitempty"`
	Colors           int    `json:"colors,omitempty"`
	K                int    `json:"k,omitempty"`
	Ks               []int  `json:"ks,omitempty"`
	MaxN             int    `json:"max_n,omitempty"`
	SymBreak         bool   `json:"sym_break,omitempty"`
	SymRace          bool   `json:"sym_race,omitempty"`
	LiteratureStatus string `json:"literature_status,omitempty"`
}

// CampaignSpec configures an autonomous VADE discovery & lifting run.
type CampaignSpec struct {
	Name               string              `json:"name"`
	Backend            string              `json:"backend,omitempty"`            // "auto", "adaptive", "portfolio", "kissat", "cadical", "builtin"
	AdaptiveTier       bool                `json:"adaptive_tier,omitempty"`      // enable Tier 0 (builtin) -> Tier 1 (portfolio) -> Tier 2 (escalation packet)
	Tier0BudgetMs      int                 `json:"tier0_budget_ms,omitempty"`    // Tier 0 pure-Go budget before escalating to Tier 1 (default 500ms)
	PortfolioBackends  []string            `json:"portfolio_backends,omitempty"` // raced concurrently when Backend == "portfolio" or Tier 1
	CrossCheck         bool                `json:"cross_check,omitempty"`        // run drat-trim alongside internal/drat
	LeanCheck          bool                `json:"lean_check,omitempty"`         // kernel-check generated Lean 4 theorems
	AutoLift           bool                `json:"auto_lift,omitempty"`          // attempt finite->infinite Lean 4 lifting
	TimeoutSec         int                 `json:"timeout_sec,omitempty"`        // per-SAT-call timeout in seconds
	LiftTimeoutSec     int                 `json:"lift_timeout_sec,omitempty"`
	Families           []FamilySpec        `json:"families,omitempty"`
	CombinatorialTasks []CombinatorialTask `json:"combinatorial_tasks,omitempty"`
	AlgebraTasks       []AlgebraTask       `json:"algebra_tasks,omitempty"`
	SeededConjectures  []Conjecture        `json:"seeded_conjectures,omitempty"`
}

// Conjecture represents a candidate parametric formula f(s) = Slope*s + Intercept for s >= MinShift.
type Conjecture struct {
	ID             string          `json:"id"`
	Family         string          `json:"family"`
	FormulaType    string          `json:"formula_type"` // "linear"
	Slope          int             `json:"slope"`
	Intercept      int             `json:"intercept"`
	MinShift       int             `json:"min_shift"`
	SupportCount   int             `json:"support_count,omitempty"`
	Status         string          `json:"status"` // CANDIDATE | VERIFIED_FINITE | REFUTED | LIFTED_LEAN4
	Counterexample *Counterexample `json:"counterexample,omitempty"`
}

// Predict evaluates Slope*s + Intercept.
func (c Conjecture) Predict(s int) int {
	return c.Slope*s + c.Intercept
}

// Counterexample records a verified witness that refutes a false conjecture.
type Counterexample struct {
	Family      string `json:"family"`
	Conjecture  string `json:"conjecture_id,omitempty"`
	FormulaDesc string `json:"formula_desc"`
	Shift       int    `json:"shift"`
	Predicted   int    `json:"predicted"`
	Actual      int    `json:"actual"`
	Reason      string `json:"reason"`
	RecordedAt  string `json:"recorded_at"`
}

// AffineInterval represents a single monochrome interval [LoM*c + LoB, HiM*c + HiB] -> Color.
type AffineInterval struct {
	Color int `json:"color"`
	LoM   int `json:"lo_m"`
	LoB   int `json:"lo_b"`
	HiM   int `json:"hi_m"`
	HiB   int `json:"hi_b"`
}

// EvalLo returns LoM*c + LoB.
func (iv AffineInterval) EvalLo(c int) int { return iv.LoM*c + iv.LoB }

// EvalHi returns HiM*c + HiB.
func (iv AffineInterval) EvalHi(c int) int { return iv.HiM*c + iv.HiB }

// LedgerEntry is a single tamper-evident record in vade/ledger.jsonl.
type LedgerEntry struct {
	Seq              int               `json:"seq"`
	Timestamp        string            `json:"timestamp"`
	Kind             string            `json:"kind"` // exact_value | bounded | conjecture_refuted | conjecture_mined | infinite_theorem
	Family           string            `json:"family"`
	Shift            int               `json:"shift,omitempty"`
	ExactValue       int               `json:"exact_value,omitempty"`
	LowerBound       int               `json:"lower_bound,omitempty"`
	Formula          string            `json:"formula,omitempty"`
	MinShift         int               `json:"min_shift,omitempty"`
	EpistemicStatus  string            `json:"epistemic_status"` // PROVED | REFUTED | BOUNDED | UNKNOWN
	LiteratureStatus string            `json:"literature_status,omitempty"`
	Solver           string            `json:"solver,omitempty"`
	VerifiedByTCB    bool              `json:"verified_by_tcb"`
	CrossCheckOK     bool              `json:"cross_check_ok,omitempty"`
	LeanVerified     bool              `json:"lean_verified,omitempty"`
	LeanAxioms       string            `json:"lean_axioms,omitempty"`
	ElapsedMs        int64             `json:"elapsed_ms,omitempty"`
	Detail           string            `json:"detail,omitempty"`
	Artifacts        map[string]string `json:"artifacts,omitempty"` // relative or absolute path -> sha256 hex
	PrevHash         string            `json:"prev_hash"`
	EntryHash        string            `json:"entry_hash"`
}

// AuditOptions controls how AuditLedger re-verifies stored proof artifacts.
type AuditOptions struct {
	BaseDir     string // root directory for resolving relative artifact paths
	CheckDRAT   bool   // re-run internal/drat.Verify and internal/drat.VerifyModel
	CrossCheck  bool   // also run drat-trim if available
	CheckLean   bool   // run lean 4 on referenced .lean artifacts and audit axioms
	LeanBin     string
	DratTrimBin string
}

// AuditReport summarizes an independent ledger audit.
type AuditReport struct {
	LedgerPath       string   `json:"ledger_path"`
	EntriesChecked   int      `json:"entries_checked"`
	HashChainOK      bool     `json:"hash_chain_ok"`
	ArtifactsChecked int      `json:"artifacts_checked"`
	DRATChecked      int      `json:"drat_checked"`
	CertsChecked     int      `json:"certs_checked"`
	ModelsChecked    int      `json:"models_checked"`
	LeanChecked      int      `json:"lean_checked"`
	Valid            bool     `json:"valid"`
	Errors           []string `json:"errors,omitempty"`
}

// LiftSpec configures automated finite->infinite Lean 4 lifting for a*x + b*y + k*c = z.
type LiftSpec struct {
	Family      FamilySpec       `json:"family"`
	Slope       int              `json:"slope"`     // M in M*c + B
	Intercept   int              `json:"intercept"` // B in M*c + B
	MinShift    int              `json:"min_shift"` // c0: theorem holds for all c >= c0
	Intervals   []AffineInterval `json:"intervals,omitempty"`
	Colorings   map[int][]int    `json:"-"` // verified avoiding colorings for interval extraction
	TheoremName string           `json:"theorem_name,omitempty"`
	Namespace   string           `json:"namespace,omitempty"`
	OutDir      string           `json:"out_dir"`
	Backend     string           `json:"backend,omitempty"`
	UseLRAT     bool             `json:"use_lrat,omitempty"` // force CPS LRAT-to-Lean4 compiler even for small cores
	LeanCheck   bool             `json:"lean_check"`
	LeanBin     string           `json:"lean_bin,omitempty"`
	TimeoutSec  int              `json:"timeout_sec,omitempty"`
}

// LiftResult records the verified output of an automated infinite lifting attempt.
type LiftResult struct {
	Success      bool             `json:"success"`
	ProofEngine  string           `json:"proof_engine,omitempty"` // "direct_dpll" | "cps_lrat"
	Formula      string           `json:"formula"`
	MinShift     int              `json:"min_shift"`
	Intervals    []AffineInterval `json:"intervals,omitempty"`
	CorePoints   int              `json:"core_points"`
	CoreTriples  int              `json:"core_triples"`
	ProofLeaves  int              `json:"proof_leaves,omitempty"`
	ProofSplits  int              `json:"proof_splits,omitempty"`
	SubTheorems  int              `json:"sub_theorems,omitempty"`
	LRATLemmas   int              `json:"lrat_lemmas,omitempty"`
	LeanPath     string           `json:"lean_path,omitempty"`
	CoreCNFPath  string           `json:"core_cnf_path,omitempty"`
	CoreDRATPath string           `json:"core_drat_path,omitempty"`
	LeanVerified bool             `json:"lean_verified"`
	LeanAxioms   string           `json:"lean_axioms,omitempty"`
	DRATVerified bool             `json:"drat_verified"`
	CrossCheckOK bool             `json:"cross_check_ok"`
	ElapsedMs    int64            `json:"elapsed_ms"`
	Error        string           `json:"error,omitempty"`
}
