package kernel

import "noether/internal/sat/rup"

// GrobnerIdealEvidence is the payload for RuleGrobnerIdeal.
// Proves target ∈ <gens> via exact polynomial identity target - Σ cofactors[j]*gens[j] ≡ 0.
type GrobnerIdealEvidence struct {
	Target    string   `json:"target"`
	Gens      []string `json:"gens"`
	Cofactors []string `json:"cofactors"`
	Vars      []string `json:"vars,omitempty"`
}

// NullstellensatzEvidence is the payload for RuleNullstellensatz.
// Proves 1 ∈ <gens> (no common zero) via exact polynomial identity 1 - Σ cofactors[j]*gens[j] ≡ 0.
type NullstellensatzEvidence struct {
	Gens      []string `json:"gens"`
	Cofactors []string `json:"cofactors"`
	Vars      []string `json:"vars,omitempty"`
}

// SmtAtom binds a 0-indexed SAT variable id to its theory formula.
type SmtAtom struct {
	Var  int    `json:"var"`
	Kind string `json:"kind"` // "lra" | "lia" | "eq" | "neq" | "bv" | "bool"
	Expr string `json:"expr,omitempty"`
}

// EufStep is one equality derivation step in an EUF proof.
type EufStep struct {
	Kind string `json:"kind"`           // "refl" | "sym" | "trans" | "cong"
	LHS  string `json:"lhs"`
	RHS  string `json:"rhs"`
	Func string `json:"func,omitempty"` // required for "cong"
	From []int  `json:"from,omitempty"` // antecedent step indices (0-based)
}

// EufProof certifies an EUF lemma clause (¬p_1 ∨ ... ∨ ¬p_k ∨ concl_lit)
// or a conflict clause (when ConclLit < 0) via reflexivity/symmetry/transitivity/congruence.
type EufProof struct {
	Premises []int32   `json:"premises"`
	Steps    []EufStep `json:"steps"`
	ConclLit int32     `json:"concl_lit"`
}

// BBSplitNode is a node in a Branch-and-Bound Farkas-leaf refutation tree.
// Internal nodes branch on an integer variable x <= floor || x >= floor+1.
// Leaf nodes carry an exact *big.Rat Farkas contradiction over active constraints.
type BBSplitNode struct {
	Var     string            `json:"var,omitempty"`
	Floor   string            `json:"floor,omitempty"`
	Farkas  *LinArithEvidence `json:"farkas,omitempty"`
	RowLits []int32           `json:"row_lits,omitempty"`
	Left    *BBSplitNode      `json:"left,omitempty"`
	Right   *BBSplitNode      `json:"right,omitempty"`
}

// CGCutProof certifies a Chvátal-Gomory integer cut:
// y >= 0, y^T A = c ∈ Z^n (all nonzero vars in IntVars), cut_rhs >= floor(y^T b) (or y^T b - 1 if integer + strict).
type CGCutProof struct {
	A         [][]string `json:"a"`
	B         []string   `json:"b"`
	Strict    []bool     `json:"strict,omitempty"`
	Y         []string   `json:"y"`
	Vars      []string   `json:"vars"`
	IntVars   []string   `json:"int_vars"`
	CutCoeffs []string   `json:"cut_coeffs"`
	CutRHS    string     `json:"cut_rhs"`
	RowLits   []int32    `json:"row_lits,omitempty"`
}

// BVBlastProof certifies a bit-blasted lemma clause via RUP UNSAT verification.
type BVBlastProof struct {
	NumVars int          `json:"num_vars"`
	Clauses []rup.Clause `json:"clauses"`
	Trace   []rup.Clause `json:"trace"`
}

// TLemma is a single independently verified theory lemma clause added before RUP verification.
type TLemma struct {
	Theory  string            `json:"theory"` // "farkas" | "euf" | "bb_split" | "cg_cut" | "bv_blast"
	Clause  rup.Clause        `json:"clause"`
	Vars    []string          `json:"vars,omitempty"`
	RowLits []int32           `json:"row_lits,omitempty"`
	Farkas  *LinArithEvidence `json:"farkas,omitempty"`
	Euf     *EufProof         `json:"euf,omitempty"`
	BBSplit *BBSplitNode      `json:"bb_split,omitempty"`
	CGCut   *CGCutProof       `json:"cg_cut,omitempty"`
	BVBlast *BVBlastProof     `json:"bv_blast,omitempty"`
}

// SmtUnsatEvidence is the payload for RuleSmtUnsat.
type SmtUnsatEvidence struct {
	NumVars int          `json:"num_vars"`
	Clauses []rup.Clause `json:"clauses"`
	Atoms   []SmtAtom    `json:"atoms,omitempty"`
	IntVars []string     `json:"int_vars,omitempty"`
	Lemmas  []TLemma     `json:"lemmas,omitempty"`
	Trace   []rup.Clause `json:"trace"`
}

// SmtModelEvidence is the payload for RuleSmtModel.
type SmtModelEvidence struct {
	NumVars    int               `json:"num_vars"`
	Clauses    []rup.Clause      `json:"clauses"`
	Atoms      []SmtAtom         `json:"atoms,omitempty"`
	Model      []bool            `json:"model"`
	RatEnv     map[string]string `json:"rat_env,omitempty"`
	IntVars    []string          `json:"int_vars,omitempty"`
	EufClasses [][]string        `json:"euf_classes,omitempty"`
}

// MatLUWitness certifies P*A = L*U where P is a row permutation, L is unit lower triangular,
// and U is upper triangular.
type MatLUWitness struct {
	P []int      `json:"p"`
	L [][]string `json:"l"`
	U [][]string `json:"u"`
}

// CharPolyEvalWitness certifies det(lambda*I - A) == P(lambda) via an LU witness.
type CharPolyEvalWitness struct {
	Lambda string       `json:"lambda"`
	Value  string       `json:"value,omitempty"`
	LU     MatLUWitness `json:"lu"`
}

// MatCertEvidence is the payload for RuleMatCert.
// Ops over exact Q ("inv", "solve", "nullspace", "det", "rref", "charpoly") yield PROVED.
// Op "krawczyk" yields CERTIFIED only.
type MatCertEvidence struct {
	Op        string                `json:"op"` // "inv" | "solve" | "nullspace" | "det" | "rref" | "charpoly" | "krawczyk"
	A         [][]string            `json:"a,omitempty"`
	B         [][]string            `json:"b,omitempty"`
	RHS       []string              `json:"rhs,omitempty"`
	X         []string              `json:"x,omitempty"`
	N         [][]string            `json:"n,omitempty"`
	Pivots    []int                 `json:"pivots,omitempty"`
	Det       string                `json:"det,omitempty"`
	LU        *MatLUWitness         `json:"lu,omitempty"`
	E         [][]string            `json:"e,omitempty"`
	EInv      [][]string            `json:"e_inv,omitempty"`
	R         [][]string            `json:"r,omitempty"`
	Coeffs    []string              `json:"coeffs,omitempty"` // [c_0, c_1, ..., c_n], monic c_n == 1
	CharEvals []CharPolyEvalWitness `json:"char_evals,omitempty"`
	AIv       [][][2]string         `json:"a_iv,omitempty"`
	BIv       [][2]string           `json:"b_iv,omitempty"`
	XBox      [][2]string           `json:"x_box,omitempty"`
	RApprox   [][]string            `json:"r_approx,omitempty"`
	Prec      uint                  `json:"prec,omitempty"`
}

// OdeStepEvidence records one certified Picard-Lindelöf + interval Taylor ODE step.
type OdeStepEvidence struct {
	T0    [2]string   `json:"t0"`
	T1    [2]string   `json:"t1"`
	YIn   [][2]string `json:"y_in"`
	YHull [][2]string `json:"y_hull"`
	YOut  [][2]string `json:"y_out"`
	Order int         `json:"order"`
}

// OdeEnclosureEvidence is the payload for RuleOdeEnclosure.
// Status MUST be CERTIFIED only.
type OdeEnclosureEvidence struct {
	TVar  string            `json:"t_var,omitempty"` // default "t"
	Vars  []string          `json:"vars"`
	RHS   []string          `json:"rhs"`
	Steps []OdeStepEvidence `json:"steps"`
	Prec  uint              `json:"prec,omitempty"`
}

// ComplexRatEntry encodes a complex scalar as [re, im] strings.
type ComplexRatEntry [2]string

// ComplexIVEntry encodes a complex interval scalar as {re: [lo, hi], im: [lo, hi]}.
type ComplexIVEntry struct {
	Re [2]string `json:"re"`
	Im [2]string `json:"im"`
}

// QuantumCertEvidence is the payload for RuleQuantumCert.
// Mode "ComplexRat" yields PROVED/REFUTED; "ComplexIV" yields CERTIFIED/REFUTED;
// "float64"/"ComplexFloat" yields CHECKED/REFUTED only.
type QuantumCertEvidence struct {
	Kind  string              `json:"kind"` // "hermitian" | "unitary" | "commutator" | "heisenberg"
	Mode  string              `json:"mode"` // "ComplexRat" | "ComplexIV" | "float64" | "ComplexFloat"
	A     [][]ComplexRatEntry `json:"a,omitempty"`
	B     [][]ComplexRatEntry `json:"b,omitempty"`
	C     [][]ComplexRatEntry `json:"c,omitempty"`
	Psi   []ComplexRatEntry   `json:"psi,omitempty"`
	AIv   [][]ComplexIVEntry  `json:"a_iv,omitempty"`
	BIv   [][]ComplexIVEntry  `json:"b_iv,omitempty"`
	CIv   [][]ComplexIVEntry  `json:"c_iv,omitempty"`
	PsiIv []ComplexIVEntry    `json:"psi_iv,omitempty"`
	Tol   float64             `json:"tol,omitempty"`
	Prec  uint                `json:"prec,omitempty"`
}

// PdeMonitorEvidence is the payload for RulePdeMonitor.
// Status MUST be CHECKED only.
type PdeMonitorEvidence struct {
	Scheme      string  `json:"scheme"`
	CFL         float64 `json:"cfl"`
	CFLLimit    float64 `json:"cfl_limit"`
	MaxDiv      float64 `json:"max_div"`
	EnergyRatio float64 `json:"energy_ratio"`
	NormErr     float64 `json:"norm_err"`
	Tol         float64 `json:"tol"`
}

// BmcStep records a single concrete state in a BMC counterexample trace.
type BmcStep struct {
	Step  int               `json:"step"`
	State map[string]string `json:"state"`
}

// BmcCertEvidence is the payload for RuleBmcCert.
// Uses Obligation.SubProofs for "bounded" and "k_induction" modes.
type BmcCertEvidence struct {
	Mode  string    `json:"mode"` // "refuted" | "bounded" | "k_induction"
	K     int       `json:"k"`
	Init  string    `json:"init"`
	Trans string    `json:"trans"`
	Safe  string    `json:"safe"`
	Trace []BmcStep `json:"trace,omitempty"`
}

// SynthCertEvidence is the payload for RuleSynthCert.
// Mode "smt" requires a PROVED SmtUnsat sub-proof; mode "bounded" verifies finite inputs (BOUNDED only).
type SynthCertEvidence struct {
	Spec      string              `json:"spec"`
	Candidate string              `json:"candidate"`
	Mode      string              `json:"mode"` // "smt" | "bounded"
	ResultVar string              `json:"result_var,omitempty"`
	Inputs    []map[string]string `json:"inputs,omitempty"`
}

// LoopInvariantEvidence is the payload for RuleLoopInvariant.
// Overall status MUST equal the honest Combine of all SubProofs.
type LoopInvariantEvidence struct {
	Pre     string `json:"pre"`
	Cond    string `json:"cond"`
	Trans   string `json:"trans"`
	Inv     string `json:"inv"`
	Post    string `json:"post"`
	Variant string `json:"variant,omitempty"`
	BaseID  string `json:"base_id,omitempty"`
	StepID  string `json:"step_id,omitempty"`
	PostID  string `json:"post_id,omitempty"`
	TermID  string `json:"term_id,omitempty"`
}
