package smt

import (
	"math/big"

	"noether/internal/sat/rup"
)

// Status reports SMT satisfiability status.
type Status string

const (
	SAT     Status = "SAT"
	UNSAT   Status = "UNSAT"
	UNKNOWN Status = "UNKNOWN"
)

// TLemma is a self-contained, JSON-serializable theory lemma justified by an exact proof certificate.
type TLemma struct {
	Kind    string       `json:"kind"` // "farkas" | "euf" | "bb_split" | "cg_cut" | "bv_blast" | "array_axiom" | "sorted_axiom"
	Clause  rup.Clause   `json:"clause"`
	Farkas  *FarkasCert  `json:"farkas,omitempty"`
	EUF     *EUFCert     `json:"euf,omitempty"`
	BBSplit *BBProofNode `json:"bb_split,omitempty"`
	CGCut   *CGCutCert   `json:"cg_cut,omitempty"`
	Note    string       `json:"note,omitempty"`
}

// EUFStep records a single equality or congruence link in an EUF proof chain.
type EUFStep struct {
	Kind  string    `json:"kind"` // "assert" | "congruence"
	From  string    `json:"from"`
	To    string    `json:"to"`
	Lit   int32     `json:"lit,omitempty"`
	Pairs [][2]string `json:"pairs,omitempty"`
}

// EUFCert certifies that LHS == RHS follows from the premise equality literals via
// reflexivity, symmetry, transitivity, and congruence.
type EUFCert struct {
	LHS      string    `json:"lhs"`
	RHS      string    `json:"rhs"`
	Premises []int32   `json:"premises,omitempty"`
	Steps    []EUFStep `json:"steps,omitempty"`
}

// FarkasRow is one weighted normalized linear inequality (sum coeffs[x]*x <= rhs) in a Farkas proof.
type FarkasRow struct {
	Lit    int32             `json:"lit"`
	Weight string            `json:"weight"`
	Coeffs map[string]string `json:"coeffs"`
	RHS    string            `json:"rhs"`
	Strict bool              `json:"strict,omitempty"`
}

// FarkasCert proves a conjunction of linear inequalities is unsatisfiable:
// all Weight > 0, sum Weight*Coeffs == 0, and sum Weight*RHS < 0 (or == 0 with a strict row).
type FarkasCert struct {
	Rows   []FarkasRow `json:"rows"`
	SumRHS string      `json:"sum_rhs"`
	Strict bool        `json:"strict,omitempty"`
}

// CGCutCert certifies a Chvátal-Gomory cut derived from non-negative weights on active
// integer inequalities: sum(y_r * A_r) = c (all integer, 0 on non-int vars), rhs = floor(sum y_r * b_r).
type CGCutCert struct {
	Rows    []FarkasRow       `json:"rows"`
	Coeffs  map[string]string `json:"coeffs"`
	RawRHS  string            `json:"raw_rhs"`
	RHS     string            `json:"rhs"`
	Note    string            `json:"note,omitempty"`
}

// BBProofNode is a node in an exact Branch-and-Bound / Chvátal-Gomory UNSAT proof tree.
type BBProofNode struct {
	Kind   string       `json:"kind"` // "farkas" | "cg_cut" | "split"
	Farkas *FarkasCert  `json:"farkas,omitempty"`
	Cut    *CGCutCert   `json:"cut,omitempty"`
	Var    string       `json:"var,omitempty"`
	Floor  string       `json:"floor,omitempty"`
	Ceil   string       `json:"ceil,omitempty"`
	Left   *BBProofNode `json:"left,omitempty"`
	Right  *BBProofNode `json:"right,omitempty"`
}

// Stats reports basic solver statistics.
type Stats struct {
	Decisions  int64 `json:"decisions"`
	Conflicts  int64 `json:"conflicts"`
	Propagates int64 `json:"propagates"`
	Lemmas     int   `json:"lemmas"`
	BBNodes    int   `json:"bb_nodes,omitempty"`
	Cuts       int   `json:"cuts,omitempty"`
}

// Result holds an SMT solver result with exact witness or proof obligation data.
type Result struct {
	Status     Status              `json:"status"`
	BoolModel  []bool              `json:"bool_model,omitempty"`
	RatEnv     map[string]*big.Rat `json:"-"`
	RatEnvStr  map[string]string   `json:"rat_env,omitempty"`
	IntVars    []string            `json:"int_vars,omitempty"`
	EUFClasses [][]string          `json:"euf_classes,omitempty"`
	Lemmas     []TLemma            `json:"lemmas,omitempty"`
	RUPTrace   []rup.Clause        `json:"rup_trace,omitempty"`
	NumVars    int                 `json:"num_vars"`
	OrigCNF    []rup.Clause        `json:"orig_cnf,omitempty"`
	BBTree     *BBProofNode        `json:"bb_tree,omitempty"`
	Stats      Stats               `json:"stats"`
}

// AllClauses returns original clauses followed by all recorded theory lemma clauses,
// ready to pass to rup.VerifyUNSAT along with NumVars and RUPTrace.
func (r Result) AllClauses() []rup.Clause {
	out := make([]rup.Clause, 0, len(r.OrigCNF)+len(r.Lemmas))
	out = append(out, r.OrigCNF...)
	for _, lem := range r.Lemmas {
		out = append(out, lem.Clause)
	}
	return out
}
