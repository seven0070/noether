package types

// builtinSig describes a canonical builtin's arity and type signature.
// Complex polymorphic/dimension-sensitive builtins (sin, sqrt, pow, abs,
// diff, poisson, etc.) are also handled explicitly in checkCall.
type builtinSig struct {
	MinArity int
	MaxArity int // -1 for variadic
	Ret      Type
}

func rec(fields ...RecordField) *RecordType {
	return &RecordType{Fields: fields, Open: true}
}

func fld(name string, t Type) RecordField {
	return RecordField{Name: name, Type: t}
}

// standardResultRecord matches the `prove`/`certify`/`check` record in BUILTINS.md §2.
var proveResultType = rec(
	fld("status", TyProofStatus),
	fld("rule", TyString),
	fld("goal", TyString),
	fld("cert", TyCert),
	fld("witness", TyString),
)

// satResultType matches the `solve sat` record in BUILTINS.md §2.
var satResultType = rec(
	fld("status", TyProofStatus),
	fld("sat", TyBool),
	fld("model", &MapType{Key: TyString, Val: TyBool}),
	fld("cert", TyCert),
	fld("decisions", TyInt),
	fld("conflicts", TyInt),
	fld("rup_clauses", TyInt),
)

// cspResultType matches the `solve csp` record in BUILTINS.md §2.
var cspResultType = rec(
	fld("status", TyProofStatus),
	fld("sat", TyBool),
	fld("model", &MapType{Key: TyString, Val: TyInt}),
	fld("cert", TyCert),
	fld("decisions", TyInt),
	fld("conflicts", TyInt),
	fld("rup_clauses", TyInt),
)

// simResultType matches the `simulate` record in BUILTINS.md §2.
var simResultType = rec(
	fld("status", TyProofStatus),
	fld("method", TyString),
	fld("steps", TyInt),
	fld("h0", TyFloat),
	fld("h_end", TyFloat),
	fld("max_dh", TyFloat),
	fld("end_dh", TyFloat),
	fld("rel_drift", TyFloat),
	fld("drift_slope", TyFloat),
	fld("max_dp", TyFloat),
	fld("max_dl", TyFloat),
	fld("liouville_err", TyFloat),
	fld("symplectic_err", TyFloat),
	fld("drift_violation", TyBool),
	fld("final_state", &MapType{Key: TyString, Val: TyFloat}),
	fld("cert", TyCert),
)

// BuiltinSigs holds arity and return types for all canonical builtins in docs/BUILTINS.md.
var BuiltinSigs = map[string]builtinSig{
	// Core I/O & assertions
	"print":      {MinArity: 0, MaxArity: -1, Ret: TyUnit},
	"println":    {MinArity: 0, MaxArity: -1, Ret: TyUnit},
	"len":        {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"str":        {MinArity: 1, MaxArity: 1, Ret: TyString},
	"fmt":        {MinArity: 0, MaxArity: -1, Ret: TyString},
	"append_str": {MinArity: 2, MaxArity: 2, Ret: TyString},
	"assert":     {MinArity: 1, MaxArity: 2, Ret: TyUnit},
	"assert_eq":  {MinArity: 2, MaxArity: 3, Ret: TyUnit},

	// Exact integer / rational / numeric conversions
	"idiv":                {MinArity: 2, MaxArity: 2, Ret: TyInt},
	"floor_div":           {MinArity: 2, MaxArity: 2, Ret: TyInt},
	"abs":                 {MinArity: 1, MaxArity: 1, Ret: nil}, // preserves arg type & dim
	"min":                 {MinArity: 2, MaxArity: 2, Ret: nil},
	"max":                 {MinArity: 2, MaxArity: 2, Ret: nil},
	"floor":               {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"ceil":                {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"ilog2":               {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"int":                 {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"rat":                 {MinArity: 1, MaxArity: 2, Ret: TyRat},
	"num":                 {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"den":                 {MinArity: 1, MaxArity: 1, Ret: TyInt},
	"to_float":            {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"rat_exact_ieee":      {MinArity: 1, MaxArity: 1, Ret: TyRat},
	"interval":            {MinArity: 1, MaxArity: 3, Ret: TyInterval},
	"interval_from_float": {MinArity: 1, MaxArity: 1, Ret: TyInterval},
	"interval_ulp":        {MinArity: 1, MaxArity: 1, Ret: TyInterval},
	"lo":                  {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"hi":                  {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"midpoint":            {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"width":               {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"iv_pi":               {MinArity: 0, MaxArity: 1, Ret: TyInterval},
	"iv_e":                {MinArity: 0, MaxArity: 1, Ret: TyInterval},
	"sqrt":                {MinArity: 1, MaxArity: 1, Ret: nil}, // halves dim exp
	"pow":                 {MinArity: 2, MaxArity: 2, Ret: nil}, // scales dim exp by const rat
	"atan2":               {MinArity: 2, MaxArity: 2, Ret: nil}, // requires equal dims

	// Transcendentals (strictly dimensionless)
	"sin":   {MinArity: 1, MaxArity: 1, Ret: nil},
	"cos":   {MinArity: 1, MaxArity: 1, Ret: nil},
	"tan":   {MinArity: 1, MaxArity: 1, Ret: nil},
	"asin":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"acos":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"atan":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"sinh":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"cosh":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"tanh":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"exp":   {MinArity: 1, MaxArity: 1, Ret: nil},
	"ln":    {MinArity: 1, MaxArity: 1, Ret: nil},
	"log":   {MinArity: 1, MaxArity: 1, Ret: nil},
	"log2":  {MinArity: 1, MaxArity: 1, Ret: nil},
	"log10": {MinArity: 1, MaxArity: 1, Ret: nil},

	// Number theory & Collatz & Root/SOS
	"gcd":     {MinArity: 2, MaxArity: 2, Ret: TyInt},
	"xgcd":    {MinArity: 2, MaxArity: 2, Ret: &TupleType{Elems: []Type{TyInt, TyInt, TyInt}}},
	"mod_inv": {MinArity: 2, MaxArity: 2, Ret: TyInt},
	"pow_mod": {MinArity: 3, MaxArity: 3, Ret: TyInt},
	"is_prime": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyString),
		fld("cert", TyCert),
	)},
	"prime_cert": {MinArity: 1, MaxArity: 2, Ret: rec(
		fld("status", TyProofStatus),
		fld("prime_status", TyString),
		fld("cert", TyCert),
	)},
	"prime_gaps": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("count", TyInt),
		fld("max_gap", TyInt),
		fld("gap_start", TyInt),
		fld("gap_end", TyInt),
	)},
	"collatz_steps": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("steps", TyInt),
		fld("peak", TyInt),
	)},
	"collatz_sieve": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("k", TyInt),
		fld("rule_count", TyInt),
		fld("covered_residues", TyInt),
		fld("total_residues", TyInt),
		fld("rules", &ListType{Elem: TyString}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"collatz_range": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("lo", TyInt),
		fld("hi", TyInt),
		fld("max_steps", TyInt),
		fld("max_steps_n", TyInt),
		fld("max_peak", TyInt),
		fld("max_peak_n", TyInt),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"bisect_root": {MinArity: 5, MaxArity: 5, Ret: rec(
		fld("status", TyProofStatus),
		fld("root", TyInterval),
		fld("width", TyFloat),
		fld("iters", TyInt),
		fld("cert", TyCert),
	)},
	"verify_sos": {MinArity: 3, MaxArity: 3, Ret: rec(
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},

	// Symbolic CAS, AD & analytical mechanics
	"diff":     {MinArity: 2, MaxArity: 2, Ret: TySym},
	"grad":     {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: TySym}},
	"jacobian": {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: &ListType{Elem: TySym}}},
	"hessian":  {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: &ListType{Elem: TySym}}},
	"taylor":   {MinArity: 4, MaxArity: 4, Ret: TySym},
	"simplify": {MinArity: 1, MaxArity: 1, Ret: TySym},
	"poly_eq": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("status", TyProofStatus),
		fld("residual", TySym),
		fld("witness", TyString),
		fld("cert", TyCert),
	)},
	"subst":          {MinArity: 2, MaxArity: 2, Ret: TySym},
	"eval_sym":       {MinArity: 2, MaxArity: 2, Ret: TyRat},
	"dual":           {MinArity: 2, MaxArity: 2, Ret: nil},
	"dual_val":       {MinArity: 1, MaxArity: 1, Ret: nil},
	"dual_deriv":     {MinArity: 1, MaxArity: 1, Ret: nil},
	"euler_lagrange": {MinArity: 3, MaxArity: 3, Ret: &ListType{Elem: TySym}},
	"legendre":       {MinArity: 4, MaxArity: 4, Ret: TySym},
	"hamilton_eqs": {MinArity: 3, MaxArity: 3, Ret: rec(
		fld("qd", &ListType{Elem: TySym}),
		fld("pd", &ListType{Elem: TySym}),
	)},
	"poisson": {MinArity: 4, MaxArity: 4, Ret: TySym},
	"buckingham_pi": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("rank", TyInt),
		fld("num_groups", TyInt),
		fld("groups", &ListType{Elem: &MapType{Key: TyString, Val: TyRat}}),
		fld("formatted", &ListType{Elem: TyString}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},

	// Collections & utilities
	"push":        {MinArity: 2, MaxArity: 2, Ret: nil},
	"slice":       {MinArity: 3, MaxArity: 3, Ret: nil},
	"range":       {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: TyInt}},
	"map":         {MinArity: 2, MaxArity: 2, Ret: nil},
	"filter":      {MinArity: 2, MaxArity: 2, Ret: nil},
	"fold":        {MinArity: 3, MaxArity: 3, Ret: nil},
	"sorted":      {MinArity: 1, MaxArity: 1, Ret: TyBool},
	"keys":        {MinArity: 1, MaxArity: 1, Ret: nil},
	"values":      {MinArity: 1, MaxArity: 1, Ret: nil},
	"has_key":     {MinArity: 2, MaxArity: 2, Ret: TyBool},
	"get":         {MinArity: 2, MaxArity: 3, Ret: nil},
	"set":         {MinArity: 3, MaxArity: 3, Ret: nil},
	"steps":       {MinArity: 0, MaxArity: 0, Ret: TyInt},
	"verify_cert": {MinArity: 1, MaxArity: 1, Ret: TyBool},
	"ramsey_cnf": {MinArity: 3, MaxArity: 3, Ret: rec(
		fld("vars", &ListType{Elem: TyString}),
		fld("clauses", &ListType{Elem: &ListType{Elem: TyInt}}),
		fld("num_vars", TyInt),
		fld("num_clauses", TyInt),
	)},
	"solve_cnf": {MinArity: 2, MaxArity: 2, Ret: satResultType},
	"is_sat":    {MinArity: 1, MaxArity: 1, Ret: TyBool},
	"status_of": {MinArity: 1, MaxArity: 1, Ret: TyProofStatus},

	// --- Noether v2.0 Builtins (docs/BUILTINS_V2.md §§2-9) ---

	// §2 Deterministic parallel primitives (internal/par)
	"par_map":    {MinArity: 2, MaxArity: 3, Ret: nil},
	"par_filter": {MinArity: 2, MaxArity: 3, Ret: nil},
	"par_reduce": {MinArity: 3, MaxArity: 4, Ret: nil},
	"par_range":  {MinArity: 3, MaxArity: 4, Ret: nil},

	// §3 Complex numbers & certified inverse-trig/hyperbolic (internal/num)
	"complex":     {MinArity: 2, MaxArity: 2, Ret: &ComplexType{Elem: TyRat}},
	"complex_iv":  {MinArity: 2, MaxArity: 2, Ret: &ComplexType{Elem: TyInterval}},
	"complex_f64": {MinArity: 2, MaxArity: 2, Ret: &ComplexType{Elem: TyFloat}},
	"c_re":        {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_im":        {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_conj":      {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_abs2":      {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_abs":       {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_arg":       {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_exp":       {MinArity: 1, MaxArity: 1, Ret: nil},
	"c_sqrt":      {MinArity: 1, MaxArity: 1, Ret: nil},
	"iv_atan":     {MinArity: 1, MaxArity: 1, Ret: TyInterval},
	"iv_atan2":    {MinArity: 2, MaxArity: 2, Ret: TyInterval},
	"iv_tanh":     {MinArity: 1, MaxArity: 1, Ret: TyInterval},

	// §4 Dimension-aware tensors & radix-2 FFT (internal/tensor)
	"tensor":    {MinArity: 1, MaxArity: 2, Ret: &TensorType{Elem: TyFloat}},
	"zeros":     {MinArity: 1, MaxArity: 1, Ret: &TensorType{Elem: TyFloat}},
	"ones":      {MinArity: 1, MaxArity: 1, Ret: &TensorType{Elem: TyFloat}},
	"eye":       {MinArity: 1, MaxArity: 1, Ret: &TensorType{Elem: TyFloat}},
	"reshape":   {MinArity: 2, MaxArity: 2, Ret: &TensorType{Elem: TyFloat}},
	"transpose": {MinArity: 1, MaxArity: 2, Ret: &TensorType{Elem: TyFloat}},
	"matmul":    {MinArity: 2, MaxArity: 2, Ret: &TensorType{Elem: TyFloat}},
	"dot":       {MinArity: 2, MaxArity: 2, Ret: TyFloat},
	"einsum":    {MinArity: 1, MaxArity: -1, Ret: &TensorType{Elem: TyFloat}},
	"t_norm":    {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"t_sum":     {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"t_mean":    {MinArity: 1, MaxArity: 1, Ret: TyFloat},
	"fft1d":     {MinArity: 1, MaxArity: 1, Ret: &ListType{Elem: &ComplexType{Elem: TyFloat}}},
	"ifft1d":    {MinArity: 1, MaxArity: 1, Ret: &ListType{Elem: &ComplexType{Elem: TyFloat}}},
	"fft2d":     {MinArity: 3, MaxArity: 3, Ret: &ListType{Elem: &ComplexType{Elem: TyFloat}}},
	"ifft2d":    {MinArity: 3, MaxArity: 3, Ret: &ListType{Elem: &ComplexType{Elem: TyFloat}}},

	// §5 Reverse-mode AD (internal/revad)
	"rev_grad": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("value", TyFloat),
		fld("grad", &ListType{Elem: TyFloat}),
		fld("status", TyProofStatus),
	)},
	"rev_jacobian": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("values", &ListType{Elem: TyFloat}),
		fld("jacobian", &ListType{Elem: &ListType{Elem: TyFloat}}),
		fld("status", TyProofStatus),
	)},
	"rev_hessian": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("hessian", &ListType{Elem: &ListType{Elem: TyFloat}}),
		fld("status", TyProofStatus),
	)},

	// §6 Gröbner basis & exact/certified linear algebra (internal/sym, internal/linalg)
	"grobner": {MinArity: 2, MaxArity: 3, Ret: rec(
		fld("order", TyString),
		fld("vars", &ListType{Elem: TyString}),
		fld("basis", &ListType{Elem: TySym}),
		fld("count", TyInt),
	)},
	"ideal_mem": {MinArity: 3, MaxArity: 4, Ret: rec(
		fld("member", TyBool),
		fld("cofactors", &ListType{Elem: TySym}),
		fld("remainder", TySym),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"nullstellensatz": {MinArity: 2, MaxArity: 3, Ret: rec(
		fld("inconsistent", TyBool),
		fld("cofactors", &ListType{Elem: TySym}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_det": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("det", TyRat),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_rref": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("rref", &ListType{Elem: &ListType{Elem: TyRat}}),
		fld("rank", TyInt),
		fld("pivots", &ListType{Elem: TyInt}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_inv": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("inv", &ListType{Elem: &ListType{Elem: TyRat}}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_nullspace": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("basis", &ListType{Elem: &ListType{Elem: TyRat}}),
		fld("nullity", TyInt),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_solve": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("x", &ListType{Elem: TyRat}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"mat_charpoly": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("coeffs", &ListType{Elem: TyRat}),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"krawczyk_solve": {MinArity: 2, MaxArity: 3, Ret: rec(
		fld("box", &ListType{Elem: TyInterval}),
		fld("unique", TyBool),
		fld("iters", TyInt),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},

	// §7 Combinatorics, SMT, certified ODE enclosure & BMC (internal/smt, internal/ode, internal/bmc)
	"schur_cnf": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("vars", TyInt),
		fld("num_vars", TyInt),
		fld("num_clauses", TyInt),
		fld("clauses", &ListType{Elem: &ListType{Elem: TyInt}}),
	)},
	"smt_solve": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyProofStatus),
		fld("sat", TyBool),
		fld("model", &MapType{Key: TyString, Val: TyBool}),
		fld("rat_env", &MapType{Key: TyString, Val: TyRat}),
		fld("lemmas", TyInt),
		fld("rup_clauses", TyInt),
		fld("cert", TyCert),
	)},
	"ode_enclose": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyProofStatus),
		fld("verified", TyBool),
		fld("steps", TyInt),
		fld("t_end", TyInterval),
		fld("y_end", &ListType{Elem: TyInterval}),
		fld("widths", &ListType{Elem: TyFloat}),
		fld("cert", TyCert),
	)},
	"bmc_check": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyProofStatus),
		fld("mode", TyString),
		fld("bound", TyInt),
		fld("trace", &ListType{Elem: &MapType{Key: TyString, Val: TyBool}}),
		fld("failing_step", TyInt),
		fld("cert", TyCert),
	)},
	"synthesize": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyProofStatus),
		fld("candidate", TyString),
		fld("params", &MapType{Key: TyString, Val: TyInt}),
		fld("iterations", TyInt),
		fld("counterexamples", TyInt),
		fld("cert", TyCert),
	)},

	// §8 Quantum & continuum PDE engines (internal/quantum, internal/pde)
	"pauli_x": {MinArity: 0, MaxArity: 0, Ret: &ListType{Elem: &ListType{Elem: &ComplexType{Elem: TyRat}}}},
	"pauli_y": {MinArity: 0, MaxArity: 0, Ret: &ListType{Elem: &ListType{Elem: &ComplexType{Elem: TyRat}}}},
	"pauli_z": {MinArity: 0, MaxArity: 0, Ret: &ListType{Elem: &ListType{Elem: &ComplexType{Elem: TyRat}}}},
	"kron":    {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: &ListType{Elem: TyComplex}}},
	"is_hermitian": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("ok", TyBool),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"is_unitary": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("ok", TyBool),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"commutator": {MinArity: 2, MaxArity: 2, Ret: &ListType{Elem: &ListType{Elem: TyComplex}}},
	"expect":     {MinArity: 2, MaxArity: 2, Ret: TyComplex},
	"heisenberg_check": {MinArity: 3, MaxArity: 3, Ret: rec(
		fld("ok", TyBool),
		fld("tight", TyBool),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"schrodinger_split_step": {MinArity: 1, MaxArity: 1, Ret: schrodingerResultType},
	"schrodinger_cn":         {MinArity: 1, MaxArity: 1, Ret: schrodingerResultType},
	"pde_heat_1d":            {MinArity: 1, MaxArity: 1, Ret: pde1DResultType},
	"pde_wave_1d":            {MinArity: 1, MaxArity: 1, Ret: pde1DResultType},
	"pde_burgers_1d":         {MinArity: 1, MaxArity: 1, Ret: pde1DResultType},
	"navier_stokes_2d": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("status", TyProofStatus),
		fld("scheme", TyString),
		fld("n", TyInt),
		fld("adv_cfl", TyFloat),
		fld("diff_cfl", TyFloat),
		fld("max_div", TyFloat),
		fld("energy0", TyFloat),
		fld("energy_end", TyFloat),
		fld("energy_ratio", TyFloat),
		fld("enstrophy0", TyFloat),
		fld("enstrophy_end", TyFloat),
		fld("dissipation_err", TyFloat),
		fld("exact_err", TyFloat),
		fld("omega", &ListType{Elem: TyFloat}),
		fld("cert", TyCert),
	)},

	// Mathematical models that can represent qubits and bioelectric voltages.
	// These are models, not physical hardware or living cells.
	"qubit_model": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("kind", TyString),
		fld("actual_hardware", TyBool),
		fld("claim", TyString),
		fld("ket", &ListType{Elem: TyComplex}),
		fld("p0", TyRat),
		fld("p1", TyRat),
		fld("norm2", TyRat),
		fld("normalized", TyBool),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"qubit_apply": {MinArity: 2, MaxArity: 2, Ret: rec(
		fld("kind", TyString),
		fld("actual_hardware", TyBool),
		fld("claim", TyString),
		fld("ket", &ListType{Elem: TyComplex}),
		fld("p0", TyRat),
		fld("p1", TyRat),
		fld("norm2", TyRat),
		fld("normalized", TyBool),
		fld("status", TyProofStatus),
		fld("cert", TyCert),
	)},
	"bioelectric_model": {MinArity: 1, MaxArity: 1, Ret: rec(
		fld("kind", TyString),
		fld("actual_cell", TyBool),
		fld("claim", TyString),
		fld("model", TyString),
		fld("status", TyProofStatus),
		fld("verified", TyBool),
		fld("steps", TyInt),
		fld("t_end", TyInterval),
		fld("v_end", &ListType{Elem: TyInterval}),
		fld("cert", TyCert),
	)},

	// §9 Scientific plot export (internal/plot)
	"plot_svg":         {MinArity: 2, MaxArity: 2, Ret: TyString},
	"plot_curve_svg":   {MinArity: 1, MaxArity: 1, Ret: TyString},
	"plot_heatmap_svg": {MinArity: 1, MaxArity: 1, Ret: TyString},
}

var schrodingerResultType = rec(
	fld("status", TyProofStatus),
	fld("steps", TyInt),
	fld("max_norm_err", TyFloat),
	fld("unitarity_err", TyFloat),
	fld("energy0", TyFloat),
	fld("max_energy_drift", TyFloat),
	fld("mean_x", TyFloat),
	fld("prob", &ListType{Elem: TyFloat}),
	fld("x", &ListType{Elem: TyFloat}),
	fld("cert", TyCert),
)

var pde1DResultType = rec(
	fld("status", TyProofStatus),
	fld("scheme", TyString),
	fld("cfl", TyFloat),
	fld("cfl_limit", TyFloat),
	fld("exact_err", TyFloat),
	fld("u", &ListType{Elem: TyFloat}),
	fld("x", &ListType{Elem: TyFloat}),
	fld("cert", TyCert),
)

// ParBuiltinFnArg maps each deterministic parallel builtin to the argument index of its closure callback.
var ParBuiltinFnArg = map[string]int{
	"par_map":    1,
	"par_filter": 1,
	"par_reduce": 2,
	"par_range":  2,
}
