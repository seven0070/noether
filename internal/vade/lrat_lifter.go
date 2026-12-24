package vade

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"noether/internal/oracle"
)

type lratClauseMeta struct {
	lits        []int
	origRef     string // Lean term for original clause (empty for derived LRAT lemmas)
	tripleID    int    // 0-based index into original triples slice; -1 for non-triple clauses
	tripleColor int    // 0..2 when tripleID >= 0
	tripleDiag  bool   // true for diagonal ordinary triple (a, a, k)
}

type lratStep struct {
	cid   int
	lits  []int
	hints []int
}

func qtreeDepthFor(n int) (depth int, capacity int, err error) {
	switch {
	case n <= 1024:
		return 5, 1024, nil
	case n <= 4096:
		return 6, 4096, nil
	case n <= 16384:
		return 7, 16384, nil
	case n <= 65536:
		return 8, 65536, nil
	default:
		return 0, 0, fmt.Errorf("vade lrat lift: %d triples exceeds QTree8 capacity (65536)", n)
	}
}

func qtreeIdxStr(depth, n int) string {
	parts := make([]string, depth)
	for k := 0; k < depth; k++ {
		shift := 2 * (depth - 1 - k)
		parts[k] = qName[(n>>shift)&3]
	}
	return fmt.Sprintf("(.i%d %s)", depth, strings.Join(parts, " "))
}

func idx5Str(n int) string {
	return qtreeIdxStr(5, n)
}

func idx6Str(n int) string {
	return qtreeIdxStr(6, n)
}

func buildQTreeNodes(depth int, subExprs []string) string {
	if depth <= 0 {
		return subExprs[0]
	}
	quarter := len(subExprs) / 4
	var ch [4]string
	for k := 0; k < 4; k++ {
		ch[k] = buildQTreeNodes(depth-1, subExprs[k*quarter:(k+1)*quarter])
	}
	return fmt.Sprintf("(.node %s %s %s %s)", ch[0], ch[1], ch[2], ch[3])
}

func emitQTreeDefs(depth int) string {
	allParams := []string{"a", "b", "c", "d", "e", "f", "g", "h"}
	params := allParams[:depth]
	paramList := strings.Join(params, " ")
	paramTuple := strings.Join(params, ", ")

	chain := "t"
	for _, p := range params {
		chain = fmt.Sprintf("(%s.get1 %s)", chain, p)
	}
	// Strip outer parens once if desired; keep exact match with existing get5/get6 style.
	if strings.HasPrefix(chain, "(") && strings.HasSuffix(chain, ")") {
		chain = chain[1 : len(chain)-1]
	}

	var steps strings.Builder
	prev := "hall"
	curT := "t"
	for i, p := range params {
		hName := fmt.Sprintf("h%d", i+1)
		fmt.Fprintf(&steps, "  have %s := QTree.all_get1 %s p %s %s\n", hName, curT, p, prev)
		prev = hName
		curT = "_"
	}

	return fmt.Sprintf(`inductive Q4 where | q0 | q1 | q2 | q3 deriving DecidableEq
inductive Idx%d where | i%d (%s : Q4) deriving DecidableEq

inductive QTree (α : Type) : Nat → Type where
  | leaf (v : α) : QTree α 0
  | node {d : Nat} (t0 t1 t2 t3 : QTree α d) : QTree α (d + 1)

def QTree.get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (q : Q4) : QTree α d :=
  match t, q with
  | .node t0 _ _ _, .q0 => t0
  | .node _ t1 _ _, .q1 => t1
  | .node _ _ t2 _, .q2 => t2
  | .node _ _ _ t3, .q3 => t3

def QTree.get%d {α : Type} (t : QTree α %d) (i : Idx%d) : α :=
  match i with
  | .i%d %s => match %s with | .leaf v => v

def QTree.all {α : Type} : {d : Nat} → QTree α d → (α → Bool) → Bool
  | 0, .leaf v, p => p v
  | _ + 1, .node t0 t1 t2 t3, p => t0.all p && t1.all p && t2.all p && t3.all p

private theorem QTree.all_get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (p : α → Bool) (q : Q4)
    (h : t.all p = true) : (t.get1 q).all p = true := by
  cases t
  simp only [QTree.all, Bool.and_eq_true] at h
  cases q <;> simp [QTree.get1, h]

private theorem QTree.all_get%d {α : Type} (t : QTree α %d) (p : α → Bool) (i : Idx%d)
    (hall : t.all p = true) : p (t.get%d i) = true := by
  rcases i with ⟨%s⟩
%s  dsimp only [QTree.get%d]
  cases hleaf : %s with
  | leaf v => rw [hleaf] at %s; exact %s`,
		depth, depth, paramList,
		depth, depth, depth,
		depth, paramList, chain,
		depth, depth, depth, depth,
		paramTuple, steps.String(), depth, chain, prev, prev,
	)
}

func lratLitNegType(lit int) string {
	if lit > 0 {
		return fmt.Sprintf("¬P %d", lit)
	}
	return fmt.Sprintf("P %d", -lit)
}

func lratClauseType(lits []int) string {
	if len(lits) == 0 {
		return "False"
	}
	parts := make([]string, len(lits))
	for i, l := range lits {
		parts[i] = lratLitNegType(l)
	}
	return strings.Join(parts, " → ") + " → False"
}

// buildWLOGSymbolicCNF writes a WLOG-broken CNF (pt 0 = c0, pt 1 != c2) and
// returns exact 1-indexed clause metadata mapping every original clause ID to
// its Lean 4 domain hypothesis term or triple ID (so unused triples can be pruned
// after LRAT proof extraction!).
func buildWLOGSymbolicCNF(path string, numPts int, triples []symTriple) (map[int]lratClauseMeta, error) {
	meta := make(map[int]lratClauseMeta)
	var clauses [][]int
	add := func(lits []int, ref string) {
		clauses = append(clauses, lits)
		meta[len(clauses)] = lratClauseMeta{lits: lits, origRef: ref, tripleID: -1}
	}
	addTriple := func(lits []int, tid, color int, diag bool) {
		clauses = append(clauses, lits)
		meta[len(clauses)] = lratClauseMeta{lits: lits, tripleID: tid, tripleColor: color, tripleDiag: diag}
	}

	// 1. Coloring clauses for each point i in 0..numPts-1 (1-indexed vars: 3*i+1, 3*i+2, 3*i+3).
	for i := 0; i < numPts; i++ {
		v0, v1, v2 := 3*i+1, 3*i+2, 3*i+3
		add([]int{v0, v1, v2}, fmt.Sprintf("(hE.al %d)", i))
		add([]int{-v0, -v1}, fmt.Sprintf("(hE.am01 %d)", i))
		add([]int{-v0, -v2}, fmt.Sprintf("(hE.am02 %d)", i))
		add([]int{-v1, -v2}, fmt.Sprintf("(hE.am12 %d)", i))
	}

	// 2. Forbidden triple clauses (remapped to compact QTree indices after LRAT pruning).
	for tid, tr := range triples {
		for c := 0; c < 3; c++ {
			if tr.i == tr.j {
				// Diagonal ordinary triple (a, a, k)
				va, vk := 3*tr.i+c+1, 3*tr.k+c+1
				addTriple([]int{-va, -vk}, tid, c, true)
			} else {
				va, vb, vk := 3*tr.i+c+1, 3*tr.j+c+1, 3*tr.k+c+1
				addTriple([]int{-va, -vb, -vk}, tid, c, false)
			}
		}
	}

	// 3. WLOG unit clauses: pt 0 = c0 (var 1), pt 1 != c2 (-var 6).
	add([]int{1}, "hE.w0")
	add([]int{-6}, "hE.w1")

	var sb strings.Builder
	fmt.Fprintf(&sb, "p cnf %d %d\n", numPts*3, len(clauses))
	for _, cl := range clauses {
		for _, lit := range cl {
			fmt.Fprintf(&sb, "%d ", lit)
		}
		sb.WriteString("0\n")
	}
	if err := os.WriteFile(path, []byte(sb.String()), 0o644); err != nil {
		return nil, err
	}
	return meta, nil
}

func parseLRAT(path string) ([]lratStep, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var steps []lratStep
	for _, raw := range strings.Split(string(data), "\n") {
		toks := strings.Fields(raw)
		if len(toks) < 2 {
			continue
		}
		if toks[1] == "d" {
			continue
		}
		cid, err := strconv.Atoi(toks[0])
		if err != nil {
			return nil, fmt.Errorf("lrat: bad clause id %q", toks[0])
		}
		var lits, hints []int
		inHints := false
		for _, tok := range toks[1:] {
			v, err := strconv.Atoi(tok)
			if err != nil {
				return nil, fmt.Errorf("lrat: bad token %q", tok)
			}
			if v == 0 {
				if !inHints {
					inHints = true
					continue
				}
				break
			}
			if !inHints {
				lits = append(lits, v)
			} else {
				if v < 0 {
					return nil, fmt.Errorf("lrat: RAT hint %d unsupported in pure-RUP CPS compiler (use --factor=false)", v)
				}
				hints = append(hints, v)
			}
		}
		steps = append(steps, lratStep{cid: cid, lits: lits, hints: hints})
	}
	if len(steps) == 0 || len(steps[len(steps)-1].lits) != 0 {
		return nil, fmt.Errorf("lrat: proof did not derive empty clause")
	}
	return steps, nil
}

// buildCPSProofTerm compiles a single LRAT RUP lemma into a zero-overhead,
// constructive CPS Lean 4 proof term with zero unused-variable warnings.
func buildCPSProofTerm(cl []int, hints []int, allMeta map[int]lratClauseMeta, isDerived map[int]bool) (string, error) {
	env := make(map[int]string, len(cl)+len(hints))
	paramNames := make([]string, len(cl))
	for i, l := range cl {
		if _, dup := env[l]; !dup {
			vn := fmt.Sprintf("a%d", i)
			env[l] = vn
			paramNames[i] = vn
		} else {
			paramNames[i] = "_"
		}
	}

	var rec func(hIdx int, curEnv map[int]string) (string, map[string]bool, error)
	rec = func(hIdx int, curEnv map[int]string) (string, map[string]bool, error) {
		if hIdx >= len(hints) {
			return "", nil, fmt.Errorf("lrat: hints exhausted without conflict")
		}
		hid := hints[hIdx]
		hm, ok := allMeta[hid]
		if !ok {
			return "", nil, fmt.Errorf("lrat: unknown hint clause %d", hid)
		}
		hcl := hm.lits
		var unfalsified []int
		for _, l := range hcl {
			if _, ok := curEnv[l]; !ok {
				unfalsified = append(unfalsified, l)
			}
		}
		var hRef string
		if isDerived[hid] {
			hRef = fmt.Sprintf("(c%d P hE)", hid)
		} else {
			hRef = hm.origRef
		}

		if len(unfalsified) == 0 {
			used := make(map[string]bool, len(hcl))
			args := make([]string, len(hcl))
			for i, l := range hcl {
				v := curEnv[l]
				args[i] = v
				used[v] = true
			}
			if len(args) == 0 {
				return hRef, used, nil
			}
			return fmt.Sprintf("(%s %s)", hRef, strings.Join(args, " ")), used, nil
		}
		if len(unfalsified) != 1 {
			return "", nil, fmt.Errorf("lrat: hint %d not unit (%d unfalsified)", hid, len(unfalsified))
		}
		u := unfalsified[0]
		vn := fmt.Sprintf("u%d", hIdx)
		nextEnv := make(map[int]string, len(curEnv)+1)
		for k, v := range curEnv {
			nextEnv[k] = v
		}
		nextEnv[-u] = vn

		rest, used, err := rec(hIdx+1, nextEnv)
		if err != nil {
			return "", nil, err
		}
		if !used[vn] {
			// Unit propagation wasn't even needed by downstream conflict — drop it completely!
			return rest, used, nil
		}
		delete(used, vn)

		if u > 0 {
			args := make([]string, len(hcl))
			for i, l := range hcl {
				if l == u {
					args[i] = fmt.Sprintf("(fun %s => %s)", vn, rest)
				} else {
					v := curEnv[l]
					args[i] = v
					used[v] = true
				}
			}
			return fmt.Sprintf("(%s %s)", hRef, strings.Join(args, " ")), used, nil
		}
		// u < 0: bind vn : P(-u) -> False (= ¬P(-u)), which falsifies (-u) > 0.
		args := make([]string, len(hcl))
		for i, l := range hcl {
			if l == u {
				args[i] = "x"
			} else {
				v := curEnv[l]
				args[i] = v
				used[v] = true
			}
		}
		return fmt.Sprintf("(let %s := fun x => %s %s; %s)", vn, hRef, strings.Join(args, " "), rest), used, nil
	}

	body, used, err := rec(0, env)
	if err != nil {
		return "", err
	}
	if len(paramNames) == 0 {
		return body, nil
	}
	for i, pn := range paramNames {
		if pn != "_" && !used[pn] {
			paramNames[i] = "_"
		}
	}
	return fmt.Sprintf("fun %s => %s", strings.Join(paramNames, " "), body), nil
}

// liftUpperViaLRAT produces a standalone pure-kernel Lean 4 file using our
// zero-overhead constructive CPS LRAT compiler (supports up to 65,536 triples via
// QTree 5/6/7/8 plus automatic LRAT-core triple pruning!).
func liftUpperViaLRAT(
	ctx context.Context, spec LiftSpec, ns, thmBase string,
	ivs []AffineInterval, pts []affPt, triples []symTriple,
	binPath, backendName, workDir string,
) (leanSrc string, lemmaCount int, err error) {
	if _, _, qerr := qtreeDepthFor(len(triples)); qerr != nil {
		return "", 0, qerr
	}
	dtPath, derr := exec.LookPath("drat-trim")
	if derr != nil {
		return "", 0, fmt.Errorf("vade lrat lift: drat-trim required on PATH for LRAT extraction")
	}

	wlogCNF := filepath.Join(workDir, "core_wlog.cnf")
	origMeta, err := buildWLOGSymbolicCNF(wlogCNF, len(pts), triples)
	if err != nil {
		return "", 0, err
	}
	// Generate WLOG LRAT proof: if kissat is available, race default vs --unsat seeds (<0.5s)
	// and pick the shortest pure-RUP LRAT proof to minimize Lean 4 kernel elaboration time!
	var steps []lratStep
	tryLRAT := func(dratFile, lratFile string) ([]lratStep, error) {
		dtOut, dtErr := exec.CommandContext(ctx, dtPath, wlogCNF, dratFile, "-L", lratFile).CombinedOutput()
		if dtErr != nil || !strings.Contains(string(dtOut), "s VERIFIED") {
			return nil, fmt.Errorf("drat-trim LRAT failed: %v (%s)", dtErr, strings.TrimSpace(string(dtOut)))
		}
		return parseLRAT(lratFile)
	}

	if strings.Contains(strings.ToLower(backendName), "kissat") {
		seedArgs := [][]string{
			{"-q", "--unsat", "--no-binary"},
			{"-q", "--unsat", "--seed=1", "--no-binary"},
			{"-q", "--unsat", "--seed=2", "--no-binary"},
		}
		for idx, extra := range seedArgs {
			df := filepath.Join(workDir, fmt.Sprintf("wlog_%d.drat", idx))
			lf := filepath.Join(workDir, fmt.Sprintf("wlog_%d.lrat", idx))
			args := append(append([]string{}, extra...), wlogCNF, df)
			_ = exec.CommandContext(ctx, binPath, args...).Run()
			if cand, cerr := tryLRAT(df, lf); cerr == nil && (len(steps) == 0 || len(cand) < len(steps)) {
				steps = cand
			}
		}
	}
	if len(steps) == 0 {
		wlogWork := filepath.Join(workDir, "wlog_solve")
		_ = os.MkdirAll(wlogWork, 0o755)
		res, rerr := oracle.RunExternalSAT(ctx, binPath, backendName, wlogCNF, oracle.SATOptions{
			WorkDir: wlogWork,
		})
		if rerr != nil || res.Status != "UNSAT" || !res.VerifiedByTCB || res.DRATPath == "" {
			return "", 0, fmt.Errorf("vade lrat lift: WLOG SAT solve failed: %v", rerr)
		}
		lratPath := filepath.Join(workDir, "core_wlog.lrat")
		var serr error
		steps, serr = tryLRAT(res.DRATPath, lratPath)
		if serr != nil {
			return "", 0, fmt.Errorf("vade lrat lift: %w", serr)
		}
	}

	// Build reachable LRAT subgraph from final empty clause.
	allMeta := make(map[int]lratClauseMeta, len(origMeta)+len(steps))
	for k, v := range origMeta {
		allMeta[k] = v
	}
	stepMap := make(map[int]lratStep, len(steps))
	isDerived := make(map[int]bool, len(steps))
	for _, st := range steps {
		allMeta[st.cid] = lratClauseMeta{lits: st.lits}
		stepMap[st.cid] = st
		isDerived[st.cid] = true
	}
	finalCID := steps[len(steps)-1].cid
	used := map[int]bool{finalCID: true}
	queue := []int{finalCID}
	for len(queue) > 0 {
		cur := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if st, ok := stepMap[cur]; ok {
			for _, h := range st.hints {
				if !used[h] {
					used[h] = true
					queue = append(queue, h)
				}
			}
		}
	}

	// Hoist every USED original clause into a 1-line lemma with its concrete type
	// so `tripleTree.get5` and `3*a+c` are reduced ONCE instead of ~200,000 times!
	var usedOrigIDs []int
	for cid := range origMeta {
		if used[cid] {
			usedOrigIDs = append(usedOrigIDs, cid)
		}
	}
	sort.Ints(usedOrigIDs)

	// Automatic LRAT-core triple pruning: keep only triples actually referenced by
	// the verified LRAT proof so QTree stays as compact as possible for Lean 4!
	usedTIDSet := make(map[int]bool)
	for _, cid := range usedOrigIDs {
		if om := origMeta[cid]; om.tripleID >= 0 {
			usedTIDSet[om.tripleID] = true
		}
	}
	var activeTIDs []int
	for tid := range usedTIDSet {
		activeTIDs = append(activeTIDs, tid)
	}
	sort.Ints(activeTIDs)

	oldToNew := make(map[int]int, len(activeTIDs))
	activeTriples := make([]symTriple, 0, len(activeTIDs))
	for newIdx, oldTID := range activeTIDs {
		oldToNew[oldTID] = newIdx
		activeTriples = append(activeTriples, triples[oldTID])
	}
	if len(activeTriples) == 0 && len(triples) > 0 {
		activeTriples = append(activeTriples, triples[0])
	}

	treeDepth, _, qerr := qtreeDepthFor(len(activeTriples))
	if qerr != nil {
		return "", 0, qerr
	}

	proj := [3]string{"1", "2.1", "2.2"}
	var lratDecls strings.Builder
	for _, cid := range usedOrigIDs {
		om := origMeta[cid]
		if om.tripleID >= 0 {
			tRef := qtreeIdxStr(treeDepth, oldToNew[om.tripleID])
			if om.tripleDiag {
				om.origRef = fmt.Sprintf("(fun ha hk => (hE.tr %s).%s ha ha hk)", tRef, proj[om.tripleColor])
			} else {
				om.origRef = fmt.Sprintf("(hE.tr %s).%s", tRef, proj[om.tripleColor])
			}
		}
		fmt.Fprintf(&lratDecls,
			"private theorem o%d (P : Nat → Prop) (hE : CoreEnv P) : %s := %s\n",
			cid, lratClauseType(om.lits), om.origRef,
		)
		om.origRef = fmt.Sprintf("(o%d P hE)", cid)
		allMeta[cid] = om
	}

	var usedSteps []lratStep
	for _, st := range steps {
		if used[st.cid] {
			usedSteps = append(usedSteps, st)
		}
	}
	sort.Slice(usedSteps, func(i, j int) bool { return usedSteps[i].cid < usedSteps[j].cid })

	for _, st := range usedSteps {
		body, err := buildCPSProofTerm(st.lits, st.hints, allMeta, isDerived)
		if err != nil {
			return "", 0, fmt.Errorf("vade lrat lift clause %d: %w", st.cid, err)
		}
		fmt.Fprintf(&lratDecls,
			"private theorem c%d (P : Nat → Prop) (hE : CoreEnv P) : %s :=\n  %s\n",
			st.cid, lratClauseType(st.lits), body,
		)
	}

	src := emitLRATInfiniteLean4(spec, ns, thmBase, ivs, pts, activeTriples, lratDecls.String(), finalCID, len(usedSteps))
	return src, len(usedSteps), nil
}

func emitLRATInfiniteLean4(
	spec LiftSpec, ns, thmBase string,
	ivs []AffineInterval, pts []affPt, triples []symTriple,
	lratDecls string, finalCID, lemmaCount int,
) string {
	f := spec.Family
	m, b, c0 := spec.Slope, spec.Intercept, spec.MinShift
	step := f.EffectiveShiftStep()
	shiftTerm := "c"
	if step > 1 {
		shiftTerm = fmt.Sprintf("%d * c", step)
	}
	upperExpr := formatLinearLeanNat(m, b, "c")
	lowerExpr := formatLinearLeanNat(m, b-1, "c")
	eqExpr := fmt.Sprintf("%d * x + %d * y + %s = z", f.A, f.B, shiftTerm)

	// Part 1: lower bound color function & interval lemmas
	var colFn strings.Builder
	colFn.WriteString("def lowerColor (c i : Nat) : Fin 3 :=\n")
	for idx, iv := range ivs {
		if idx < len(ivs)-1 {
			kw := "if"
			if idx > 0 {
				kw = "else if"
			}
			fmt.Fprintf(&colFn, "  %s i ≤ %s then ⟨%d, by omega⟩\n", kw, formatLinearLeanNat(iv.HiM, iv.HiB, "c"), iv.Color)
		} else {
			fmt.Fprintf(&colFn, "  else ⟨%d, by omega⟩\n", iv.Color)
		}
	}

	emitColorLemma := func(targetCol int) (string, int) {
		var disj []string
		for _, iv := range ivs {
			if iv.Color == targetCol {
				disj = append(disj, fmt.Sprintf("(%s ≤ i ∧ i ≤ %s)", formatLinearLeanNat(iv.LoM, iv.LoB, "c"), formatLinearLeanNat(iv.HiM, iv.HiB, "c")))
			}
		}
		var sb strings.Builder
		fmt.Fprintf(&sb, "private theorem lower_c%d {c i : Nat} (_hc0 : c ≥ %d) (_h1 : 1 ≤ i) (_hN : i ≤ %s)\n", targetCol, c0, lowerExpr)
		fmt.Fprintf(&sb, "    (hc : lowerColor c i = ⟨%d, by omega⟩) :\n", targetCol)
		if len(disj) == 0 {
			sb.WriteString("    False := by\n")
		} else {
			fmt.Fprintf(&sb, "    %s := by\n", strings.Join(disj, " ∨\n    "))
		}
		sb.WriteString("  unfold lowerColor at hc\n")
		for idx, iv := range ivs {
			if idx < len(ivs)-1 {
				if iv.Color == targetCol {
					sb.WriteString("  split at hc; · omega\n")
				} else {
					sb.WriteString("  split at hc; · have hval := congrArg Fin.val hc; simp at hval\n")
				}
			} else {
				if iv.Color == targetCol {
					sb.WriteString("  omega\n")
				} else {
					sb.WriteString("  have hval := congrArg Fin.val hc; simp at hval\n")
				}
			}
		}
		return sb.String(), len(disj)
	}
	lem0, n0 := emitColorLemma(0)
	lem1, n1 := emitColorLemma(1)
	lem2, n2 := emitColorLemma(2)

	rcasesChain := func(name string, count int) string {
		if count <= 1 {
			return ""
		}
		parts := make([]string, count)
		for i := range parts {
			parts[i] = name
		}
		return fmt.Sprintf("rcases %s with %s <;>", name, strings.Join(parts, " | "))
	}
	buildBranchOmega := func(colIdx, count int) string {
		var sb strings.Builder
		fmt.Fprintf(&sb, "  | ⟨%d, _⟩ =>\n", colIdx)
		fmt.Fprintf(&sb, "    have hx' := lower_c%d hc0 hx1 hxN hcx\n", colIdx)
		fmt.Fprintf(&sb, "    have hy' := lower_c%d hc0 hy1 hyN (hcol1.symm.trans hcx)\n", colIdx)
		fmt.Fprintf(&sb, "    have hz' := lower_c%d hc0 hz1 hzN ((hcol1.trans hcol2).symm.trans hcx)\n", colIdx)
		if count == 0 {
			sb.WriteString("    exact hx'\n")
		} else {
			chain := strings.TrimSpace(strings.Join([]string{rcasesChain("hx'", count), rcasesChain("hy'", count), rcasesChain("hz'", count)}, "\n    "))
			if chain != "" {
				fmt.Fprintf(&sb, "    %s omega\n", chain)
			} else {
				sb.WriteString("    omega\n")
			}
		}
		return sb.String()
	}

	// Build QTree 5 (1,024), 6 (4,096), 7 (16,384), or 8 (65,536) of Nat triples (a, b, k)!
	treeDepth, treeCap, qerr := qtreeDepthFor(len(triples))
	if qerr != nil {
		treeDepth, treeCap = 8, 65536
	}
	idxType := fmt.Sprintf("Idx%d", treeDepth)
	getFn := fmt.Sprintf("get%d", treeDepth)
	allGetFn := fmt.Sprintf("all_get%d", treeDepth)
	tripleTerms := make([]string, 0, treeCap)
	for _, tr := range triples {
		tripleTerms = append(tripleTerms, fmt.Sprintf("(%d, %d, %d)", tr.i, tr.j, tr.k))
	}
	for len(tripleTerms) < treeCap {
		tripleTerms = append(tripleTerms, tripleTerms[0])
	}
	// Build chunked depth-4 subtrees (256 leaves each) so QTree 5/6/7/8 never hit
	// maxRecDepth on a single giant nested .node expression!
	subCount := treeCap / 256
	subNames := make([]string, subCount)
	subValidNames := make([]string, subCount)
	var subDefs strings.Builder
	for s := 0; s < subCount; s++ {
		subName := fmt.Sprintf("tripleSub_%d", s)
		validName := fmt.Sprintf("tripleSub_%d_valid", s)
		subNames[s] = subName
		subValidNames[s] = validName
		subExpr := buildQTreeLean(4, tripleTerms[s*256:(s+1)*256], tripleTerms[0])
		fmt.Fprintf(&subDefs, "private def %s : QTree (Nat × Nat × Nat) 4 :=\n  %s\n\nprivate theorem %s : %s.all tripleValidQ = true := by decide\n\n",
			subName, subExpr, validName, subName)
	}
	ttreeExpr := buildQTreeNodes(treeDepth-4, subNames)
	subValidSimp := strings.Join(subValidNames, ", ")

	ptLines := make([]string, len(pts))
	for i, p := range pts {
		ptLines[i] = fmt.Sprintf("(%d, %d)", p.a, p.b)
	}

	distinctPred := ""
	distinctIntro := ""
	distinctCheckSpec := ""
	distinctApply := ""
	tripleUnpack := "obtain ⟨⟨⟨⟨hbi, hbj⟩, hbk⟩, ha⟩, hb⟩ := hvalid"
	distinctProofLines := ""
	if f.Distinct {
		distinctPred = "    x ≠ y → x ≠ z → y ≠ z →\n"
		distinctIntro = " hxy hxz hyz"
		distinctCheckSpec = " &&\n  distinctAlwaysSpec pi pj && distinctAlwaysSpec pi pk && distinctAlwaysSpec pj pk"
		distinctApply = " hij hik hjk"
		tripleUnpack = "obtain ⟨⟨⟨⟨⟨⟨⟨hbi, hbj⟩, hbk⟩, ha⟩, hb⟩, hdij⟩, hdik⟩, hdjk⟩ := hvalid"
		distinctProofLines = `  have hij := distinctAlways_sound (getPt i) (getPt j) c hc hdij
  have hik := distinctAlways_sound (getPt i) (getPt k) c hc hdik
  have hjk := distinctAlways_sound (getPt j) (getPt k) c hc hdjk
`
	}

	extraSimp := ""
	if f.A > 1 || f.B > 1 {
		extraSimp += ", Nat.mul_assoc"
	}
	if f.A == 1 || f.B == 1 || step == 1 {
		extraSimp += ", Nat.one_mul"
	}

	var sb strings.Builder
	fmt.Fprintf(&sb, `/-
  AUTOMATICALLY GENERATED BY NOETHER VADE PHASE 3 (CPS LRAT-to-Lean4 Compiler)
  PURE-KERNEL LEAN 4.37.1 COMPLETE EXACT INFINITE THEOREM:

    Family:   %s
    Equation: %d*x + %d*y + %s = z   (colors = %d, distinct = %v)
    Theorem:  ∀ c ≥ %d,  R = %s

  Literature note: %s
  Minimal universal symbolic core: %d affine points, %d triples (%d CPS LRAT lemmas).
  Zero sorry, zero native_decide, zero external dependencies.
  Kernel axioms strictly [propext, Classical.choice, Quot.sound].
-/

namespace %s

set_option maxRecDepth 8192

def NoMonoShift (c N : Nat) (col : Nat → Fin 3) : Prop :=
  ∀ x y z : Nat,
    1 ≤ x → x ≤ N →
    1 ≤ y → y ≤ N →
    1 ≤ z → z ≤ N →
%s    %s →
    ¬ (col x = col y ∧ col y = col z)

/- ============================================================================
   PART 1: INFINITE LOWER BOUND — ∀ c ≥ %d, avoiding 3-coloring on {1..%s}
   ============================================================================ -/

%s
%s
%s
%s
theorem %s_lower (c : Nat) (hc0 : c ≥ %d) :
    ∃ col : Nat → Fin 3, NoMonoShift c (%s) col := by
  refine ⟨lowerColor c, ?_⟩
  intro x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hcol1, hcol2⟩
  match hcx : lowerColor c x with
%s%s%s
/- ============================================================================
   PART 2: INFINITE UPPER BOUND — ∀ c ≥ %d, forced solution on {1..%s}
   Minimal universal core: %d affine points, %d triples (%d CPS LRAT lemmas).
   ============================================================================ -/

def corePts : List (Nat × Nat) := [
  %s
]

def evalPt (p : Nat × Nat) (c : Nat) : Nat :=
  p.1 * c + p.2

def getPt (i : Nat) : Nat × Nat :=
  corePts.getD i (0, 1)

def ptInBoundsSpec (p : Nat × Nat) : Bool :=
  p.1 ≤ %d && 1 ≤ p.1 * %d + p.2 && p.1 * %d + p.2 ≤ %d * %d + %d

private theorem ptInBounds_sound (p : Nat × Nat) (c : Nat) (hc : c ≥ %d)
    (h : ptInBoundsSpec p = true) :
    1 ≤ evalPt p c ∧ evalPt p c ≤ %s := by
  unfold ptInBoundsSpec at h
  unfold evalPt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  constructor
  · have : p.1 * %d ≤ p.1 * c := Nat.mul_le_mul_left p.1 hc
    omega
  · have hmul : (%d - p.1) * %d ≤ (%d - p.1) * c := Nat.mul_le_mul_left (%d - p.1) hc
    have hmul2 : p.1 * c + (%d - p.1) * c = %d * c := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmul3 : p.1 * %d + (%d - p.1) * %d = %d * %d := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
`,
		f.Name, f.A, f.B, shiftTerm, f.Colors, f.Distinct, c0, upperExpr,
		nonEmpty(f.LiteratureNote, "Automated VADE Phase 3 CPS LRAT symbolic lifting."),
		len(pts), len(triples), lemmaCount,
		ns,
		distinctPred, eqExpr,
		c0, lowerExpr,
		colFn.String(), lem0, lem1, lem2,
		thmBase, c0, lowerExpr, distinctIntro,
		buildBranchOmega(0, n0), buildBranchOmega(1, n1), buildBranchOmega(2, n2),
		c0, upperExpr, len(pts), len(triples), lemmaCount,
		strings.Join(ptLines, ",\n  "),
		m, c0, c0, m, c0, b,
		c0, upperExpr,
		c0,
		m, c0, m, m,
		m, m,
		c0, m, c0, m, c0,
	)

	if f.Distinct {
		fmt.Fprintf(&sb, `
def distinctAlwaysSpec (p1 p2 : Nat × Nat) : Bool :=
  if p1.1 == p2.1 then p1.2 != p2.2
  else if p1.1 < p2.1 then
    p1.1 * %d + p1.2 < p2.1 * %d + p2.2 || (p1.2 > p2.2 && (p1.2 - p2.2) %% (p2.1 - p1.1) != 0)
  else
    p2.1 * %d + p2.2 < p1.1 * %d + p1.2 || (p2.2 > p1.2 && (p2.2 - p1.2) %% (p1.1 - p2.1) != 0)

private theorem distinct_lt_aux {a1 b1 a2 b2 c : Nat} (hc : c ≥ %d) (ha : a1 < a2)
    (h : a1 * %d + b1 < a2 * %d + b2 ∨ (b1 > b2 ∧ (b1 - b2) %% (a2 - a1) ≠ 0)) :
    a1 * c + b1 ≠ a2 * c + b2 := by
  have hsplit : a2 * c = a1 * c + (a2 - a1) * c := by
    rw [← Nat.add_mul]; congr 1; omega
  have hsplit0 : a2 * %d = a1 * %d + (a2 - a1) * %d := by
    rw [← Nat.add_mul]; congr 1; omega
  rcases h with hlt | ⟨hgt, hmod⟩
  · intro heq
    have hmul : (a2 - a1) * %d ≤ (a2 - a1) * c := Nat.mul_le_mul_left _ hc
    omega
  · intro heq
    have hmul : (a2 - a1) * c = b1 - b2 := by omega
    have hzero : (b1 - b2) %% (a2 - a1) = 0 := by
      rw [← hmul]; exact Nat.mul_mod_right (a2 - a1) c
    exact hmod hzero

private theorem distinctAlways_sound (p1 p2 : Nat × Nat) (c : Nat) (hc : c ≥ %d)
    (h : distinctAlwaysSpec p1 p2 = true) :
    evalPt p1 c ≠ evalPt p2 c := by
  unfold distinctAlwaysSpec at h
  unfold evalPt
  split at h
  · rename_i heq
    simp only [beq_iff_eq, bne_iff_ne] at heq h
    rw [heq]; omega
  · split at h
    · rename_i _ hlt
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      exact distinct_lt_aux hc hlt h
    · rename_i hne hnotlt
      simp only [beq_iff_eq] at hne
      have hgt : p2.1 < p1.1 := by omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
      exact Ne.symm (distinct_lt_aux hc hgt h)
`, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0, c0)
	}

	qtreeDef := emitQTreeDefs(treeDepth)

	fmt.Fprintf(&sb, `
%s

def tripleValidQ (t : Nat × Nat × Nat) : Bool :=
  let (i, j, k) := t
  let pi := getPt i
  let pj := getPt j
  let pk := getPt k
  ptInBoundsSpec pi && ptInBoundsSpec pj && ptInBoundsSpec pk &&
  (%d * pi.1 + %d * pj.1 + %d == pk.1) && (%d * pi.2 + %d * pj.2 == pk.2)%s

%sdef tripleTree : QTree (Nat × Nat × Nat) %d :=
  %s

theorem tripleTree_valid : tripleTree.all tripleValidQ = true := by
  simp only [tripleTree, QTree.all, %s, Bool.and_self]

private theorem tripleTree_no_mono (c : Nat) (hc : c ≥ %d) (col : Nat → Fin 3)
    (hAvoid : NoMonoShift c (%s) col) (tid : %s) :
    let (i, j, k) := tripleTree.%s tid
    ¬ (col (evalPt (getPt i) c) = col (evalPt (getPt j) c) ∧
       col (evalPt (getPt j) c) = col (evalPt (getPt k) c)) := by
  have hvalid := QTree.%s tripleTree tripleValidQ tid tripleTree_valid
  rcases ht : tripleTree.%s tid with ⟨i, j, k⟩
  rw [ht] at hvalid
  unfold tripleValidQ at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  %s
  have hxi := ptInBounds_sound (getPt i) c hc hbi
  have hxj := ptInBounds_sound (getPt j) c hc hbj
  have hxk := ptInBounds_sound (getPt k) c hc hbk
%s  have hsum : %d * evalPt (getPt i) c + %d * evalPt (getPt j) c + %s = evalPt (getPt k) c := by
    unfold evalPt
    have hmul : (%d * (getPt i).1 + %d * (getPt j).1 + %d) * c = (getPt k).1 * c := by
      rw [ha]
    simp only [Nat.add_mul, Nat.mul_add%s] at hmul ⊢
    omega
  exact hAvoid _ _ _ hxi.1 hxi.2 hxj.1 hxj.2 hxk.1 hxk.2%s hsum

private structure CoreEnv (P : Nat → Prop) : Prop where
  al : ∀ i, ¬P (3*i+1) → ¬P (3*i+2) → ¬P (3*i+3) → False
  am01 : ∀ i, P (3*i+1) → P (3*i+2) → False
  am02 : ∀ i, P (3*i+1) → P (3*i+3) → False
  am12 : ∀ i, P (3*i+2) → P (3*i+3) → False
  tr : ∀ tid : %s, let (a, b, k) := tripleTree.%s tid;
    (P (3*a+1) → P (3*b+1) → P (3*k+1) → False) ∧
    (P (3*a+2) → P (3*b+2) → P (3*k+2) → False) ∧
    (P (3*a+3) → P (3*b+3) → P (3*k+3) → False)
  w0 : ¬P 1 → False
  w1 : P 6 → False

%s
private theorem exists_wlog_perm (v1 v2 : Fin 3) :
    ∃ σ : Fin 3 → Fin 3,
      (∀ x y, σ x = σ y → x = y) ∧
      σ v1 = ⟨0, by omega⟩ ∧
      (σ v2).val ≠ 2 := by
  rcases v1 with ⟨a1, _ha1⟩
  rcases v2 with ⟨a2, _ha2⟩
  match a1, a2 with
  | 0, 0 | 0, 1 =>
    refine ⟨id, fun _ _ h => h, ?_, ?_⟩ <;> simp
  | 0, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, _⟩ ⟨b, _⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 1, 0 | 1, 1 =>
    refine ⟨fun x => match x.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨2, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, _⟩ ⟨b, _⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 1, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, _⟩ ⟨b, _⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 2, 0 | 2, 2 =>
    refine ⟨fun x => match x.val with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, _⟩ ⟨b, _⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp
  | 2, 1 =>
    refine ⟨fun x => match x.val with | 0 => ⟨2, by omega⟩ | 1 => ⟨1, by omega⟩ | _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro ⟨a, _⟩ ⟨b, _⟩ h; match a, b with | 0,0 | 1,1 | 2,2 => rfl | 0,1 | 0,2 | 1,0 | 1,2 | 2,0 | 2,1 => simp at h
    · simp
    · simp

theorem %s_upper (c : Nat) (hc : c ≥ %d) :
    ∀ col : Nat → Fin 3, ¬ NoMonoShift c (%s) col := by
  intro col hAvoid
  obtain ⟨σ, hInj, h0, h1ne2⟩ := exists_wlog_perm (col (evalPt (getPt 0) c)) (col (evalPt (getPt 1) c))
  let col' : Nat → Fin 3 := fun n => σ (col n)
  have hAvoid' : NoMonoShift c (%s) col' := by
    intro x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hc1, hc2⟩
    exact hAvoid x y z hx1 hxN hy1 hyN hz1 hzN%s heq ⟨hInj _ _ hc1, hInj _ _ hc2⟩
  let P : Nat → Prop := fun v => (col' (evalPt (getPt ((v - 1) / 3)) c)).val = (v - 1) %% 3
  have hAL : ∀ i, ¬P (3*i+1) → ¬P (3*i+2) → ¬P (3*i+3) → False := by
    intro i h1 h2 h3
    have hlt := (col' (evalPt (getPt i) c)).isLt
    have h0' : P (3*i+1) ↔ (col' (evalPt (getPt i) c)).val = 0 := by
      dsimp only [P]
      have e1 : (3 * i + 1 - 1) / 3 = i := by omega
      have e2 : (3 * i + 1 - 1) %% 3 = 0 := by omega
      rw [e1, e2]
    have h1' : P (3*i+2) ↔ (col' (evalPt (getPt i) c)).val = 1 := by
      dsimp only [P]
      have e1 : (3 * i + 2 - 1) / 3 = i := by omega
      have e2 : (3 * i + 2 - 1) %% 3 = 1 := by omega
      rw [e1, e2]
    have h2' : P (3*i+3) ↔ (col' (evalPt (getPt i) c)).val = 2 := by
      dsimp only [P]
      have e1 : (3 * i + 3 - 1) / 3 = i := by omega
      have e2 : (3 * i + 3 - 1) %% 3 = 2 := by omega
      rw [e1, e2]
    have : (col' (evalPt (getPt i) c)).val = 0 ∨ (col' (evalPt (getPt i) c)).val = 1 ∨ (col' (evalPt (getPt i) c)).val = 2 := by omega
    rcases this with hv0 | hv1 | hv2
    · exact h1 (h0'.mpr hv0)
    · exact h2 (h1'.mpr hv1)
    · exact h3 (h2'.mpr hv2)
  have hAM01 : ∀ i, P (3*i+1) → P (3*i+2) → False := by
    intro i h1 h2; dsimp only [P] at h1 h2
    have e1 : (3 * i + 1 - 1) / 3 = i := by omega
    have e2 : (3 * i + 2 - 1) / 3 = i := by omega
    rw [e1] at h1; rw [e2] at h2; omega
  have hAM02 : ∀ i, P (3*i+1) → P (3*i+3) → False := by
    intro i h1 h2; dsimp only [P] at h1 h2
    have e1 : (3 * i + 1 - 1) / 3 = i := by omega
    have e2 : (3 * i + 3 - 1) / 3 = i := by omega
    rw [e1] at h1; rw [e2] at h2; omega
  have hAM12 : ∀ i, P (3*i+2) → P (3*i+3) → False := by
    intro i h1 h2; dsimp only [P] at h1 h2
    have e1 : (3 * i + 2 - 1) / 3 = i := by omega
    have e2 : (3 * i + 3 - 1) / 3 = i := by omega
    rw [e1] at h1; rw [e2] at h2; omega
  have hTr : ∀ tid : %s, let (a, b, k) := tripleTree.%s tid;
      (P (3*a+1) → P (3*b+1) → P (3*k+1) → False) ∧
      (P (3*a+2) → P (3*b+2) → P (3*k+2) → False) ∧
      (P (3*a+3) → P (3*b+3) → P (3*k+3) → False) := by
    intro tid
    have hnm := tripleTree_no_mono c hc col' hAvoid' tid
    rcases ht : tripleTree.%s tid with ⟨a, b, k⟩
    rw [ht] at hnm
    refine ⟨?_, ?_, ?_⟩
    · intro ha hb hk; dsimp only [P] at ha hb hk
      have ea : (3*a+1-1)/3 = a := by omega
      have eb : (3*b+1-1)/3 = b := by omega
      have ek : (3*k+1-1)/3 = k := by omega
      rw [ea] at ha; rw [eb] at hb; rw [ek] at hk
      exact hnm ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · intro ha hb hk; dsimp only [P] at ha hb hk
      have ea : (3*a+2-1)/3 = a := by omega
      have eb : (3*b+2-1)/3 = b := by omega
      have ek : (3*k+2-1)/3 = k := by omega
      rw [ea] at ha; rw [eb] at hb; rw [ek] at hk
      exact hnm ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · intro ha hb hk; dsimp only [P] at ha hb hk
      have ea : (3*a+3-1)/3 = a := by omega
      have eb : (3*b+3-1)/3 = b := by omega
      have ek : (3*k+3-1)/3 = k := by omega
      rw [ea] at ha; rw [eb] at hb; rw [ek] at hk
      exact hnm ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hW0 : ¬P 1 → False := by
    intro h; apply h; dsimp only [P]
    have : (col' (evalPt (getPt 0) c)).val = 0 := congrArg Fin.val h0
    exact this
  have hW1 : P 6 → False := by
    intro h; dsimp only [P] at h
    exact h1ne2 h
  exact c%d P ⟨hAL, hAM01, hAM02, hAM12, hTr, hW0, hW1⟩

/-- MASTER EXACT INFINITE THEOREM (VADE Phase 3 CPS LRAT Pure-Kernel Proof). -/
theorem %s_exact (c : Nat) (hc : c ≥ %d) :
    (∃ col : Nat → Fin 3, NoMonoShift c (%s) col) ∧
    (∀ col : Nat → Fin 3, ¬ NoMonoShift c (%s) col) :=
  ⟨%s_lower c hc, %s_upper c hc⟩

end %s
`,
		qtreeDef,
		f.A, f.B, step, f.A, f.B, distinctCheckSpec,
		subDefs.String(), treeDepth, ttreeExpr, subValidSimp,
		c0, upperExpr, idxType, getFn,
		allGetFn, getFn,
		tripleUnpack,
		distinctProofLines,
		f.A, f.B, shiftTerm, f.A, f.B, step, extraSimp, distinctApply,
		idxType, getFn,
		lratDecls,
		thmBase, c0, upperExpr, upperExpr, distinctIntro, distinctIntro,
		idxType, getFn, getFn,
		finalCID,
		thmBase, c0, lowerExpr, upperExpr, thmBase, thmBase, ns,
	)

	return sb.String()
}
