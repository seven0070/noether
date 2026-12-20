package ode

import (
	"errors"
	"fmt"
	"math/big"

	"noether/internal/num"
	"noether/internal/sym"
)

const (
	defaultOrder    = 6
	minOrder        = 1
	maxOrder        = 8
	defaultMaxDepth = 20
	defaultMaxSteps = 4096
)

// Config configures a certified ODE interval enclosure run for y' = f(t, y), y(t0) in Y0.
type Config struct {
	RHS      []sym.Expr      // Vector field f(t, y); len(RHS) == len(Vars) == len(Y0)
	Vars     []string        // State variable names
	TimeVar  string          // Optional independent variable name (e.g. "t")
	T0       *num.Interval   // Initial time enclosure (nil defaults to [0, 0])
	Y0       []*num.Interval // Initial state enclosure
	StepSize *num.Rat        // Nominal step size h > 0 (exact rational)
	Steps    int             // Number of nominal steps (>= 1)
	Order    int             // Taylor expansion order p in [1, 8] (0 defaults to 6)
	Prec     uint            // Interval bit precision >= 53 (0 defaults to 128)
	// MaxSubstepDepth caps adaptive step halving depth per nominal step (0 defaults to 20; < 0 disables halving).
	MaxSubstepDepth int
	// MaxSubsteps caps total substeps emitted across all nominal steps (0 defaults to 4096).
	MaxSubsteps int
}

type encloseState struct {
	maxDepth    int
	maxSubsteps int
	prec        uint
	order       int
	steps       []Step
}

// Enclose computes a certified outward-rounded interval enclosure trajectory for y' = f(t, y)
// using Picard-Lindelof a priori box validation and interval Taylor AD recurrence.
// Returns an error (never a silently unverified Result) if the enclosure cannot be certified.
func Enclose(cfg Config) (*Result, error) {
	norm, t0, y0, err := validateConfig(cfg)
	if err != nil {
		return nil, err
	}

	maxDepth := norm.MaxSubstepDepth
	if maxDepth == 0 {
		maxDepth = defaultMaxDepth
	} else if maxDepth < 0 {
		maxDepth = 0
	}
	maxSteps := norm.MaxSubsteps
	if maxSteps <= 0 {
		maxSteps = defaultMaxSteps
	}

	st := &encloseState{
		maxDepth:    maxDepth,
		maxSubsteps: maxSteps,
		prec:        norm.Prec,
		order:       norm.Order,
		steps:       make([]Step, 0, norm.Steps),
	}

	hRat := norm.StepSize.ToBigRat()
	curT := t0
	curY := y0

	for s := 0; s < norm.Steps; s++ {
		nextT, nextY, err := encloseIntervalStep(norm, curT, curY, hRat, 0, st)
		if err != nil {
			return nil, fmt.Errorf("ode: nominal step %d failed to certify: %w", s, err)
		}
		curT = nextT
		curY = nextY
	}

	res := &Result{
		Steps:    st.steps,
		Verified: true,
	}
	if err := VerifyEnclosure(norm, res); err != nil {
		return nil, fmt.Errorf("ode: internal enclosure self-check failed: %w", err)
	}
	return res, nil
}

// VerifyEnclosure independently verifies every step of res against cfg, matching the kernel
// OdeEnclosure rule: step contiguity, initial/final coverage, Picard-Lindelof inclusion
// [YIn] + [0, h]*F([T0, T1], YHull) subseteq YHull, and recomputed interval Taylor jet +
// remainder intersected with YHull subseteq YOut.
func VerifyEnclosure(cfg Config, res *Result) error {
	if res == nil {
		return errors.New("ode: nil result")
	}
	if !res.Verified {
		return errors.New("ode: result is marked unverified")
	}
	if len(res.Steps) == 0 {
		return errors.New("ode: result contains no steps")
	}

	norm, t0, y0, err := validateConfig(cfg)
	if err != nil {
		return err
	}
	n := len(norm.Vars)
	prec := norm.Prec

	first := res.Steps[0]
	if err := checkInterval("steps[0].T0", first.T0); err != nil {
		return err
	}
	if !t0.IsSubset(first.T0) {
		return fmt.Errorf("ode: steps[0].T0 %s does not enclose initial T0 %s", first.T0, t0)
	}
	if len(first.YIn) != n {
		return fmt.Errorf("ode: steps[0].YIn length %d != %d", len(first.YIn), n)
	}
	for i := 0; i < n; i++ {
		if err := checkInterval(fmt.Sprintf("steps[0].YIn[%d]", i), first.YIn[i]); err != nil {
			return err
		}
		if !y0[i].IsSubset(first.YIn[i]) {
			return fmt.Errorf("ode: steps[0].YIn[%d] %s does not enclose Y0[%d] %s", i, first.YIn[i], i, y0[i])
		}
	}

	for idx, st := range res.Steps {
		if st.Order < minOrder || st.Order > maxOrder {
			return fmt.Errorf("ode: step %d order %d out of range [%d, %d]", idx, st.Order, minOrder, maxOrder)
		}
		if err := checkInterval(fmt.Sprintf("step[%d].T0", idx), st.T0); err != nil {
			return err
		}
		if err := checkInterval(fmt.Sprintf("step[%d].T1", idx), st.T1); err != nil {
			return err
		}
		if st.T0.Lo.Cmp(st.T1.Lo) > 0 || st.T0.Hi.Cmp(st.T1.Hi) > 0 {
			return fmt.Errorf("ode: step %d has backwards time interval %s -> %s", idx, st.T0, st.T1)
		}
		if len(st.YIn) != n || len(st.YHull) != n || len(st.YOut) != n {
			return fmt.Errorf("ode: step %d state vector length mismatch (got %d/%d/%d, want %d)",
				idx, len(st.YIn), len(st.YHull), len(st.YOut), n)
		}
		for i := 0; i < n; i++ {
			if err := checkInterval(fmt.Sprintf("step[%d].YIn[%d]", idx, i), st.YIn[i]); err != nil {
				return err
			}
			if err := checkInterval(fmt.Sprintf("step[%d].YHull[%d]", idx, i), st.YHull[i]); err != nil {
				return err
			}
			if err := checkInterval(fmt.Sprintf("step[%d].YOut[%d]", idx, i), st.YOut[i]); err != nil {
				return err
			}
		}

		// Step contiguity check.
		if idx > 0 {
			prev := res.Steps[idx-1]
			if !prev.T1.IsSubset(st.T0) {
				return fmt.Errorf("ode: step %d T0 %s is not contiguous with step %d T1 %s", idx, st.T0, idx-1, prev.T1)
			}
			for i := 0; i < n; i++ {
				if !prev.YOut[i].IsSubset(st.YIn[i]) {
					return fmt.Errorf("ode: step %d YIn[%d] %s does not enclose step %d YOut[%d] %s",
						idx, i, st.YIn[i], idx-1, i, prev.YOut[i])
				}
			}
		}

		// Picard-Lindelof check: [YIn] + [0, h] * F([T0, T1], YHull) subseteq YHull.
		tHull := st.T0.Hull(st.T1).RoundTo(prec)
		hEval := stepWidth(st.T0, st.T1, prec)
		zeroToH := zeroToUpper(hEval.Hi, prec)
		env := buildIntervalEnv(norm.Vars, norm.TimeVar, tHull, st.YHull, prec)
		for i := 0; i < n; i++ {
			fi, err := sym.EvalInterval(norm.RHS[i], env, prec)
			if err != nil {
				return fmt.Errorf("ode: step %d Picard-Lindelof eval failed for RHS[%d]: %w", idx, i, err)
			}
			if !fi.IsFinite() {
				return fmt.Errorf("ode: step %d Picard-Lindelof RHS[%d] is non-finite: %s", idx, i, fi)
			}
			picard := st.YIn[i].RoundTo(prec).Add(zeroToH.Mul(fi)).RoundTo(prec)
			if !picard.IsSubset(st.YHull[i]) {
				return fmt.Errorf("ode: step %d var %s failed Picard-Lindelof: %s not subset of %s",
					idx, norm.Vars[i], picard, st.YHull[i])
			}
		}

		// Recompute Taylor coefficients on (T0, YIn) and remainder on (THull, YHull).
		yInR := roundSlice(st.YIn, prec)
		yHullR := roundSlice(st.YHull, prec)
		t0R := st.T0.RoundTo(prec)

		yTaylor, err := computeTaylorJet(norm.RHS, norm.Vars, norm.TimeVar, t0R, yInR, st.Order, prec)
		if err != nil {
			return fmt.Errorf("ode: step %d Taylor jet failed: %w", idx, err)
		}
		bRem, err := computeTaylorJet(norm.RHS, norm.Vars, norm.TimeVar, tHull, yHullR, st.Order+1, prec)
		if err != nil {
			return fmt.Errorf("ode: step %d Taylor remainder failed: %w", idx, err)
		}
		expected, err := computeStepOut(yTaylor, bRem, hEval, yHullR, st.Order, prec)
		if err != nil {
			return fmt.Errorf("ode: step %d Taylor enclosure failed: %w", idx, err)
		}
		for i := 0; i < n; i++ {
			if !expected[i].IsSubset(st.YOut[i]) {
				return fmt.Errorf("ode: step %d var %s YOut %s does not enclose recomputed Taylor bound %s",
					idx, norm.Vars[i], st.YOut[i], expected[i])
			}
		}
	}

	// Exact rational check that final T1 encloses T0 + Steps * StepSize.
	last := res.Steps[len(res.Steps)-1]
	totalRat := new(big.Rat).Mul(norm.StepSize.ToBigRat(), big.NewRat(int64(norm.Steps), 1))
	t0LoR, _ := t0.Lo.Rat(nil)
	t0HiR, _ := t0.Hi.Rat(nil)
	tEndLo := new(big.Rat).Add(t0LoR, totalRat)
	tEndHi := new(big.Rat).Add(t0HiR, totalRat)
	lastLoR, _ := last.T1.Lo.Rat(nil)
	lastHiR, _ := last.T1.Hi.Rat(nil)
	if lastLoR.Cmp(tEndLo) > 0 || lastHiR.Cmp(tEndHi) < 0 {
		return fmt.Errorf("ode: final T1 %s does not enclose target end time", last.T1)
	}

	return nil
}

func validateConfig(cfg Config) (Config, *num.Interval, []*num.Interval, error) {
	n := len(cfg.RHS)
	if n == 0 {
		return cfg, nil, nil, errors.New("ode: empty RHS")
	}
	if len(cfg.Vars) != n {
		return cfg, nil, nil, fmt.Errorf("ode: len(Vars)=%d != len(RHS)=%d", len(cfg.Vars), n)
	}
	if len(cfg.Y0) != n {
		return cfg, nil, nil, fmt.Errorf("ode: len(Y0)=%d != len(RHS)=%d", len(cfg.Y0), n)
	}

	seen := make(map[string]struct{}, n)
	for i, v := range cfg.Vars {
		if v == "" {
			return cfg, nil, nil, fmt.Errorf("ode: empty variable name at index %d", i)
		}
		if _, dup := seen[v]; dup {
			return cfg, nil, nil, fmt.Errorf("ode: duplicate variable name %q", v)
		}
		seen[v] = struct{}{}
	}
	if cfg.TimeVar != "" {
		if _, dup := seen[cfg.TimeVar]; dup {
			return cfg, nil, nil, fmt.Errorf("ode: TimeVar %q collides with state variable", cfg.TimeVar)
		}
	}
	for i, e := range cfg.RHS {
		if e == nil {
			return cfg, nil, nil, fmt.Errorf("ode: RHS[%d] is nil", i)
		}
	}
	if cfg.StepSize == nil || cfg.StepSize.Sign() <= 0 {
		return cfg, nil, nil, errors.New("ode: StepSize must be strictly positive")
	}
	if cfg.Steps <= 0 {
		return cfg, nil, nil, errors.New("ode: Steps must be >= 1")
	}

	order := cfg.Order
	if order == 0 {
		order = defaultOrder
	}
	if order < minOrder || order > maxOrder {
		return cfg, nil, nil, fmt.Errorf("ode: Order %d out of range [%d, %d]", order, minOrder, maxOrder)
	}
	prec := normPrec(cfg.Prec)

	var t0 *num.Interval
	if cfg.T0 == nil {
		t0 = num.NewIntervalFromInt(num.NewInt(0), prec)
	} else {
		if err := checkInterval("T0", cfg.T0); err != nil {
			return cfg, nil, nil, err
		}
		t0 = cfg.T0.RoundTo(prec)
	}

	y0 := make([]*num.Interval, n)
	for i, iv := range cfg.Y0 {
		if err := checkInterval(fmt.Sprintf("Y0[%d]", i), iv); err != nil {
			return cfg, nil, nil, err
		}
		y0[i] = iv.RoundTo(prec)
	}

	norm := cfg
	norm.Order = order
	norm.Prec = prec
	norm.T0 = t0
	norm.Y0 = y0
	return norm, t0, y0, nil
}

func normPrec(prec uint) uint {
	if prec == 0 {
		return num.DefaultPrec
	}
	if prec < num.MinPrec {
		return num.MinPrec
	}
	return prec
}

func checkInterval(name string, iv *num.Interval) error {
	if iv == nil || iv.Lo == nil || iv.Hi == nil {
		return fmt.Errorf("ode: nil interval for %s", name)
	}
	if !iv.IsFinite() {
		return fmt.Errorf("ode: non-finite interval for %s: %s", name, iv)
	}
	if iv.Lo.Cmp(iv.Hi) > 0 {
		return fmt.Errorf("ode: inverted interval for %s: %s", name, iv)
	}
	return nil
}

func roundSlice(in []*num.Interval, prec uint) []*num.Interval {
	out := make([]*num.Interval, len(in))
	for i, iv := range in {
		out[i] = iv.RoundTo(prec)
	}
	return out
}

func stepWidth(t0, t1 *num.Interval, prec uint) *num.Interval {
	h := t1.RoundTo(prec).Sub(t0.RoundTo(prec)).RoundTo(prec)
	if h.Lo.Sign() < 0 {
		h.Lo = new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).SetInt64(0)
	}
	return h
}

func zeroToUpper(hi *big.Float, prec uint) *num.Interval {
	z := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).SetInt64(0)
	h := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Set(hi)
	if h.Sign() < 0 {
		h.SetInt64(0)
	}
	iv, err := num.NewInterval(z, h, prec)
	if err != nil {
		return num.NewIntervalFromInt(num.NewInt(0), prec)
	}
	return iv
}

func buildIntervalEnv(vars []string, timeVar string, tIV *num.Interval, y []*num.Interval, prec uint) map[string]*num.Interval {
	capHint := len(vars)
	if timeVar != "" {
		capHint++
	}
	env := make(map[string]*num.Interval, capHint)
	if timeVar != "" {
		env[timeVar] = tIV.RoundTo(prec)
	}
	for i, name := range vars {
		env[name] = y[i].RoundTo(prec)
	}
	return env
}

// encloseIntervalStep tries to certify [t0, t0+hRat] starting from yIn, recursively halving hRat on failure.
func encloseIntervalStep(cfg Config, t0 *num.Interval, yIn []*num.Interval, hRat *big.Rat, depth int, st *encloseState) (*num.Interval, []*num.Interval, error) {
	if st.steps != nil && len(st.steps) >= st.maxSubsteps {
		return nil, nil, fmt.Errorf("ode: exceeded max substeps (%d) at t=%s", st.maxSubsteps, t0)
	}

	prec := st.prec
	order := st.order
	hIV := num.NewIntervalFromBigRat(hRat, prec)
	t1 := t0.Add(hIV).RoundTo(prec)
	tHull := t0.Hull(t1).RoundTo(prec)
	hEval := stepWidth(t0, t1, prec)
	zeroToH := zeroToUpper(hEval.Hi, prec)

	// Fast-fail if the Taylor jet itself is undefined on YIn (halving h cannot fix a singularity in YIn).
	yTaylor, jetErr := computeTaylorJet(cfg.RHS, cfg.Vars, cfg.TimeVar, t0, yIn, order, prec)
	if jetErr != nil {
		return nil, nil, fmt.Errorf("ode: Taylor jet undefined on state %v at t=%s: %w", yIn, t0, jetErr)
	}

	// Find validated Picard-Lindelof box B and certify Taylor remainder on B.
	box, yOut, err := tryCertifyStep(cfg, tHull, yIn, yTaylor, hEval, zeroToH, order, prec)
	if err == nil {
		st.steps = append(st.steps, Step{
			T0:    t0.Clone(),
			T1:    t1.Clone(),
			YIn:   roundSlice(yIn, prec),
			YHull: roundSlice(box, prec),
			YOut:  roundSlice(yOut, prec),
			Order: order,
		})
		return t1, yOut, nil
	}

	if depth >= st.maxDepth {
		return nil, nil, fmt.Errorf("ode: cannot certify step h=%s at t=%s (max depth %d reached): %w",
			hRat.FloatString(10), t0, st.maxDepth, err)
	}
	if len(st.steps) >= st.maxSubsteps {
		return nil, nil, fmt.Errorf("ode: exceeded max substeps (%d) at t=%s: %w", st.maxSubsteps, t0, err)
	}

	half := new(big.Rat).Quo(hRat, big.NewRat(2, 1))
	tMid, yMid, err1 := encloseIntervalStep(cfg, t0, yIn, half, depth+1, st)
	if err1 != nil {
		return nil, nil, err1
	}
	return encloseIntervalStep(cfg, tMid, yMid, half, depth+1, st)
}

func tryCertifyStep(cfg Config, tHull *num.Interval, yIn []*num.Interval, yTaylor []*taylor, hEval, zeroToH *num.Interval, order int, prec uint) ([]*num.Interval, []*num.Interval, error) {
	box, err := findPicardBox(cfg.RHS, cfg.Vars, cfg.TimeVar, tHull, yIn, zeroToH, prec)
	if err != nil {
		return nil, nil, err
	}
	bRem, err := computeTaylorJet(cfg.RHS, cfg.Vars, cfg.TimeVar, tHull, box, order+1, prec)
	if err != nil {
		return nil, nil, err
	}
	yOut, err := computeStepOut(yTaylor, bRem, hEval, box, order, prec)
	if err != nil {
		return nil, nil, err
	}
	return box, yOut, nil
}

func findPicardBox(rhs []sym.Expr, vars []string, timeVar string, tHull *num.Interval, yIn []*num.Interval, zeroToH *num.Interval, prec uint) ([]*num.Interval, error) {
	n := len(vars)
	absMin := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetInt64(1)
	absMin.SetMantExp(absMin, -int(prec/2)) // ~1.8e-19 at 128-bit

	// Initial Euler predictor enclosure from YIn.
	env0 := buildIntervalEnv(vars, timeVar, tHull, yIn, prec)
	pred := make([]*num.Interval, n)
	for i := 0; i < n; i++ {
		fi, err := sym.EvalInterval(rhs[i], env0, prec)
		if err != nil {
			return nil, fmt.Errorf("picard initial eval RHS[%d]: %w", i, err)
		}
		if !fi.IsFinite() {
			return nil, fmt.Errorf("picard initial RHS[%d] non-finite", i)
		}
		pred[i] = yIn[i].Add(zeroToH.Mul(fi)).RoundTo(prec)
	}

	// Build initial candidate box with small inflation so strict inclusion can hold even for y'=0.
	base := make([]*num.Interval, n)
	for i := 0; i < n; i++ {
		base[i] = yIn[i].Hull(pred[i]).RoundTo(prec)
	}
	initRel := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(0.05)
	box := make([]*num.Interval, n)
	for i := 0; i < n; i++ {
		box[i] = inflateSymmetric(base[i], initRel, absMin, prec)
	}

	// If initial symmetric inflation accidentally hits a domain boundary (e.g. ln/sqrt near 0), retry smaller.
	if _, err := evalRHS(rhs, vars, timeVar, tHull, box, prec); err != nil {
		tinyRel := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(1e-6)
		for i := 0; i < n; i++ {
			box[i] = inflateSymmetric(base[i], tinyRel, absMin, prec)
		}
	}

	const maxInflate = 16
	relSched := []float64{0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5}
	for iter := 0; iter < maxInflate; iter++ {
		fb, err := evalRHS(rhs, vars, timeVar, tHull, box, prec)
		if err != nil {
			return nil, fmt.Errorf("picard box eval failed: %w", err)
		}
		allStrict := true
		next := make([]*num.Interval, n)
		for i := 0; i < n; i++ {
			next[i] = yIn[i].Add(zeroToH.Mul(fb[i])).RoundTo(prec)
			if !next[i].IsFinite() {
				return nil, fmt.Errorf("picard box diverged for var %s", vars[i])
			}
			if !next[i].IsStrictSubset(box[i]) {
				allStrict = false
			}
		}
		if allStrict {
			// Optionally tighten B once or twice to improve Taylor remainder quality.
			box = tightenPicardBox(rhs, vars, timeVar, tHull, yIn, zeroToH, box, next, absMin, prec)
			return box, nil
		}

		// Directional epsilon-inflation: expand only sides violating strict containment.
		rf := relSched[len(relSched)-1]
		if iter < len(relSched) {
			rf = relSched[iter]
		}
		relF := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(rf)
		for i := 0; i < n; i++ {
			merged := box[i].Hull(next[i]).RoundTo(prec)
			loNeed := next[i].Lo.Cmp(box[i].Lo) <= 0
			hiNeed := next[i].Hi.Cmp(box[i].Hi) >= 0
			box[i] = inflateDirectional(merged, loNeed, hiNeed, relF, absMin, prec)
		}
	}

	return nil, errors.New("picard-lindelof box did not converge")
}

func tightenPicardBox(rhs []sym.Expr, vars []string, timeVar string, tHull *num.Interval, yIn []*num.Interval, zeroToH *num.Interval, best, lastNext []*num.Interval, absMin *big.Float, prec uint) []*num.Interval {
	n := len(vars)
	tightRel := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).SetFloat64(0.02)
	for pass := 0; pass < 2; pass++ {
		cand := make([]*num.Interval, n)
		for i := 0; i < n; i++ {
			cand[i] = inflateSymmetric(lastNext[i], tightRel, absMin, prec)
			inter, ok := cand[i].Intersect(best[i])
			if !ok {
				return best
			}
			cand[i] = inter
		}
		fb, err := evalRHS(rhs, vars, timeVar, tHull, cand, prec)
		if err != nil {
			return best
		}
		okAll := true
		next := make([]*num.Interval, n)
		for i := 0; i < n; i++ {
			next[i] = yIn[i].Add(zeroToH.Mul(fb[i])).RoundTo(prec)
			if !next[i].IsFinite() || !next[i].IsStrictSubset(cand[i]) {
				okAll = false
				break
			}
		}
		if !okAll {
			return best
		}
		best = cand
		lastNext = next
	}
	return best
}

func evalRHS(rhs []sym.Expr, vars []string, timeVar string, tHull *num.Interval, box []*num.Interval, prec uint) ([]*num.Interval, error) {
	env := buildIntervalEnv(vars, timeVar, tHull, box, prec)
	out := make([]*num.Interval, len(rhs))
	for i, e := range rhs {
		v, err := sym.EvalInterval(e, env, prec)
		if err != nil {
			return nil, err
		}
		if !v.IsFinite() {
			return nil, fmt.Errorf("non-finite RHS[%d]", i)
		}
		out[i] = v
	}
	return out, nil
}

func marginFor(iv *num.Interval, rel, absMin *big.Float, prec uint) *big.Float {
	w := iv.WidthBig()
	m := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Mul(w, rel)
	absHi := iv.Abs().Hi
	scaled := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Mul(absHi, rel)
	scaled.SetMantExp(scaled, -4) // / 16
	if scaled.Cmp(m) > 0 {
		m = scaled
	}
	if absMin.Cmp(m) > 0 {
		m = new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Set(absMin)
	}
	return m
}

func inflateSymmetric(iv *num.Interval, rel, absMin *big.Float, prec uint) *num.Interval {
	m := marginFor(iv, rel, absMin, prec)
	lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).Sub(iv.Lo, m)
	hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Add(iv.Hi, m)
	out, _ := num.NewInterval(lo, hi, prec)
	return out
}

func inflateDirectional(iv *num.Interval, expandLo, expandHi bool, rel, absMin *big.Float, prec uint) *num.Interval {
	m := marginFor(iv, rel, absMin, prec)
	lo := new(big.Float).SetPrec(prec).SetMode(big.ToNegativeInf).Set(iv.Lo)
	hi := new(big.Float).SetPrec(prec).SetMode(big.ToPositiveInf).Set(iv.Hi)
	if expandLo {
		lo.Sub(lo, m)
	}
	if expandHi {
		hi.Add(hi, m)
	}
	out, _ := num.NewInterval(lo, hi, prec)
	return out
}

func evalTaylorPoly(coeffs []*num.Interval, h *num.Interval) *num.Interval {
	p := len(coeffs) - 1
	acc := coeffs[p].Clone()
	for k := p - 1; k >= 0; k-- {
		acc = acc.Mul(h).Add(coeffs[k])
	}
	return acc
}

func computeStepOut(yTaylor []*taylor, bRem []*taylor, h *num.Interval, box []*num.Interval, order int, prec uint) ([]*num.Interval, error) {
	hPow, err := h.PowInt(int64(order + 1))
	if err != nil {
		return nil, err
	}
	out := make([]*num.Interval, len(yTaylor))
	for i := range yTaylor {
		poly := evalTaylorPoly(yTaylor[i].c[:order+1], h)
		rem := hPow.Mul(bRem[i].c[order+1])
		total := poly.Add(rem).RoundTo(prec)
		if !total.IsFinite() {
			return nil, fmt.Errorf("non-finite Taylor enclosure for var %d", i)
		}
		inter, ok := total.Intersect(box[i])
		if !ok {
			return nil, fmt.Errorf("empty intersection between Taylor enclosure and Picard-Lindelof box for var %d", i)
		}
		out[i] = inter.RoundTo(prec)
	}
	return out, nil
}

// --- Interval Taylor AD arithmetic ---

// taylor holds normalized Taylor coefficients c[k] enclosing (1/k!) * d^k/dτ^k.
type taylor struct {
	c []*num.Interval
}

func newTaylorConst(val *num.Interval, order int, prec uint) *taylor {
	c := make([]*num.Interval, order+1)
	c[0] = val.RoundTo(prec)
	zero := num.NewIntervalFromInt(num.NewInt(0), prec)
	for k := 1; k <= order; k++ {
		c[k] = zero.Clone()
	}
	return &taylor{c: c}
}

func newTaylorTime(t0 *num.Interval, order int, prec uint) *taylor {
	t := newTaylorConst(t0, order, prec)
	if order >= 1 {
		t.c[1] = num.NewIntervalFromInt(num.NewInt(1), prec)
	}
	return t
}

func (a *taylor) prefix(order int) *taylor {
	c := make([]*num.Interval, order+1)
	for k := 0; k <= order; k++ {
		c[k] = a.c[k].Clone()
	}
	return &taylor{c: c}
}

func computeTaylorJet(rhs []sym.Expr, vars []string, timeVar string, t0 *num.Interval, y0 []*num.Interval, order int, prec uint) ([]*taylor, error) {
	n := len(vars)
	y := make([]*taylor, n)
	for i := 0; i < n; i++ {
		y[i] = &taylor{c: make([]*num.Interval, order+1)}
		y[i].c[0] = y0[i].RoundTo(prec)
	}

	for k := 0; k < order; k++ {
		env := make(map[string]*taylor, n+1)
		if timeVar != "" {
			env[timeVar] = newTaylorTime(t0, k, prec)
		}
		for i, name := range vars {
			env[name] = y[i].prefix(k)
		}
		kPlus1 := num.NewIntervalFromInt(num.NewInt(int64(k+1)), prec)
		for i, expr := range rhs {
			fk, err := evalTaylorExpr(expr, env, k, prec)
			if err != nil {
				return nil, fmt.Errorf("RHS[%d] order %d: %w", i, k, err)
			}
			coeff, err := fk.c[k].Div(kPlus1)
			if err != nil {
				return nil, err
			}
			if !coeff.IsFinite() {
				return nil, fmt.Errorf("RHS[%d] order %d produced non-finite coefficient", i, k+1)
			}
			y[i].c[k+1] = coeff.RoundTo(prec)
		}
	}
	return y, nil
}

func evalTaylorExpr(e sym.Expr, env map[string]*taylor, order int, prec uint) (*taylor, error) {
	if e == nil {
		return nil, errors.New("nil symbolic expression")
	}
	switch x := e.(type) {
	case *sym.ConstExpr:
		return newTaylorConst(num.NewIntervalFromBigRat(x.Val, prec), order, prec), nil
	case *sym.VarExpr:
		t, ok := env[x.Name]
		if !ok {
			return nil, fmt.Errorf("unbound variable %q", x.Name)
		}
		return t.prefix(order), nil
	case *sym.AddExpr:
		acc := newTaylorConst(num.NewIntervalFromInt(num.NewInt(0), prec), order, prec)
		for _, term := range x.Terms {
			v, err := evalTaylorExpr(term, env, order, prec)
			if err != nil {
				return nil, err
			}
			acc = taylorAdd(acc, v, prec)
		}
		return acc, nil
	case *sym.MulExpr:
		acc := newTaylorConst(num.NewIntervalFromInt(num.NewInt(1), prec), order, prec)
		for _, fac := range x.Factors {
			v, err := evalTaylorExpr(fac, env, order, prec)
			if err != nil {
				return nil, err
			}
			acc = taylorMul(acc, v, prec)
		}
		return acc, nil
	case *sym.PowExpr:
		base, err := evalTaylorExpr(x.Base, env, order, prec)
		if err != nil {
			return nil, err
		}
		if ec, ok := x.Exp.(*sym.ConstExpr); ok {
			return taylorPowRat(base, ec.Val, order, prec)
		}
		ex, err := evalTaylorExpr(x.Exp, env, order, prec)
		if err != nil {
			return nil, err
		}
		lnB, err := taylorLn(base, prec)
		if err != nil {
			return nil, err
		}
		return taylorExp(taylorMul(ex, lnB, prec), prec)
	case *sym.CallExpr:
		if len(x.Args) != 1 {
			return nil, fmt.Errorf("function %q expects 1 argument, got %d", x.Fn, len(x.Args))
		}
		arg, err := evalTaylorExpr(x.Args[0], env, order, prec)
		if err != nil {
			return nil, err
		}
		switch x.Fn {
		case "sin":
			s, _, err := taylorSinCos(arg, prec)
			return s, err
		case "cos":
			_, c, err := taylorSinCos(arg, prec)
			return c, err
		case "tan":
			s, c, err := taylorSinCos(arg, prec)
			if err != nil {
				return nil, err
			}
			return taylorDiv(s, c, prec)
		case "exp":
			return taylorExp(arg, prec)
		case "ln":
			return taylorLn(arg, prec)
		case "sqrt":
			return taylorSqrt(arg, prec)
		case "abs":
			return taylorAbs(arg, order, prec)
		default:
			return nil, fmt.Errorf("unsupported function %q", x.Fn)
		}
	default:
		return nil, fmt.Errorf("unsupported sym.Expr node %T", e)
	}
}

func taylorAdd(a, b *taylor, prec uint) *taylor {
	c := make([]*num.Interval, len(a.c))
	for k := range a.c {
		c[k] = a.c[k].Add(b.c[k]).RoundTo(prec)
	}
	return &taylor{c: c}
}

func taylorNeg(a *taylor, prec uint) *taylor {
	c := make([]*num.Interval, len(a.c))
	for k := range a.c {
		c[k] = a.c[k].Neg().RoundTo(prec)
	}
	return &taylor{c: c}
}

func taylorMul(a, b *taylor, prec uint) *taylor {
	n := len(a.c)
	c := make([]*num.Interval, n)
	for k := 0; k < n; k++ {
		acc := num.NewIntervalFromInt(num.NewInt(0), prec)
		for j := 0; j <= k; j++ {
			acc = acc.Add(a.c[j].Mul(b.c[k-j]))
		}
		c[k] = acc.RoundTo(prec)
	}
	return &taylor{c: c}
}

func taylorSquare(a *taylor, prec uint) *taylor {
	n := len(a.c)
	two := num.NewIntervalFromInt(num.NewInt(2), prec)
	c := make([]*num.Interval, n)
	for k := 0; k < n; k++ {
		acc := num.NewIntervalFromInt(num.NewInt(0), prec)
		if k > 0 {
			half := (k - 1) / 2
			for j := 0; j <= half; j++ {
				acc = acc.Add(a.c[j].Mul(a.c[k-j]))
			}
			acc = acc.Mul(two)
		}
		if k%2 == 0 {
			sq, _ := a.c[k/2].PowInt(2)
			acc = acc.Add(sq)
		}
		c[k] = acc.RoundTo(prec)
	}
	return &taylor{c: c}
}

func taylorDiv(a, b *taylor, prec uint) (*taylor, error) {
	if b.c[0].ContainsZero() {
		return nil, fmt.Errorf("Taylor division by interval containing zero: %s", b.c[0])
	}
	n := len(a.c)
	c := make([]*num.Interval, n)
	w0, err := a.c[0].Div(b.c[0])
	if err != nil {
		return nil, err
	}
	c[0] = w0.RoundTo(prec)
	for k := 1; k < n; k++ {
		acc := a.c[k].RoundTo(prec)
		for j := 1; j <= k; j++ {
			acc = acc.Sub(b.c[j].Mul(c[k-j]))
		}
		wk, err := acc.Div(b.c[0])
		if err != nil {
			return nil, err
		}
		c[k] = wk.RoundTo(prec)
	}
	return &taylor{c: c}, nil
}

func taylorPowRat(base *taylor, r *big.Rat, order int, prec uint) (*taylor, error) {
	if r == nil {
		return nil, errors.New("nil exponent")
	}
	if r.IsInt() && r.Num().IsInt64() {
		return taylorPowInt(base, r.Num().Int64(), order, prec)
	}
	// Exact sqrt / reciprocal sqrt fast paths.
	if r.Cmp(big.NewRat(1, 2)) == 0 {
		return taylorSqrt(base, prec)
	}
	if r.Cmp(big.NewRat(-1, 2)) == 0 {
		s, err := taylorSqrt(base, prec)
		if err != nil {
			return nil, err
		}
		return taylorDiv(newTaylorConst(num.NewIntervalFromInt(num.NewInt(1), prec), order, prec), s, prec)
	}
	rIV := newTaylorConst(num.NewIntervalFromBigRat(r, prec), order, prec)
	if base.c[0].Lo.Sign() > 0 {
		lnB, err := taylorLn(base, prec)
		if err != nil {
			return nil, err
		}
		return taylorExp(taylorMul(rIV, lnB, prec), prec)
	}
	// Odd-denominator rational power of a strictly negative interval.
	if new(big.Int).And(r.Denom(), big.NewInt(1)).Sign() != 0 && base.c[0].Hi.Sign() < 0 {
		negB := taylorNeg(base, prec)
		lnNeg, err := taylorLn(negB, prec)
		if err != nil {
			return nil, err
		}
		mag, err := taylorExp(taylorMul(rIV, lnNeg, prec), prec)
		if err != nil {
			return nil, err
		}
		if new(big.Int).And(r.Num(), big.NewInt(1)).Sign() != 0 {
			return taylorNeg(mag, prec), nil
		}
		return mag, nil
	}
	return nil, fmt.Errorf("Taylor non-integer power %s invalid on interval %s", r.RatString(), base.c[0])
}

func taylorPowInt(base *taylor, n int64, order int, prec uint) (*taylor, error) {
	if n == 0 {
		return newTaylorConst(num.NewIntervalFromInt(num.NewInt(1), prec), order, prec), nil
	}
	if n == 1 {
		return base.prefix(order), nil
	}
	if n < 0 {
		absN := uint64(-n)
		pos := taylorPowPosUint(base, absN, order, prec)
		return taylorDiv(newTaylorConst(num.NewIntervalFromInt(num.NewInt(1), prec), order, prec), pos, prec)
	}
	return taylorPowPosUint(base, uint64(n), order, prec), nil
}

func taylorPowPosUint(base *taylor, n uint64, order int, prec uint) *taylor {
	res := newTaylorConst(num.NewIntervalFromInt(num.NewInt(1), prec), order, prec)
	cur := base.prefix(order)
	for n > 0 {
		if n&1 == 1 {
			res = taylorMul(res, cur, prec)
		}
		n >>= 1
		if n > 0 {
			cur = taylorSquare(cur, prec)
		}
	}
	return res
}

func taylorSqrt(a *taylor, prec uint) (*taylor, error) {
	if a.c[0].Lo.Sign() <= 0 {
		return nil, fmt.Errorf("Taylor sqrt requires strictly positive base interval, got %s", a.c[0])
	}
	w0, err := a.c[0].Sqrt()
	if err != nil {
		return nil, err
	}
	if w0.Lo.Sign() <= 0 {
		return nil, fmt.Errorf("Taylor sqrt denominator underflowed to non-positive: %s", w0)
	}
	n := len(a.c)
	c := make([]*num.Interval, n)
	c[0] = w0.RoundTo(prec)
	two := num.NewIntervalFromInt(num.NewInt(2), prec)
	denom := two.Mul(c[0]).RoundTo(prec)
	for k := 1; k < n; k++ {
		midSum := num.NewIntervalFromInt(num.NewInt(0), prec)
		half := (k - 1) / 2
		for j := 1; j <= half; j++ {
			midSum = midSum.Add(c[j].Mul(c[k-j]))
		}
		midSum = midSum.Mul(two)
		if k%2 == 0 {
			sq, _ := c[k/2].PowInt(2)
			midSum = midSum.Add(sq)
		}
		wk, err := a.c[k].Sub(midSum).Div(denom)
		if err != nil {
			return nil, err
		}
		c[k] = wk.RoundTo(prec)
	}
	return &taylor{c: c}, nil
}

func taylorExp(u *taylor, prec uint) (*taylor, error) {
	w0, err := num.IVExp(u.c[0].RoundTo(prec))
	if err != nil {
		return nil, err
	}
	n := len(u.c)
	c := make([]*num.Interval, n)
	c[0] = w0.RoundTo(prec)
	for k := 1; k < n; k++ {
		acc := num.NewIntervalFromInt(num.NewInt(0), prec)
		for j := 1; j <= k; j++ {
			jIV := num.NewIntervalFromInt(num.NewInt(int64(j)), prec)
			acc = acc.Add(jIV.Mul(u.c[j]).Mul(c[k-j]))
		}
		wk, err := acc.Div(num.NewIntervalFromInt(num.NewInt(int64(k)), prec))
		if err != nil {
			return nil, err
		}
		c[k] = wk.RoundTo(prec)
	}
	return &taylor{c: c}, nil
}

func taylorLn(u *taylor, prec uint) (*taylor, error) {
	if u.c[0].Lo.Sign() <= 0 {
		return nil, fmt.Errorf("Taylor ln requires strictly positive base interval, got %s", u.c[0])
	}
	w0, err := num.IVLn(u.c[0].RoundTo(prec))
	if err != nil {
		return nil, err
	}
	n := len(u.c)
	c := make([]*num.Interval, n)
	c[0] = w0.RoundTo(prec)
	for k := 1; k < n; k++ {
		acc := num.NewIntervalFromInt(num.NewInt(0), prec)
		for j := 1; j < k; j++ {
			jIV := num.NewIntervalFromInt(num.NewInt(int64(j)), prec)
			acc = acc.Add(jIV.Mul(c[j]).Mul(u.c[k-j]))
		}
		scaled, err := acc.Div(num.NewIntervalFromInt(num.NewInt(int64(k)), prec))
		if err != nil {
			return nil, err
		}
		wk, err := u.c[k].Sub(scaled).Div(u.c[0])
		if err != nil {
			return nil, err
		}
		c[k] = wk.RoundTo(prec)
	}
	return &taylor{c: c}, nil
}

func taylorSinCos(u *taylor, prec uint) (*taylor, *taylor, error) {
	s0, err := num.IVSin(u.c[0].RoundTo(prec))
	if err != nil {
		return nil, nil, err
	}
	c0, err := num.IVCos(u.c[0].RoundTo(prec))
	if err != nil {
		return nil, nil, err
	}
	n := len(u.c)
	s := make([]*num.Interval, n)
	c := make([]*num.Interval, n)
	s[0] = s0.RoundTo(prec)
	c[0] = c0.RoundTo(prec)
	for k := 1; k < n; k++ {
		sAcc := num.NewIntervalFromInt(num.NewInt(0), prec)
		cAcc := num.NewIntervalFromInt(num.NewInt(0), prec)
		for j := 1; j <= k; j++ {
			ju := num.NewIntervalFromInt(num.NewInt(int64(j)), prec).Mul(u.c[j])
			sAcc = sAcc.Add(ju.Mul(c[k-j]))
			cAcc = cAcc.Add(ju.Mul(s[k-j]))
		}
		kIV := num.NewIntervalFromInt(num.NewInt(int64(k)), prec)
		sk, err := sAcc.Div(kIV)
		if err != nil {
			return nil, nil, err
		}
		ck, err := cAcc.Neg().Div(kIV)
		if err != nil {
			return nil, nil, err
		}
		s[k] = sk.RoundTo(prec)
		c[k] = ck.RoundTo(prec)
	}
	return &taylor{c: s}, &taylor{c: c}, nil
}

func taylorAbs(u *taylor, order int, prec uint) (*taylor, error) {
	if u.c[0].Lo.Sign() > 0 {
		return u.prefix(order), nil
	}
	if u.c[0].Hi.Sign() < 0 {
		return taylorNeg(u, prec), nil
	}
	return nil, fmt.Errorf("Taylor abs non-differentiable on interval containing zero: %s", u.c[0])
}
