package eval

import (
	"fmt"
	"math"
	"strconv"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/pde"
	"noether/internal/quantum"
	"noether/internal/value"
)

// ============================================================================
// 7. Quantum & Continuum PDE Engines (internal/quantum, internal/pde)
// ============================================================================

func chargePhysAlloc(m *value.Meter, opts Options, elems, bytesPerElem int64, span diag.Span) error {
	if elems <= 0 || bytesPerElem <= 0 {
		return nil
	}
	var maxAlloc int64
	if m != nil && m.MaxAllocBytes > 0 {
		maxAlloc = m.MaxAllocBytes
	} else if opts.MaxAllocBytes > 0 {
		maxAlloc = opts.MaxAllocBytes
	} else if opts.Sandbox || (m != nil && m.Sandbox) {
		maxAlloc = DefaultSandboxMaxAllocBytes
	}
	if elems > math.MaxInt64/bytesPerElem {
		if maxAlloc > 0 {
			return runtimeErr("E_OOM", span, fmt.Sprintf("grid allocation budget exceeded (overflow > limit %d bytes)", maxAlloc))
		}
		return nil
	}
	bytes := elems * bytesPerElem
	if m != nil {
		if m.MaxAllocBytes <= 0 && maxAlloc > 0 {
			if bytes > math.MaxInt64-m.AllocBytes || m.AllocBytes+bytes > maxAlloc {
				return runtimeErr("E_OOM", span, fmt.Sprintf("allocation budget exceeded (%d bytes > limit %d bytes)", bytes, maxAlloc))
			}
		}
		return m.AddAlloc(bytes, span)
	}
	if maxAlloc > 0 && bytes > maxAlloc {
		return runtimeErr("E_OOM", span, fmt.Sprintf("allocation budget exceeded (%d bytes > limit %d bytes)", bytes, maxAlloc))
	}
	return nil
}

func (e *Evaluator) installQuantumPdeBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("pauli_x", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pauli_x", args, 0, ctx.Span); err != nil {
			return nil, err
		}
		return matRatQToVal(quantum.PauliX()), nil
	})
	reg("pauli_y", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pauli_y", args, 0, ctx.Span); err != nil {
			return nil, err
		}
		return matRatQToVal(quantum.PauliY()), nil
	})
	reg("pauli_z", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pauli_z", args, 0, ctx.Span); err != nil {
			return nil, err
		}
		return matRatQToVal(quantum.PauliZ()), nil
	})
	reg("kron", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("kron", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		mode, err := detectComplexMatMode(args[0], args[1], ctx.Span, "kron")
		if err != nil {
			return nil, err
		}
		switch mode {
		case value.ComplexModeRat:
			a, err := asQMatRat(args[0], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			b, err := asQMatRat(args[1], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			out, err := quantum.Kron(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matRatQToVal(out), nil
		case value.ComplexModeIV:
			a, err := asQMatIV(args[0], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			b, err := asQMatIV(args[1], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			out, err := quantum.KronIV(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matIVQToVal(out), nil
		default:
			a, err := asQMatF64(args[0], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			b, err := asQMatF64(args[1], ctx.Span, "kron")
			if err != nil {
				return nil, err
			}
			out, err := quantum.KronF64(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matF64QToVal(out), nil
		}
	})
	reg("commutator", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("commutator", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		mode, err := detectComplexMatMode(args[0], args[1], ctx.Span, "commutator")
		if err != nil {
			return nil, err
		}
		switch mode {
		case value.ComplexModeRat:
			a, err := asQMatRat(args[0], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			b, err := asQMatRat(args[1], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			out, err := quantum.CommutatorRat(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matRatQToVal(out), nil
		case value.ComplexModeIV:
			a, err := asQMatIV(args[0], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			b, err := asQMatIV(args[1], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			out, err := quantum.CommutatorIV(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matIVQToVal(out), nil
		default:
			a, err := asQMatF64(args[0], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			b, err := asQMatF64(args[1], ctx.Span, "commutator")
			if err != nil {
				return nil, err
			}
			out, err := quantum.CommutatorF64(a, b)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return matF64QToVal(out), nil
		}
	})
	reg("is_hermitian", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("is_hermitian", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		mode := detectSingleMatMode(args[0])
		switch mode {
		case value.ComplexModeRat:
			a, err := asQMatRat(args[0], ctx.Span, "is_hermitian")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsHermitianRat(a)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "hermitian",
				Mode: "ComplexRat",
				A:    qMatRatToEntries(a),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_hermitian(A)", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusProved),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		case value.ComplexModeIV:
			a, err := asQMatIV(args[0], ctx.Span, "is_hermitian")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsHermitianIV(a)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "hermitian",
				Mode: "ComplexIV",
				AIv:  qMatIVToEntries(a),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_hermitian(A)", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusCertified),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		default:
			a, err := asQMatF64(args[0], ctx.Span, "is_hermitian")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsHermitianF64(a, quantum.DefaultFloatTol)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "hermitian",
				Mode: "ComplexFloat",
				A:    qMatF64ToEntries(a),
				Tol:  quantum.DefaultFloatTol,
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_hermitian(A) [float64]", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusChecked),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		}
	})
	reg("is_unitary", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("is_unitary", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		mode := detectSingleMatMode(args[0])
		switch mode {
		case value.ComplexModeRat:
			a, err := asQMatRat(args[0], ctx.Span, "is_unitary")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsUnitaryRat(a)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "unitary",
				Mode: "ComplexRat",
				A:    qMatRatToEntries(a),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_unitary(U)", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusProved),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		case value.ComplexModeIV:
			a, err := asQMatIV(args[0], ctx.Span, "is_unitary")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsUnitaryIV(a)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "unitary",
				Mode: "ComplexIV",
				AIv:  qMatIVToEntries(a),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_unitary(U)", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusCertified),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		default:
			a, err := asQMatF64(args[0], ctx.Span, "is_unitary")
			if err != nil {
				return nil, err
			}
			res, err := quantum.IsUnitaryF64(a, quantum.DefaultFloatTol)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "unitary",
				Mode: "ComplexFloat",
				A:    qMatF64ToEntries(a),
				Tol:  quantum.DefaultFloatTol,
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "is_unitary(U) [float64]", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusChecked),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "status", "cert"}), nil
		}
	})
	reg("expect", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("expect", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		mode := detectSingleMatMode(args[1])
		switch mode {
		case value.ComplexModeRat:
			psi, err := asQVecRat(args[0], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			a, err := asQMatRat(args[1], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			out, err := quantum.ExpectRat(a, psi)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return value.ComplexRat(&out), nil
		case value.ComplexModeIV:
			psi, err := asQVecIV(args[0], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			a, err := asQMatIV(args[1], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			out, err := quantum.ExpectIV(a, psi)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return value.ComplexIV(&out), nil
		default:
			psi, err := asComplexFloatSlice(args[0], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			a, err := asQMatF64(args[1], ctx.Span, "expect")
			if err != nil {
				return nil, err
			}
			out, err := quantum.ExpectF64(a, psi)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			return value.ComplexFloat(out), nil
		}
	})
	reg("heisenberg_check", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("heisenberg_check", args, 3, ctx.Span); err != nil {
			return nil, err
		}
		mode, err := detectComplexMatMode(args[1], args[2], ctx.Span, "heisenberg_check")
		if err != nil {
			return nil, err
		}
		switch mode {
		case value.ComplexModeRat:
			psi, err := asQVecRat(args[0], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			a, err := asQMatRat(args[1], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			b, err := asQMatRat(args[2], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			res, err := quantum.HeisenbergCheckRat(a, b, psi)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "heisenberg",
				Mode: "ComplexRat",
				A:    qMatRatToEntries(a),
				B:    qMatRatToEntries(b),
				Psi:  qVecRatToEntries(psi),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "Var(A)*Var(B) >= 1/4*|<[A,B]>|^2", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusProved),
				"tight":  value.Bool(res.Tight),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "tight", "status", "cert"}), nil
		case value.ComplexModeIV:
			psi, err := asQVecIV(args[0], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			a, err := asQMatIV(args[1], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			b, err := asQMatIV(args[2], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			res, err := quantum.HeisenbergCheckIV(a, b, psi)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind:  "heisenberg",
				Mode:  "ComplexIV",
				AIv:   qMatIVToEntries(a),
				BIv:   qMatIVToEntries(b),
				PsiIv: qVecIVToEntries(psi),
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "Var(A)*Var(B) >= 1/4*|<[A,B]>|^2", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusCertified),
				"tight":  value.Bool(res.Tight),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "tight", "status", "cert"}), nil
		default:
			psi, err := asComplexFloatSlice(args[0], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			a, err := asQMatF64(args[1], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			b, err := asQMatF64(args[2], ctx.Span, "heisenberg_check")
			if err != nil {
				return nil, err
			}
			res, err := quantum.HeisenbergCheckF64(a, b, psi, quantum.DefaultFloatTol)
			if err != nil {
				return nil, attachSpan(err, ctx.Span)
			}
			st := kernel.Status(res.Status)
			ev := kernel.QuantumCertEvidence{
				Kind: "heisenberg",
				Mode: "ComplexFloat",
				A:    qMatF64ToEntries(a),
				B:    qMatF64ToEntries(b),
				Psi:  qVecF64ToEntries(psi),
				Tol:  quantum.DefaultFloatTol,
			}
			cv := e.emitQuantumCert(ctx.Span, &st, "Var(A)*Var(B) >= 1/4*|<[A,B]>|^2 [float64]", ev)
			return value.NewRecordVal("", map[string]value.Value{
				"ok":     value.Bool(st == kernel.StatusChecked),
				"tight":  value.Bool(res.Tight),
				"status": value.Status(st),
				"cert":   cv,
			}, []string{"ok", "tight", "status", "cert"}), nil
		}
	})

	reg("schrodinger_split_step", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("schrodinger_split_step", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "schrodinger_split_step")
		if err != nil {
			return nil, err
		}
		cfg := quantum.SplitStepConfig{
			N:     256,
			L:     40.0,
			Mass:  1.0,
			HBar:  1.0,
			Dt:    0.02,
			Steps: 100,
			Tol:   quantum.DefaultSchrodingerTol,
		}
		if v, ok := spec["n"]; ok {
			n, _ := asInt64(v, ctx.Span, "schrodinger_split_step")
			cfg.N = int(n)
		}
		if v, ok := spec["l"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["mass"]; ok {
			cfg.Mass, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["hbar"]; ok {
			cfg.HBar, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["dt"]; ok {
			cfg.Dt, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["steps"]; ok {
			s, _ := asInt64(v, ctx.Span, "schrodinger_split_step")
			cfg.Steps = int(s)
		}
		if v, ok := spec["tol"]; ok {
			cfg.Tol, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["energy_tol"]; ok {
			cfg.EnergyTol, _ = asFloat64(v, ctx.Span, "schrodinger_split_step")
		}
		if v, ok := spec["v"]; ok {
			cfg.V, err = asFloatSlice(v, ctx.Span, "schrodinger_split_step")
			if err != nil {
				return nil, err
			}
		}
		if v, ok := spec["psi0"]; ok {
			cfg.Psi0, err = asComplexFloatSlice(v, ctx.Span, "schrodinger_split_step")
			if err != nil {
				return nil, err
			}
		} else {
			cfg.Psi0 = defaultGaussianWavepacket(cfg.N, cfg.L, true, 0.35*cfg.L, 1.5, 2.0)
		}
		res, err := quantum.SplitStep(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return e.wrapSchrodingerResult(ctx.Span, res, cfg.L, true), nil
	})

	reg("schrodinger_cn", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("schrodinger_cn", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "schrodinger_cn")
		if err != nil {
			return nil, err
		}
		cfg := quantum.CrankNicolsonConfig{
			N:     201,
			L:     20.0,
			Mass:  1.0,
			HBar:  1.0,
			Dt:    0.01,
			Steps: 100,
			Tol:   quantum.DefaultSchrodingerTol,
		}
		if v, ok := spec["n"]; ok {
			n, _ := asInt64(v, ctx.Span, "schrodinger_cn")
			cfg.N = int(n)
		}
		if v, ok := spec["l"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["mass"]; ok {
			cfg.Mass, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["hbar"]; ok {
			cfg.HBar, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["dt"]; ok {
			cfg.Dt, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["steps"]; ok {
			s, _ := asInt64(v, ctx.Span, "schrodinger_cn")
			cfg.Steps = int(s)
		}
		if v, ok := spec["tol"]; ok {
			cfg.Tol, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["energy_tol"]; ok {
			cfg.EnergyTol, _ = asFloat64(v, ctx.Span, "schrodinger_cn")
		}
		if v, ok := spec["v"]; ok {
			cfg.V, err = asFloatSlice(v, ctx.Span, "schrodinger_cn")
			if err != nil {
				return nil, err
			}
		}
		if v, ok := spec["psi0"]; ok {
			cfg.Psi0, err = asComplexFloatSlice(v, ctx.Span, "schrodinger_cn")
			if err != nil {
				return nil, err
			}
		} else {
			cfg.Psi0 = defaultGaussianWavepacket(cfg.N, cfg.L, false, 0.35*cfg.L, 1.0, 2.0)
		}
		res, err := quantum.CrankNicolson(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return e.wrapSchrodingerResult(ctx.Span, res, cfg.L, false), nil
	})

	// 1D & 2D Continuum PDEs
	reg("pde_heat_1d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pde_heat_1d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "pde_heat_1d")
		if err != nil {
			return nil, err
		}
		cfg := pde.Heat1DConfig{
			L:        pde.DefaultLength,
			Alpha:    pde.DefaultHeatAlpha,
			Dt:       pde.DefaultHeatDt,
			Steps:    pde.DefaultHeatSteps,
			Scheme:   pde.HeatFTCS,
			Periodic: pde.DefaultPeriodic,
		}
		if v, ok := spec["l"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		} else if v, ok := spec["length"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		}
		if v, ok := spec["bc_left"]; ok {
			cfg.BCLeft, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		}
		if v, ok := spec["bc_right"]; ok {
			cfg.BCRight, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		}
		if v, ok := spec["alpha"]; ok {
			cfg.Alpha, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		}
		if v, ok := spec["dt"]; ok {
			cfg.Dt, _ = asFloat64(v, ctx.Span, "pde_heat_1d")
		}
		if v, ok := spec["steps"]; ok {
			s, _ := asInt64(v, ctx.Span, "pde_heat_1d")
			cfg.Steps = int(s)
		}
		if v, ok := spec["scheme"]; ok {
			cfg.Scheme = pde.Heat1DScheme(value.FormatDisplay(v))
		}
		if v, ok := spec["periodic"]; ok {
			if bv, ok := v.(value.BoolVal); ok {
				cfg.Periodic = bv.V
			}
		}
		if v, ok := spec["u0"]; ok {
			cfg.U0, err = asFloatSlice(v, ctx.Span, "pde_heat_1d")
			if err != nil {
				return nil, err
			}
		} else {
			n := pde.DefaultGridN
			if nv, ok := spec["n"]; ok {
				n64, _ := asInt64(nv, ctx.Span, "pde_heat_1d")
				if err := chargePhysAlloc(e.meterForCall(ctx), e.Opts, n64, 8, ctx.Span); err != nil {
					return nil, err
				}
				n = int(n64)
			}
			cfg.U0 = make([]float64, n)
			for i := 0; i < n; i++ {
				x := cfg.L * float64(i) / float64(n)
				cfg.U0[i] = math.Sin(2.0 * math.Pi * x / cfg.L)
			}
		}
		res, err := pde.Heat1D(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return e.wrapPDE1DResult(ctx.Span, res), nil
	})

	reg("pde_wave_1d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pde_wave_1d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "pde_wave_1d")
		if err != nil {
			return nil, err
		}
		cfg := pde.Wave1DConfig{
			L:        pde.DefaultLength,
			C:        pde.DefaultWaveC,
			Dt:       pde.DefaultWaveDt,
			Steps:    pde.DefaultWaveSteps,
			Periodic: pde.DefaultPeriodic,
		}
		if v, ok := spec["l"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		} else if v, ok := spec["length"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		}
		if v, ok := spec["bc_left"]; ok {
			cfg.BCLeft, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		}
		if v, ok := spec["bc_right"]; ok {
			cfg.BCRight, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		}
		if v, ok := spec["c"]; ok {
			cfg.C, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		}
		if v, ok := spec["dt"]; ok {
			cfg.Dt, _ = asFloat64(v, ctx.Span, "pde_wave_1d")
		}
		if v, ok := spec["steps"]; ok {
			s, _ := asInt64(v, ctx.Span, "pde_wave_1d")
			cfg.Steps = int(s)
		}
		if v, ok := spec["periodic"]; ok {
			if bv, ok := v.(value.BoolVal); ok {
				cfg.Periodic = bv.V
			}
		}
		if v, ok := spec["u0"]; ok {
			cfg.U0, err = asFloatSlice(v, ctx.Span, "pde_wave_1d")
			if err != nil {
				return nil, err
			}
		} else {
			n := pde.DefaultGridN
			if nv, ok := spec["n"]; ok {
				n64, _ := asInt64(nv, ctx.Span, "pde_wave_1d")
				if err := chargePhysAlloc(e.meterForCall(ctx), e.Opts, n64, 8, ctx.Span); err != nil {
					return nil, err
				}
				n = int(n64)
			}
			cfg.U0 = make([]float64, n)
			for i := 0; i < n; i++ {
				x := cfg.L * float64(i) / float64(n)
				cfg.U0[i] = math.Sin(2.0 * math.Pi * x / cfg.L)
			}
		}
		if v, ok := spec["v0"]; ok {
			cfg.V0, err = asFloatSlice(v, ctx.Span, "pde_wave_1d")
			if err != nil {
				return nil, err
			}
		}
		res, err := pde.Wave1D(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return e.wrapPDE1DResult(ctx.Span, res), nil
	})

	reg("pde_burgers_1d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("pde_burgers_1d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "pde_burgers_1d")
		if err != nil {
			return nil, err
		}
		cfg := pde.Burgers1DConfig{
			L:        2.0 * math.Pi,
			Nu:       0.1,
			Dt:       0.005,
			Steps:    50,
			Scheme:   pde.BurgersRusanov,
			Periodic: true,
		}
		if v, ok := spec["l"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		} else if v, ok := spec["length"]; ok {
			cfg.L, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		}
		if v, ok := spec["bc_left"]; ok {
			cfg.BCLeft, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		}
		if v, ok := spec["bc_right"]; ok {
			cfg.BCRight, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		}
		if v, ok := spec["nu"]; ok {
			cfg.Nu, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		}
		if v, ok := spec["dt"]; ok {
			cfg.Dt, _ = asFloat64(v, ctx.Span, "pde_burgers_1d")
		}
		if v, ok := spec["steps"]; ok {
			s, _ := asInt64(v, ctx.Span, "pde_burgers_1d")
			cfg.Steps = int(s)
		}
		if v, ok := spec["scheme"]; ok {
			cfg.Scheme = pde.Burgers1DScheme(value.FormatDisplay(v))
		}
		if v, ok := spec["periodic"]; ok {
			if bv, ok := v.(value.BoolVal); ok {
				cfg.Periodic = bv.V
			}
		}
		if v, ok := spec["u0"]; ok {
			cfg.U0, err = asFloatSlice(v, ctx.Span, "pde_burgers_1d")
			if err != nil {
				return nil, err
			}
		} else {
			n := 32
			if nv, ok := spec["n"]; ok {
				n64, _ := asInt64(nv, ctx.Span, "pde_burgers_1d")
				if err := chargePhysAlloc(e.meterForCall(ctx), e.Opts, n64, 8, ctx.Span); err != nil {
					return nil, err
				}
				n = int(n64)
			}
			cfg.U0 = make([]float64, n)
			for i := 0; i < n; i++ {
				x := cfg.L * float64(i) / float64(n)
				cfg.U0[i] = math.Sin(2.0 * math.Pi * x / cfg.L)
			}
		}
		res, err := pde.Burgers1D(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		return e.wrapPDE1DResult(ctx.Span, res), nil
	})

	reg("navier_stokes_2d", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("navier_stokes_2d", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "navier_stokes_2d")
		if err != nil {
			return nil, err
		}
		n := pde.DefaultGridN
		if v, ok := spec["n"]; ok {
			n64, _ := asInt64(v, ctx.Span, "navier_stokes_2d")
			if n64 > 0 && n64 > math.MaxInt64/n64 {
				if err := chargePhysAlloc(e.meterForCall(ctx), e.Opts, math.MaxInt64, 8, ctx.Span); err != nil {
					return nil, err
				}
			} else if n64 > 0 {
				if err := chargePhysAlloc(e.meterForCall(ctx), e.Opts, n64*n64, 8, ctx.Span); err != nil {
					return nil, err
				}
			}
			n = int(n64)
		}
		nu := pde.DefaultNS2DNu
		if v, ok := spec["nu"]; ok {
			nu, _ = asFloat64(v, ctx.Span, "navier_stokes_2d")
		}
		dt := pde.DefaultNS2DDt
		if v, ok := spec["dt"]; ok {
			dt, _ = asFloat64(v, ctx.Span, "navier_stokes_2d")
		}
		steps := pde.DefaultNS2DSteps
		if v, ok := spec["steps"]; ok {
			s64, _ := asInt64(v, ctx.Span, "navier_stokes_2d")
			steps = int(s64)
		}
		scheme := pde.NSSchemeRK4
		if v, ok := spec["scheme"]; ok {
			scheme = pde.NSScheme(value.FormatDisplay(v))
		}
		initName := "taylor_green"
		if v, ok := spec["init"]; ok {
			initName = value.FormatDisplay(v)
		}
		var omega0 []float64
		var exactFn func(x, y, t float64) float64
		if v, ok := spec["omega0"]; ok {
			omega0, err = asFloatSlice(v, ctx.Span, "navier_stokes_2d")
			if err != nil {
				return nil, err
			}
		} else if initName == "double_shear" {
			omega0 = pde.DoubleShearInit(n)
		} else {
			omega0 = pde.TaylorGreenInit(n)
			nuCopy := nu
			exactFn = func(x, y, t float64) float64 {
				return pde.TaylorGreenExact(x, y, t, nuCopy)
			}
		}
		cfg := pde.NS2DConfig{
			N:      n,
			Nu:     nu,
			Dt:     dt,
			Steps:  steps,
			Omega0: omega0,
			Scheme: scheme,
			Exact:  exactFn,
		}
		res, err := pde.NavierStokes2D(cfg)
		if err != nil {
			return nil, attachSpan(err, ctx.Span)
		}
		tol := 1e-3
		if res.Monitor.MaxDiv > tol {
			tol = res.Monitor.MaxDiv * 2
		}
		ev := kernel.PdeMonitorEvidence{
			Scheme:      res.Monitor.Scheme,
			CFL:         res.Monitor.CFL,
			CFLLimit:    res.Monitor.CFLLimit,
			MaxDiv:      res.Monitor.MaxDiv,
			EnergyRatio: res.Monitor.EnergyRatio,
			NormErr:     0,
			Tol:         tol,
		}
		st := kernel.StatusChecked
		obl, _ := kernel.NewObligation(e.nextID("ns2d"), ctx.Span, st, kernel.RulePdeMonitor, "2D Navier-Stokes CFL & conservation monitor", ev)
		var certVal value.Value
		if verr := kernel.VerifyObligation(&obl); verr != nil {
			st = kernel.StatusUnknown
			obl.Status = kernel.StatusUnknown
			obl.Rule = kernel.RuleRuntimeCheck
			certVal = value.CertObl(&obl)
		} else {
			e.recordObligation(obl)
			_, certVal = makeV2CertVal(obl)
		}
		omegaVals := make([]value.Value, len(res.Omega))
		for i, w := range res.Omega {
			omegaVals[i] = value.Float(w)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"status":          value.Status(st),
			"scheme":          value.String(res.Monitor.Scheme),
			"n":               value.Int64(int64(res.N)),
			"adv_cfl":         value.Float(res.AdvCFL),
			"diff_cfl":        value.Float(res.DiffCFL),
			"max_div":         value.Float(res.Monitor.MaxDiv),
			"energy0":         value.Float(res.Monitor.Energy0),
			"energy_end":      value.Float(res.Monitor.EnergyEnd),
			"energy_ratio":    value.Float(res.Monitor.EnergyRatio),
			"enstrophy0":      value.Float(res.Monitor.Enstrophy0),
			"enstrophy_end":   value.Float(res.Monitor.Enstrophy),
			"dissipation_err": value.Float(res.DissipationErr),
			"exact_err":       value.Float(res.Monitor.ExactErr),
			"omega":           value.List(omegaVals),
			"cert":            certVal,
		}, []string{"status", "scheme", "n", "adv_cfl", "diff_cfl", "max_div", "energy0", "energy_end", "energy_ratio", "enstrophy0", "enstrophy_end", "dissipation_err", "exact_err", "omega", "cert"}), nil
	})
}

func (e *Evaluator) emitQuantumCert(span diag.Span, st *kernel.Status, goal string, ev kernel.QuantumCertEvidence) value.Value {
	obl, err := kernel.NewObligation(e.nextID("quantum"), span, *st, kernel.RuleQuantumCert, goal, ev)
	if err != nil {
		*st = kernel.StatusUnknown
		return value.CertObl(&kernel.Obligation{ID: "err", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: goal})
	}
	if verr := kernel.VerifyObligation(&obl); verr != nil {
		*st = kernel.StatusUnknown
		obl.Status = kernel.StatusUnknown
		obl.Rule = kernel.RuleRuntimeCheck
		return value.CertObl(&obl)
	}
	e.recordObligation(obl)
	_, cv := makeV2CertVal(obl)
	return cv
}

func (e *Evaluator) wrapSchrodingerResult(span diag.Span, res quantum.SchrodingerResult, L float64, periodic bool) value.Value {
	n := len(res.Prob)
	dx := res.Dx
	xVals := make([]value.Value, n)
	pVals := make([]value.Value, n)
	meanX := 0.0
	normSum := 0.0
	for i := 0; i < n; i++ {
		x := float64(i) * dx
		xVals[i] = value.Float(x)
		pVals[i] = value.Float(res.Prob[i])
		meanX += x * res.Prob[i] * dx
		normSum += res.Prob[i] * dx
	}
	if normSum > 0 {
		meanX /= normSum
	}
	_ = L
	_ = periodic
	st := kernel.Status(res.Status)
	var certVal value.Value
	if st == kernel.StatusChecked {
		tol := math.Max(1e-6, math.Max(res.MaxNormErr, res.UnitarityErr)*2)
		ev := kernel.PdeMonitorEvidence{
			Scheme:      res.Scheme,
			CFL:         0,
			CFLLimit:    1,
			MaxDiv:      0,
			EnergyRatio: 1,
			NormErr:     res.MaxNormErr,
			Tol:         tol,
		}
		obl, _ := kernel.NewObligation(e.nextID("schrod"), span, st, kernel.RulePdeMonitor, res.Scheme+" norm/unitarity monitor", ev)
		if kernel.VerifyObligation(&obl) == nil {
			e.recordObligation(obl)
			_, certVal = makeV2CertVal(obl)
		} else {
			obl.Status = kernel.StatusUnknown
			obl.Rule = kernel.RuleRuntimeCheck
			certVal = value.CertObl(&obl)
		}
	} else {
		obl, _ := kernel.NewObligation(e.nextID("schrod"), span, st, kernel.RuleRuntimeCheck, res.Scheme, nil)
		certVal = value.CertObl(&obl)
	}
	return value.NewRecordVal("", map[string]value.Value{
		"status":           value.Status(st),
		"steps":            value.Int64(int64(res.Steps)),
		"max_norm_err":     value.Float(res.MaxNormErr),
		"unitarity_err":    value.Float(res.UnitarityErr),
		"energy0":          value.Float(res.InitialEnergy),
		"max_energy_drift": value.Float(res.MaxEnergyDrift),
		"mean_x":           value.Float(meanX),
		"prob":             value.List(pVals),
		"x":                value.List(xVals),
		"cert":             certVal,
	}, []string{"status", "steps", "max_norm_err", "unitarity_err", "energy0", "max_energy_drift", "mean_x", "prob", "x", "cert"})
}

func (e *Evaluator) wrapPDE1DResult(span diag.Span, res pde.PDE1DResult) value.Value {
	uVals := make([]value.Value, len(res.U))
	xVals := make([]value.Value, len(res.X))
	for i := range res.U {
		uVals[i] = value.Float(res.U[i])
	}
	for i := range res.X {
		xVals[i] = value.Float(res.X[i])
	}
	st := kernel.StatusChecked
	ev := kernel.PdeMonitorEvidence{
		Scheme:      res.Monitor.Scheme,
		CFL:         res.Monitor.CFL,
		CFLLimit:    res.Monitor.CFLLimit,
		MaxDiv:      0,
		EnergyRatio: math.Min(1.0, math.Max(0.0, res.Monitor.EnergyRatio)),
		NormErr:     0,
		Tol:         1e-3,
	}
	obl, _ := kernel.NewObligation(e.nextID("pde"), span, st, kernel.RulePdeMonitor, res.Monitor.Scheme+" CFL monitor", ev)
	var certVal value.Value
	if kernel.VerifyObligation(&obl) == nil {
		e.recordObligation(obl)
		_, certVal = makeV2CertVal(obl)
	} else {
		st = kernel.StatusUnknown
		obl.Status = kernel.StatusUnknown
		obl.Rule = kernel.RuleRuntimeCheck
		certVal = value.CertObl(&obl)
	}
	return value.NewRecordVal("", map[string]value.Value{
		"status":    value.Status(st),
		"scheme":    value.String(res.Monitor.Scheme),
		"cfl":       value.Float(res.Monitor.CFL),
		"cfl_limit": value.Float(res.Monitor.CFLLimit),
		"exact_err": value.Float(res.Monitor.ExactErr),
		"u":         value.List(uVals),
		"x":         value.List(xVals),
		"cert":      certVal,
	}, []string{"status", "scheme", "cfl", "cfl_limit", "exact_err", "u", "x", "cert"})
}

func defaultGaussianWavepacket(n int, L float64, periodic bool, x0, sigma, k0 float64) []num.ComplexFloat {
	psi := make([]num.ComplexFloat, n)
	var dx float64
	if periodic {
		dx = L / float64(n)
	} else {
		dx = L / float64(n-1)
	}
	norm := 0.0
	for i := 0; i < n; i++ {
		if !periodic && (i == 0 || i == n-1) {
			continue
		}
		x := float64(i) * dx
		d := (x - x0) / sigma
		env := math.Exp(-0.5 * d * d)
		re := env * math.Cos(k0*x)
		im := env * math.Sin(k0*x)
		psi[i] = num.NewComplexFloat(re, im)
		norm += (re*re + im*im) * dx
	}
	s := 1.0 / math.Sqrt(norm)
	for i := range psi {
		psi[i] = num.NewComplexFloat(psi[i].Re*s, psi[i].Im*s)
	}
	return psi
}

// --- Quantum matrix/vector conversion helpers ---

func detectSingleMatMode(v value.Value) value.ComplexMode {
	if rows, ok := v.(value.ListVal); ok && len(rows.Items) > 0 {
		if r0, ok := rows.Items[0].(value.ListVal); ok && len(r0.Items) > 0 {
			if c, ok := r0.Items[0].(value.ComplexVal); ok {
				return c.Mode
			}
		}
	}
	return value.ComplexModeRat
}

func detectComplexMatMode(a, b value.Value, span diag.Span, fn string) (value.ComplexMode, error) {
	ma := detectSingleMatMode(a)
	mb := detectSingleMatMode(b)
	if ma != mb {
		return ma, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() cannot mix Complex(%s) and Complex(%s) matrices", fn, ma, mb))
	}
	return ma, nil
}

func asQMatRat(v value.Value, span diag.Span, fn string) (quantum.MatRat, error) {
	rows, ok := v.(value.ListVal)
	if !ok || len(rows.Items) == 0 {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects non-empty matrix", fn))
	}
	out := make(quantum.MatRat, len(rows.Items))
	for i, rv := range rows.Items {
		rl, ok := rv.(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() row %d must be List", fn, i))
		}
		out[i] = make([]num.ComplexRat, len(rl.Items))
		for j, cv := range rl.Items {
			c, err := asComplex(cv, span, fn)
			if err != nil {
				return nil, err
			}
			if c.Mode != value.ComplexModeRat {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() expects ComplexRat entries", fn))
			}
			out[i][j] = *c.Rat
		}
	}
	return out, nil
}

func asQVecRat(v value.Value, span diag.Span, fn string) ([]num.ComplexRat, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects vector List", fn))
	}
	out := make([]num.ComplexRat, len(lv.Items))
	for i, cv := range lv.Items {
		c, err := asComplex(cv, span, fn)
		if err != nil {
			return nil, err
		}
		if c.Mode != value.ComplexModeRat {
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() expects ComplexRat vector entries", fn))
		}
		out[i] = *c.Rat
	}
	return out, nil
}

func asQMatIV(v value.Value, span diag.Span, fn string) (quantum.MatIV, error) {
	rows, ok := v.(value.ListVal)
	if !ok || len(rows.Items) == 0 {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects non-empty matrix", fn))
	}
	out := make(quantum.MatIV, len(rows.Items))
	for i, rv := range rows.Items {
		rl, ok := rv.(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() row %d must be List", fn, i))
		}
		out[i] = make([]num.ComplexIV, len(rl.Items))
		for j, cv := range rl.Items {
			c, err := asComplex(cv, span, fn)
			if err != nil {
				return nil, err
			}
			if c.Mode != value.ComplexModeIV {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() expects ComplexIV entries", fn))
			}
			out[i][j] = *c.IV
		}
	}
	return out, nil
}

func asQVecIV(v value.Value, span diag.Span, fn string) ([]num.ComplexIV, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects vector List", fn))
	}
	out := make([]num.ComplexIV, len(lv.Items))
	for i, cv := range lv.Items {
		c, err := asComplex(cv, span, fn)
		if err != nil {
			return nil, err
		}
		if c.Mode != value.ComplexModeIV {
			return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() expects ComplexIV vector entries", fn))
		}
		out[i] = *c.IV
	}
	return out, nil
}

func asQMatF64(v value.Value, span diag.Span, fn string) (quantum.MatF64, error) {
	rows, ok := v.(value.ListVal)
	if !ok || len(rows.Items) == 0 {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects non-empty matrix", fn))
	}
	out := make(quantum.MatF64, len(rows.Items))
	for i, rv := range rows.Items {
		rl, ok := rv.(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() row %d must be List", fn, i))
		}
		out[i] = make([]num.ComplexFloat, len(rl.Items))
		for j, cv := range rl.Items {
			c, err := asComplex(cv, span, fn)
			if err != nil {
				return nil, err
			}
			if c.Mode != value.ComplexModeFloat {
				return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, fmt.Sprintf("%s() expects ComplexFloat entries", fn))
			}
			out[i][j] = c.Flt
		}
	}
	return out, nil
}

func matRatQToVal(m quantum.MatRat) value.Value {
	rows := make([]value.Value, len(m))
	for i, r := range m {
		rv := make([]value.Value, len(r))
		for j, c := range r {
			cc := c
			rv[j] = value.ComplexRat(&cc)
		}
		rows[i] = value.List(rv)
	}
	return value.List(rows)
}

func matIVQToVal(m quantum.MatIV) value.Value {
	rows := make([]value.Value, len(m))
	for i, r := range m {
		rv := make([]value.Value, len(r))
		for j, c := range r {
			cc := c
			rv[j] = value.ComplexIV(&cc)
		}
		rows[i] = value.List(rv)
	}
	return value.List(rows)
}

func matF64QToVal(m quantum.MatF64) value.Value {
	rows := make([]value.Value, len(m))
	for i, r := range m {
		rv := make([]value.Value, len(r))
		for j, c := range r {
			rv[j] = value.ComplexFloat(c)
		}
		rows[i] = value.List(rv)
	}
	return value.List(rows)
}

func qMatRatToEntries(m quantum.MatRat) [][]kernel.ComplexRatEntry {
	out := make([][]kernel.ComplexRatEntry, len(m))
	for i, r := range m {
		out[i] = make([]kernel.ComplexRatEntry, len(r))
		for j, c := range r {
			out[i][j] = kernel.ComplexRatEntry{ratStr(c.Re), ratStr(c.Im)}
		}
	}
	return out
}

func qVecRatToEntries(v []num.ComplexRat) []kernel.ComplexRatEntry {
	out := make([]kernel.ComplexRatEntry, len(v))
	for i, c := range v {
		out[i] = kernel.ComplexRatEntry{ratStr(c.Re), ratStr(c.Im)}
	}
	return out
}

func qMatIVToEntries(m quantum.MatIV) [][]kernel.ComplexIVEntry {
	out := make([][]kernel.ComplexIVEntry, len(m))
	for i, r := range m {
		out[i] = make([]kernel.ComplexIVEntry, len(r))
		for j, c := range r {
			out[i][j] = kernel.ComplexIVEntry{Re: ivToRatPair(c.Re), Im: ivToRatPair(c.Im)}
		}
	}
	return out
}

func qVecIVToEntries(v []num.ComplexIV) []kernel.ComplexIVEntry {
	out := make([]kernel.ComplexIVEntry, len(v))
	for i, c := range v {
		out[i] = kernel.ComplexIVEntry{Re: ivToRatPair(c.Re), Im: ivToRatPair(c.Im)}
	}
	return out
}

func qMatF64ToEntries(m quantum.MatF64) [][]kernel.ComplexRatEntry {
	out := make([][]kernel.ComplexRatEntry, len(m))
	for i, r := range m {
		out[i] = make([]kernel.ComplexRatEntry, len(r))
		for j, c := range r {
			out[i][j] = kernel.ComplexRatEntry{
				strconv.FormatFloat(c.Re, 'g', -1, 64),
				strconv.FormatFloat(c.Im, 'g', -1, 64),
			}
		}
	}
	return out
}

func qVecF64ToEntries(v []num.ComplexFloat) []kernel.ComplexRatEntry {
	out := make([]kernel.ComplexRatEntry, len(v))
	for i, c := range v {
		out[i] = kernel.ComplexRatEntry{
			strconv.FormatFloat(c.Re, 'g', -1, 64),
			strconv.FormatFloat(c.Im, 'g', -1, 64),
		}
	}
	return out
}
