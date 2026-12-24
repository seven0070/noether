// Package corelang implements Noether-Core (.ncore), Noether's proof-native
// mathematical discovery language and deterministic lossless translator.
//
// Core design:
//   - Replaces raw JSON campaign/evolve configs with readable, first-class
//     mathematical constructs: `discover`, `evolve`, `claim : poly_eq`,
//     `claim : sos`, `refute`, and `lift`.
//   - Translates deterministically between `.ncore`, plain English (speakable
//     via `internal/narrate`), LaTeX, Lean 4 statements, and compiled VADE JSON.
//   - Never touches the frozen TCB (`internal/drat`, `internal/kernel`).
package corelang

import (
	"fmt"

	"noether/internal/vade"
)

// Program is the parsed AST of a `.ncore` source file.
type Program struct {
	Workspace      string               `json:"workspace,omitempty"`
	Backend        string               `json:"backend,omitempty"`
	Portfolio      []string             `json:"portfolio,omitempty"`
	CrossCheck     bool                 `json:"cross_check,omitempty"`
	Discovers      []DiscoverBlock      `json:"discovers,omitempty"`
	Combinatorials []CombinatorialBlock `json:"combinatorials,omitempty"`
	Evolves        []EvolveBlock        `json:"evolves,omitempty"`
	Claims         []ClaimBlock         `json:"claims,omitempty"`
}

// CombinatorialBlock defines a native Graph Ramsey R(r,s) or van der Waerden
// W(k; colors) / W(k_1,...,k_r) threshold discovery block.
type CombinatorialBlock struct {
	Name             string `json:"name"`
	Kind             string `json:"kind"` // "graph_ramsey" | "vdw"
	R                int    `json:"r,omitempty"`
	S                int    `json:"s,omitempty"`
	Colors           int    `json:"colors,omitempty"`
	K                int    `json:"k,omitempty"`
	Ks               []int  `json:"ks,omitempty"`
	MaxN             int    `json:"max_n,omitempty"`
	LiteratureStatus string `json:"literature_status,omitempty"`
}

// DiscoverBlock defines a shifted linear Rado/Schur discovery family.
type DiscoverBlock struct {
	Name              string            `json:"name"`
	A                 int               `json:"a"`
	B                 int               `json:"b"`
	D                 int               `json:"d"`
	ShiftStep         int               `json:"shift_step"`
	Colors            int               `json:"colors"`
	Distinct          bool              `json:"distinct"`
	StartShift        int               `json:"start_shift"`
	EndShift          int               `json:"end_shift"`
	Shifts            []int             `json:"shifts,omitempty"`
	MaxN              int               `json:"max_n,omitempty"`
	RefuteConjectures []vade.Conjecture `json:"refute_conjectures,omitempty"`
	AutoLift          bool              `json:"auto_lift,omitempty"`
	LeanCheck         bool              `json:"lean_check,omitempty"`
	LiteratureStatus  string            `json:"literature_status,omitempty"`
}

// EvolveBlock defines an energy-conserving Proof-Life evolutionary search.
type EvolveBlock struct {
	Name            string            `json:"name"`
	Seed            int64             `json:"seed,omitempty"`
	TotalEnergyMs   int64             `json:"total_energy_ms"`
	InitialEnergyMs int64             `json:"initial_energy_ms"`
	MaxOrganisms    int               `json:"max_organisms,omitempty"`
	MaxShifts       int               `json:"max_shifts,omitempty"`
	MaxN            int               `json:"max_n,omitempty"`
	AutoLift        bool              `json:"auto_lift,omitempty"`
	LeanCheck       bool              `json:"lean_check,omitempty"`
	SkipSpecies     []string          `json:"skip_species,omitempty"`
	Population      []vade.FamilySpec `json:"population,omitempty"`
}

// ClaimBlock defines a direct exact algebra (`poly_eq`), rational SOS (`sos`),
// or autonomous rational SOS synthesis (`sos_synth`) claim.
type ClaimBlock struct {
	Name       string             `json:"name"`
	Kind       string             `json:"kind"` // "poly_eq" | "sos" | "sos_synth"
	LHS        string             `json:"lhs,omitempty"`
	RHS        string             `json:"rhs,omitempty"`
	Poly       string             `json:"poly,omitempty"`
	LowerBound string             `json:"lower_bound,omitempty"`
	Vars       []string           `json:"vars,omitempty"`
	SOSTerms   []vade.SOSTermSpec `json:"sos_terms,omitempty"`
}

// ToCampaignSpec compiles all `discover`, `discover_ramsey`, `discover_vdw`,
// and `claim` blocks into an executable vade.CampaignSpec (zero behavior lost
// compared to hand-written JSON).
func (p *Program) ToCampaignSpec(name string) vade.CampaignSpec {
	if name == "" {
		name = "ncore_campaign"
	}
	backend := p.Backend
	if backend == "" {
		backend = "portfolio"
	}
	adaptive := backend == "adaptive"
	portfolio := p.Portfolio
	if len(portfolio) == 0 && (backend == "portfolio" || adaptive) {
		portfolio = []string{"kissat", "cadical", "builtin"}
	}
	spec := vade.CampaignSpec{
		Name:              name,
		Backend:           backend,
		AdaptiveTier:      adaptive,
		PortfolioBackends: portfolio,
		CrossCheck:        p.CrossCheck,
		TimeoutSec:        30,
		LiftTimeoutSec:    180,
	}
	for _, d := range p.Discovers {
		dd := d.D
		if dd == 0 {
			dd = 1
		}
		step := d.ShiftStep
		if step <= 0 {
			step = 1
		}
		fam := vade.FamilySpec{
			Name:             d.Name,
			Colors:           d.Colors,
			A:                d.A,
			B:                d.B,
			D:                dd,
			ShiftStep:        step,
			Distinct:         d.Distinct,
			Shifts:           append([]int(nil), d.Shifts...),
			StartShift:       d.StartShift,
			EndShift:         d.EndShift,
			MaxN:             d.MaxN,
			LiteratureStatus: d.LiteratureStatus,
		}
		spec.Families = append(spec.Families, fam)
		spec.SeededConjectures = append(spec.SeededConjectures, d.RefuteConjectures...)
		if d.AutoLift {
			spec.AutoLift = true
		}
		if d.LeanCheck {
			spec.LeanCheck = true
		}
	}
	for _, cb := range p.Combinatorials {
		spec.CombinatorialTasks = append(spec.CombinatorialTasks, vade.CombinatorialTask{
			Name:             cb.Name,
			Kind:             cb.Kind,
			R:                cb.R,
			S:                cb.S,
			Colors:           cb.Colors,
			K:                cb.K,
			Ks:               append([]int(nil), cb.Ks...),
			MaxN:             cb.MaxN,
			LiteratureStatus: cb.LiteratureStatus,
		})
	}
	for _, c := range p.Claims {
		task := vade.AlgebraTask{
			Name:       c.Name,
			Kind:       c.Kind,
			LHS:        c.LHS,
			RHS:        c.RHS,
			Poly:       c.Poly,
			LowerBound: c.LowerBound,
			Vars:       append([]string(nil), c.Vars...),
			SOSTerms:   append([]vade.SOSTermSpec(nil), c.SOSTerms...),
		}
		if c.Kind == "poly_eq" {
			task.Goal = fmt.Sprintf("%s == %s", c.LHS, c.RHS)
		} else {
			lb := c.LowerBound
			if lb == "" {
				lb = "0"
			}
			task.Goal = fmt.Sprintf("%s >= %s", c.Poly, lb)
		}
		spec.AlgebraTasks = append(spec.AlgebraTasks, task)
	}
	return spec
}

// ToEvolveSpecs compiles all `evolve` blocks into executable vade.EvolveSpecs.
func (p *Program) ToEvolveSpecs() []vade.EvolveSpec {
	if len(p.Evolves) == 0 {
		return nil
	}
	backend := p.Backend
	if backend == "" {
		backend = "portfolio"
	}
	portfolio := p.Portfolio
	if len(portfolio) == 0 && backend == "portfolio" {
		portfolio = []string{"kissat", "cadical", "builtin"}
	}
	out := make([]vade.EvolveSpec, 0, len(p.Evolves))
	for _, e := range p.Evolves {
		out = append(out, vade.EvolveSpec{
			Name:                 e.Name,
			Seed:                 e.Seed,
			Backend:              backend,
			PortfolioBackends:    portfolio,
			CrossCheck:           p.CrossCheck,
			AutoLift:             e.AutoLift,
			LeanCheck:            e.LeanCheck,
			TotalEnergyMs:        e.TotalEnergyMs,
			InitialEnergyMs:      e.InitialEnergyMs,
			MaxOrganisms:         e.MaxOrganisms,
			MaxShiftsPerOrganism: e.MaxShifts,
			MaxN:                 e.MaxN,
			TimeoutSec:           20,
			LiftTimeoutSec:       120,
			SkipSpecies:          append([]string(nil), e.SkipSpecies...),
			SeedFamilies:         append([]vade.FamilySpec(nil), e.Population...),
		})
	}
	return out
}
