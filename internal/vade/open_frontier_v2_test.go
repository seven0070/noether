package vade

import (
	"testing"
)

func TestOpenFrontierV2ErdosStrausDensityAndLiveLean(t *testing.T) {
	prob, err := ResolveOpenProblem("erdos_straus")
	if err != nil {
		t.Fatalf("ResolveOpenProblem(erdos_straus): %v", err)
	}
	if prob.KnownStatus != "OPEN_UNSOLVED" {
		t.Fatalf("erdos_straus KnownStatus = %q, want OPEN_UNSOLVED", prob.KnownStatus)
	}

	alreadyLearned := make(map[string]bool)
	alreadyRefuted := make(map[string]bool)
	var allSubGoals []FrontierSubGoal
	var descentRules []FrontierSubGoal
	var invCount int
	var finalObstructions []FrontierObstruction

	wantRoundCovered := []struct {
		mod     uint64
		covered int
	}{
		{mod: 12, covered: 10},   // Round 1: 10/12 = 83.33%
		{mod: 24, covered: 23},   // Round 2: 23/24 = 95.83%
		{mod: 120, covered: 118}, // Round 3: 118/120 = 59/60 = 98.33%
	}

	for round := 1; round <= 3; round++ {
		sgs, obs := GenerateFrontierRoundSubGoals(prob, round, 8, alreadyLearned, alreadyRefuted)
		if len(sgs) == 0 {
			t.Fatalf("erdos_straus round %d produced 0 new sub-goals", round)
		}
		if len(obs) == 0 {
			t.Fatalf("erdos_straus round %d produced 0 obstructions (open problem must remain open)", round)
		}
		for _, sg := range sgs {
			if alreadyLearned[sg.Name] || alreadyRefuted[sg.Name] {
				t.Fatalf("erdos_straus round %d repeated sub-goal %q", round, sg.Name)
			}
			if sg.ExpectRefuted {
				alreadyRefuted[sg.Name] = true
			} else {
				alreadyLearned[sg.Name] = true
				switch sg.Kind {
				case "invariant":
					invCount++
				case "congruence_descent":
					if sg.Modulus == 0 {
						t.Fatalf("erdos_straus congruence_descent %q has Modulus=0", sg.Name)
					}
					descentRules = append(descentRules, sg)
				}
			}
			allSubGoals = append(allSubGoals, sg)
		}

		// Verify exact non-overlapping residue coverage at this round's LCM.
		want := wantRoundCovered[round-1]
		covered := 0
		for r := uint64(0); r < want.mod; r++ {
			for _, rule := range descentRules {
				if r%rule.Modulus == rule.Residue {
					covered++
					break
				}
			}
		}
		if covered != want.covered {
			t.Fatalf("erdos_straus round %d covered %d/%d residues, want %d/%d",
				round, covered, want.mod, want.covered, want.mod)
		}
		if len(obs) != int(want.mod)-covered {
			t.Fatalf("erdos_straus round %d returned %d obstructions, want %d",
				round, len(obs), int(want.mod)-covered)
		}
		finalObstructions = obs
	}

	if invCount < 2 {
		t.Fatalf("erdos_straus got %d invariants, want >= 2", invCount)
	}
	if len(descentRules) != 8 {
		t.Fatalf("erdos_straus got %d congruence_descent rules, want 8", len(descentRules))
	}
	if len(alreadyRefuted) < 3 {
		t.Fatalf("erdos_straus got %d refuted false probes, want >= 3", len(alreadyRefuted))
	}

	// Verify final obstructions are exactly 1 and 49 (mod 120).
	obsSet := make(map[uint64]bool)
	for _, ob := range finalObstructions {
		if ob.Modulus != 120 {
			t.Fatalf("expected final obstruction modulus 120, got %d", ob.Modulus)
		}
		obsSet[ob.Residue] = true
	}
	if !obsSet[1] || !obsSet[49] || len(obsSet) != 2 {
		t.Fatalf("expected final obstructions {1, 49} mod 120, got %+v", obsSet)
	}

	leanBin := ofTestFindLeanBin(t)
	ofTestVerifySubGoalsInLean(t, leanBin, allSubGoals)
}

func TestOpenFrontierV2BealAndLandauLiveLean(t *testing.T) {
	leanBin := ofTestFindLeanBin(t)

	for _, tc := range []struct {
		id             string
		wantMinInv     int
		wantMinBounded int
		wantMinRefuted int
	}{
		{
			id:             "beal",
			wantMinInv:     5,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
		{
			id:             "bunyakovsky_sq1",
			wantMinInv:     5,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
	} {
		t.Run(tc.id, func(t *testing.T) {
			prob, err := ResolveOpenProblem(tc.id)
			if err != nil {
				t.Fatalf("ResolveOpenProblem(%q): %v", tc.id, err)
			}
			if prob.KnownStatus != "OPEN_UNSOLVED" {
				t.Fatalf("%s KnownStatus = %q, want OPEN_UNSOLVED", tc.id, prob.KnownStatus)
			}

			alreadyLearned := make(map[string]bool)
			alreadyRefuted := make(map[string]bool)
			var allSubGoals []FrontierSubGoal
			var invCount, boundedCount int

			for round := 1; round <= 3; round++ {
				sgs, obs := GenerateFrontierRoundSubGoals(prob, round, 8, alreadyLearned, alreadyRefuted)
				if len(sgs) == 0 {
					t.Fatalf("%s round %d produced 0 new sub-goals", tc.id, round)
				}
				if len(obs) == 0 {
					t.Fatalf("%s round %d produced 0 obstructions (open problem must remain open)", tc.id, round)
				}
				for _, sg := range sgs {
					if alreadyLearned[sg.Name] || alreadyRefuted[sg.Name] {
						t.Fatalf("%s round %d repeated sub-goal %q", tc.id, round, sg.Name)
					}
					if sg.ExpectRefuted {
						alreadyRefuted[sg.Name] = true
					} else {
						alreadyLearned[sg.Name] = true
						switch sg.Kind {
						case "invariant":
							invCount++
						case "bounded_check":
							boundedCount++
						}
					}
					allSubGoals = append(allSubGoals, sg)
				}
			}

			if invCount < tc.wantMinInv {
				t.Fatalf("%s got %d invariants, want >= %d", tc.id, invCount, tc.wantMinInv)
			}
			if boundedCount < tc.wantMinBounded {
				t.Fatalf("%s got %d bounded checks, want >= %d", tc.id, boundedCount, tc.wantMinBounded)
			}
			if len(alreadyRefuted) < tc.wantMinRefuted {
				t.Fatalf("%s got %d refuted false probes, want >= %d", tc.id, len(alreadyRefuted), tc.wantMinRefuted)
			}

			ofTestVerifySubGoalsInLean(t, leanBin, allSubGoals)
		})
	}
}

func TestOpenFrontierV2Helpers(t *testing.T) {
	if got := of2NextLandauSq1AtLeast(20); got != 20 {
		t.Fatalf("of2NextLandauSq1AtLeast(20) = %d, want 20", got)
	}
	if got := of2NextLandauSq1AtLeast(40); got != 40 {
		t.Fatalf("of2NextLandauSq1AtLeast(40) = %d, want 40", got)
	}
	if got := of2NextLandauSq1AtLeast(60); got != 66 {
		t.Fatalf("of2NextLandauSq1AtLeast(60) = %d, want 66", got)
	}
}
