package vade

import (
	"testing"
)

func TestOpenFrontierExtLiveLean(t *testing.T) {
	leanBin := ofTestFindLeanBin(t)

	for _, tc := range []struct {
		id              string
		wantMinInv      int
		wantMinBounded  int
		wantMinRefuted  int
		wantObsContains string
	}{
		{
			id:             "twin_primes",
			wantMinInv:     4,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
		{
			id:             "odd_perfect",
			wantMinInv:     5,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
		{
			id:             "brocard",
			wantMinInv:     6,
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
					if sg.Modulus != 0 && sg.Kind == "congruence_descent" {
						t.Fatalf("%s unexpected congruence_descent modulus %d on %q", tc.id, sg.Modulus, sg.Name)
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

func TestOpenFrontierExtHelpers(t *testing.T) {
	if got := ofxNextTwinPrimeAtLeast(59); got != 59 {
		t.Fatalf("ofxNextTwinPrimeAtLeast(59) = %d, want 59", got)
	}
	if got := ofxNextTwinPrimeAtLeast(149); got != 149 {
		t.Fatalf("ofxNextTwinPrimeAtLeast(149) = %d, want 149", got)
	}
	if got := ofxNextTwinPrimeAtLeast(281); got != 281 {
		t.Fatalf("ofxNextTwinPrimeAtLeast(281) = %d, want 281", got)
	}
	if got := ofxSigma(6); got != 12 {
		t.Fatalf("ofxSigma(6) = %d, want 12", got)
	}
	if got := ofxSigma(15); got != 24 {
		t.Fatalf("ofxSigma(15) = %d, want 24", got)
	}
	if got := ofxFactBig(7).String(); got != "5040" {
		t.Fatalf("ofxFactBig(7) = %s, want 5040", got)
	}
	if got := ofxFactBig(16).String(); got != "20922789888000" {
		t.Fatalf("ofxFactBig(16) = %s, want 20922789888000", got)
	}
	// Verify round 4+ range progression has no overlap.
	for r := 1; r <= 4; r++ {
		lo, hi := ofxOddPerfectRangeForRound(r)
		if lo%2 != 1 || hi%2 != 1 || lo >= hi {
			t.Fatalf("odd_perfect round %d invalid odd range [%d, %d]", r, lo, hi)
		}
		blo, bhi := ofxBrocardRangeForRound(r)
		if blo < 8 || bhi != blo+2 {
			t.Fatalf("brocard round %d invalid range [%d, %d]", r, blo, bhi)
		}
	}
}
