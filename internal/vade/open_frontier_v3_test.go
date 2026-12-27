package vade

import (
	"testing"
)

func TestOpenFrontierV3LiveLean(t *testing.T) {
	leanBin := ofTestFindLeanBin(t)

	for _, tc := range []struct {
		id             string
		wantMinInv     int
		wantMinBounded int
		wantMinRefuted int
	}{
		{
			id:             "sophie_germain",
			wantMinInv:     5,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
		{
			id:             "mersenne_primes",
			wantMinInv:     5,
			wantMinBounded: 3,
			wantMinRefuted: 3,
		},
		{
			id:             "fermat_composites",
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

func TestOpenFrontierV3FermatRound4AndHelpers(t *testing.T) {
	if got := of3NextSophieGermainAtLeast(53); got != 53 {
		t.Fatalf("of3NextSophieGermainAtLeast(53) = %d, want 53", got)
	}
	if got := of3NextSophieGermainAtLeast(131); got != 131 {
		t.Fatalf("of3NextSophieGermainAtLeast(131) = %d, want 131", got)
	}
	if got := of3NextSophieGermainAtLeast(251); got != 251 {
		t.Fatalf("of3NextSophieGermainAtLeast(251) = %d, want 251", got)
	}

	// Verify all known Fermat factors satisfy 2^(2^n) ≡ -1 (mod q) via math/big.
	for _, cert := range of3KnownFermatCerts {
		seq := of3FermatSquaringSeq(cert.N, cert.Factor)
		if len(seq) != int(cert.N)+1 {
			t.Fatalf("F_%d seq len = %d, want %d", cert.N, len(seq), cert.N+1)
		}
		if seq[cert.N].Uint64() != cert.Factor-1 {
			t.Fatalf("F_%d final residue mod %d = %s, want %d", cert.N, cert.Factor, seq[cert.N].String(), cert.Factor-1)
		}
	}

	// Verify Round 4 emits F_8 and Round 5 emits zero duplicates.
	prob, err := ResolveOpenProblem("fermat_composites")
	if err != nil {
		t.Fatalf("ResolveOpenProblem(fermat_composites): %v", err)
	}
	alreadyLearned := make(map[string]bool)
	alreadyRefuted := make(map[string]bool)
	var r4Goals []FrontierSubGoal
	for round := 1; round <= 4; round++ {
		sgs, obs := GenerateFrontierRoundSubGoals(prob, round, 8, alreadyLearned, alreadyRefuted)
		if len(obs) == 0 {
			t.Fatalf("fermat_composites round %d produced 0 obstructions", round)
		}
		for _, sg := range sgs {
			if sg.ExpectRefuted {
				alreadyRefuted[sg.Name] = true
			} else {
				alreadyLearned[sg.Name] = true
			}
			if round == 4 {
				r4Goals = append(r4Goals, sg)
			}
		}
	}
	if len(r4Goals) != 1 || r4Goals[0].Name != "fermat_f8_composite" {
		t.Fatalf("fermat_composites round 4 goals = %+v, want single fermat_f8_composite", r4Goals)
	}
	leanBin := ofTestFindLeanBin(t)
	ofTestVerifySubGoalsInLean(t, leanBin, r4Goals)

	r5Goals, _ := GenerateFrontierRoundSubGoals(prob, 5, 8, alreadyLearned, alreadyRefuted)
	if len(r5Goals) != 0 {
		t.Fatalf("fermat_composites round 5 should emit 0 duplicate goals, got %d", len(r5Goals))
	}
}
