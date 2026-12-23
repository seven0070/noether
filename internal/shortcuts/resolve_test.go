package shortcuts

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"noether/internal/diag"
	"noether/internal/kernel"
)

func polyCert(t *testing.T, goal, lhs, rhs string) *kernel.Cert {
	t.Helper()
	sp := diag.Span{File: "demo.noe", Line: 1, Col: 1}
	o, err := kernel.NewObligation("o1", sp, kernel.StatusProved, kernel.RulePolyEq, goal, kernel.PolyEqEvidence{LHS: lhs, RHS: rhs})
	if err != nil {
		t.Fatal(err)
	}
	return kernel.FinalizeCert(strings.Repeat("b", 64), []kernel.Obligation{o})
}

func TestNormalizeGoalEquivalences(t *testing.T) {
	same := [][]string{
		{"a == b", "b == a", "  b   ==a ", "(a == b)", "((b)==(a))"},
		{"(a + b)*(a - b) == a^2 - b^2", "a^2-b^2 == (a+b)*(a-b)", " ( (a + b) * (a - b) )==( a^2 - b^2 ) "},
		{"x <= y", "(x<=y)", " x   <=  y "},
		{"forall n in N : n >= 0", "forall   n in N: n>=0"},
	}
	for _, g := range same {
		want := NormalizeGoal(g[0])
		for _, s := range g[1:] {
			if got := NormalizeGoal(s); got != want {
				t.Errorf("NormalizeGoal(%q)=%q want %q", s, got, want)
			}
		}
	}
	// Must NOT collide.
	diff := [][2]string{
		{"a == b", "a == c"},
		{"x <= y", "y <= x"},
		{"x >= y", "y >= x"},
		{"x != y", "y == x"},
		{"(a+b)*c == d", "a+(b*c) == d"},
		{"ab == c", "a b == c"},
	}
	for _, d := range diff {
		if NormalizeGoal(d[0]) == NormalizeGoal(d[1]) {
			t.Errorf("unsound collision: %q vs %q", d[0], d[1])
		}
	}
}

func TestHarvestRoundTripAndCommutativeLookup(t *testing.T) {
	cert := polyCert(t, "(a + b)*(a - b) == a^2 - b^2", "(a + b)*(a - b)", "a^2 - b^2")
	path := filepath.Join(t.TempDir(), "s.json")
	lib, _ := Load(path)
	if n, err := lib.HarvestCert("demo.noe", cert); err != nil || n != 1 {
		t.Fatalf("harvest: %d %v", n, err)
	}
	if n, _ := lib.HarvestCert("demo.noe", cert); n != 0 {
		t.Fatalf("duplicate harvest added %d", n)
	}
	if err := Save(path, lib); err != nil {
		t.Fatal(err)
	}
	re, err := Load(path)
	if err != nil {
		t.Fatal(err)
	}
	sc, ok := re.Lookup("a^2 - b^2  ==  (a+b) * (a-b)")
	if !ok || sc.Status != kernel.StatusProved || sc.KernelDigestSHA256 != cert.KernelDigestSHA256 {
		t.Fatalf("commutative lookup failed: ok=%v sc=%+v", ok, sc)
	}
}

func TestIntegrityRejectsTamperedEntries(t *testing.T) {
	cert := polyCert(t, "a + b == b + a", "a + b", "b + a")
	path := filepath.Join(t.TempDir(), "s.json")
	lib, _ := Load(path)
	if _, err := lib.HarvestCert("x", cert); err != nil {
		t.Fatal(err)
	}
	if err := Save(path, lib); err != nil {
		t.Fatal(err)
	}
	raw, _ := os.ReadFile(path)

	mutate := func(name string, f func(m map[string]any)) {
		var doc map[string]any
		_ = json.Unmarshal(raw, &doc)
		f(doc["shortcuts"].([]any)[0].(map[string]any))
		b, _ := json.Marshal(doc)
		p := filepath.Join(t.TempDir(), name+".json")
		_ = os.WriteFile(p, b, 0o644)
		l, err := Load(p)
		if err != nil {
			t.Fatal(err)
		}
		if len(l.Shortcuts) != 0 || l.Stats().RejectedTamper != 1 {
			t.Errorf("%s: tampered entry accepted: %+v stats=%+v", name, l.Shortcuts, l.Stats())
		}
		if _, ok := l.Lookup("a + b == b + a"); ok {
			t.Errorf("%s: lookup returned tampered shortcut", name)
		}
	}
	mutate("digest", func(m map[string]any) { m["kernel_digest_sha256"] = strings.Repeat("0", 64) })
	mutate("badhex", func(m map[string]any) { m["kernel_digest_sha256"] = "zz" })
	mutate("goal", func(m map[string]any) { m["goal_norm"] = "a==c" })
	mutate("status", func(m map[string]any) { m["status"] = "CHECKED" })
	mutate("rule", func(m map[string]any) { m["rule"] = "SAT_MODEL" })

	// In-memory tampering after load is also caught at Lookup time.
	good, _ := Load(path)
	good.Shortcuts[0].KernelDigestSHA256 = strings.Repeat("1", 64)
	if _, ok := good.Lookup("a + b == b + a"); ok {
		t.Fatal("in-memory tampered entry served")
	}
}

func TestResolveOrProveCacheSpeedup(t *testing.T) {
	lib := &Library{}
	cert := polyCert(t, "a*b == b*a", "a*b", "b*a")
	calls := 0
	prover := func() (Proof, error) {
		calls++
		time.Sleep(60 * time.Millisecond) // stand-in for an expensive proof search
		return Proof{Status: kernel.StatusProved, Rule: kernel.RulePolyEq, Cert: cert, SourceTarget: "t"}, nil
	}
	r1, err := lib.ResolveOrProve("a*b == b*a", prover)
	if err != nil || r1.FromCache || !r1.Cached || r1.Status != kernel.StatusProved {
		t.Fatalf("miss: %+v %v", r1, err)
	}
	r2, err := lib.ResolveOrProve("  (b * a) == (a * b) ", prover) // normalised + commuted
	if err != nil || !r2.FromCache || r2.Status != kernel.StatusProved {
		t.Fatalf("hit: %+v %v", r2, err)
	}
	if calls != 1 {
		t.Fatalf("prover ran %d times; hit must skip it", calls)
	}
	if r2.ElapsedMs*10 > r1.ElapsedMs {
		t.Fatalf("expected >=10x speedup: miss=%.3fms hit=%.3fms", r1.ElapsedMs, r2.ElapsedMs)
	}
	for i := 0; i < 5; i++ {
		_, _ = lib.ResolveOrProve("a*b == b*a", prover)
	}
	st := lib.Stats()
	if st.Hits != 6 || st.Misses != 1 || st.Stored != 1 || st.SavedMs < 6*50 {
		t.Fatalf("stats: %+v", st)
	}
	t.Logf("miss=%.2fms hit=%.4fms saved=%.1fms stats=%+v", r1.ElapsedMs, r2.ElapsedMs, st.SavedMs, st)
}

func TestEpistemicNonInflationOnlyProvedOrCertifiedCached(t *testing.T) {
	digest := strings.Repeat("a", 64)
	for _, st := range []kernel.Status{kernel.StatusChecked, kernel.StatusBounded, kernel.StatusRefuted, kernel.StatusUnknown, kernel.Status("PROOF_BY_VIBES"), kernel.Status("")} {
		lib := &Library{}
		calls := 0
		prover := func() (Proof, error) {
			calls++
			return Proof{Status: st, Rule: kernel.RuleCheckedSim, KernelDigestSHA256: digest}, nil
		}
		r1, err := lib.ResolveOrProve("goal == x", prover)
		if err != nil || r1.Cached || r1.FromCache {
			t.Fatalf("%q cached: %+v %v", st, r1, err)
		}
		if st == "PROOF_BY_VIBES" || st == "" {
			if r1.Status != kernel.StatusUnknown {
				t.Fatalf("invalid status %q must degrade to UNKNOWN, got %q", st, r1.Status)
			}
		} else if r1.Status != st {
			t.Fatalf("status altered %q -> %q", st, r1.Status)
		}
		r2, _ := lib.ResolveOrProve("goal == x", prover)
		if r2.FromCache || calls != 2 || len(lib.Shortcuts) != 0 {
			t.Fatalf("%q leaked into cache: %+v calls=%d store=%d", st, r2, calls, len(lib.Shortcuts))
		}
		if lib.Stats().SkippedWeak != 2 || lib.Stats().Stored != 0 {
			t.Fatalf("%q stats: %+v", st, lib.Stats())
		}
	}
	// CERTIFIED is cacheable; a strong status without a valid kernel digest is not.
	lib := &Library{}
	r, _ := lib.ResolveOrProve("p is prime", func() (Proof, error) {
		return Proof{Status: kernel.StatusCertified, Rule: kernel.RulePrimeCert, KernelDigestSHA256: digest}, nil
	})
	if !r.Cached {
		t.Fatalf("CERTIFIED should cache: %+v", r)
	}
	r, _ = lib.ResolveOrProve("q == q2", func() (Proof, error) {
		return Proof{Status: kernel.StatusProved, Rule: kernel.RuleRefl}, nil
	})
	if r.Cached || len(lib.Shortcuts) != 1 {
		t.Fatalf("PROVED without kernel digest must not cache: %+v", r)
	}
	// A hit never returns a stronger status than stored.
	hit, _ := lib.ResolveOrProve("p is prime", func() (Proof, error) { t.Fatal("prover ran on hit"); return Proof{}, nil })
	if hit.Status != kernel.StatusCertified {
		t.Fatalf("hit status inflated/changed: %+v", hit)
	}
}

func TestResolveProverErrorAndBadCertNotCached(t *testing.T) {
	lib := &Library{}
	_, err := lib.ResolveOrProve("g == h", func() (Proof, error) { return Proof{}, errors.New("boom") })
	if err == nil || len(lib.Shortcuts) != 0 || lib.Stats().ProverErrors != 1 {
		t.Fatalf("err path: %v %+v", err, lib.Stats())
	}
	bad := polyCert(t, "a == a", "a", "a")
	bad.KernelDigestSHA256 = strings.Repeat("0", 64) // forged digest => kernel rejects
	_, err = lib.ResolveOrProve("a == a", func() (Proof, error) {
		return Proof{Status: kernel.StatusProved, Rule: kernel.RulePolyEq, Cert: bad}, nil
	})
	if err == nil || len(lib.Shortcuts) != 0 {
		t.Fatalf("forged cert cached: %v", err)
	}
	if _, err := lib.ResolveOrProve("x", nil); err == nil {
		t.Fatal("nil prover accepted")
	}
}

func TestLegacyEntriesUpgradedOnLoad(t *testing.T) {
	d := strings.Repeat("c", 64)
	legacy := strings.ReplaceAll(`{"schema":"noether.shortcuts/v1","shortcuts":[
	 {"id":"old","goal_norm":"(b == a)","rule":"REFL","status":"PROVED","cert_digest":"DIGEST","source_target":"x","saved_at":"t","hits":3},
	 {"id":"weak","goal_norm":"w","rule":"REFL","status":"CHECKED","cert_digest":"DIGEST"}]}`, "DIGEST", d)
	p := filepath.Join(t.TempDir(), "l.json")
	_ = os.WriteFile(p, []byte(legacy), 0o644)
	lib, err := Load(p)
	if err != nil {
		t.Fatal(err)
	}
	if len(lib.Shortcuts) != 1 {
		t.Fatalf("want 1 upgraded legacy entry (weak dropped), got %+v", lib.Shortcuts)
	}
	if _, ok := lib.Lookup("a == b"); !ok {
		t.Fatal("upgraded legacy entry not found via canonical goal")
	}
}

func TestConcurrentResolve(t *testing.T) {
	lib := &Library{}
	d := strings.Repeat("e", 64)
	var wg sync.WaitGroup
	for i := 0; i < 32; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			_, _ = lib.ResolveOrProve("m == n", func() (Proof, error) {
				return Proof{Status: kernel.StatusProved, Rule: kernel.RuleRefl, KernelDigestSHA256: d}, nil
			})
		}()
	}
	wg.Wait()
	st := lib.Stats()
	if st.Hits+st.Misses != 32 || len(lib.Shortcuts) != 1 {
		t.Fatalf("concurrency: %+v store=%d", st, len(lib.Shortcuts))
	}
}
