package vade

import (
	"context"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func grMakeTempSubject(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	manifest := `{
  "name": "mini-noether",
  "kind": "harness",
  "stage": "developed",
  "capabilities": ["lean4_proof_search", "covering_synthesis"],
  "limits": ["open conjectures remain OPEN_UNSOLVED"],
  "test_command": "true"
}
`
	if err := os.WriteFile(filepath.Join(dir, "subject.json"), []byte(manifest), 0o644); err != nil {
		t.Fatalf("write subject.json: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "README.md"), []byte("# mini-noether\n"), 0o644); err != nil {
		t.Fatalf("write README.md: %v", err)
	}
	goSrc := "package mini\n\ntype Widget struct{ N int }\n\nfunc Solve(w Widget) int { return w.N }\nfunc (w Widget) Check() bool { return w.N >= 0 }\n"
	if err := os.WriteFile(filepath.Join(dir, "solver.go"), []byte(goSrc), 0o644); err != nil {
		t.Fatalf("write solver.go: %v", err)
	}
	if err := os.WriteFile(filepath.Join(dir, "solver_test.go"), []byte("package mini\nfunc TestSolve() {}\n"), 0o644); err != nil {
		t.Fatalf("write solver_test.go: %v", err)
	}
	leanSrc := "theorem demo_ok : True := by trivial\nlemma helper_ok : 1 = 1 := rfl\ndef idNat (n : Nat) : Nat := n\nstructure Box where x : Nat\ninductive Tag | a | b\n"
	if err := os.WriteFile(filepath.Join(dir, "Demo.lean"), []byte(leanSrc), 0o644); err != nil {
		t.Fatalf("write Demo.lean: %v", err)
	}
	pySrc := "class Runner:\n    pass\n\ndef run():\n    return 1\n"
	if err := os.WriteFile(filepath.Join(dir, "script.py"), []byte(pySrc), 0o644); err != nil {
		t.Fatalf("write script.py: %v", err)
	}
	// Ignored directories should not affect scan counts or fingerprint.
	for _, skip := range []string{".git", ".lake", "bin", "discoveries", "tools"} {
		sd := filepath.Join(dir, skip)
		if err := os.MkdirAll(sd, 0o755); err != nil {
			t.Fatalf("mkdir %s: %v", skip, err)
		}
		if err := os.WriteFile(filepath.Join(sd, "ignored.go"), []byte("package ignored\nfunc SkipMe() {}\n"), 0o644); err != nil {
			t.Fatalf("write ignored file in %s: %v", skip, err)
		}
	}
	return dir
}

func TestGrowOrganismScanRepoAndManifest(t *testing.T) {
	repoRoot, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatalf("abs repo root: %v", err)
	}
	scan1, err := ScanGrowSubject(repoRoot)
	if err != nil {
		t.Fatalf("ScanGrowSubject(repo): %v", err)
	}
	if scan1.Name != "noether" {
		t.Fatalf("Name = %q, want noether", scan1.Name)
	}
	if scan1.Kind != "harness" {
		t.Fatalf("Kind = %q, want harness", scan1.Kind)
	}
	if scan1.Stage != "mature" {
		t.Fatalf("Stage = %q, want mature", scan1.Stage)
	}
	if len(scan1.Capabilities) != 8 {
		t.Fatalf("len(Capabilities) = %d, want 8", len(scan1.Capabilities))
	}
	if scan1.TestCommand != "make check-deps" {
		t.Fatalf("TestCommand = %q, want make check-deps", scan1.TestCommand)
	}
	if len(scan1.Gaps) != 0 {
		t.Fatalf("Gaps = %v, want empty", scan1.Gaps)
	}
	if scan1.GoFuncs == 0 || scan1.GoTypes == 0 || scan1.LeanDecls == 0 {
		t.Fatalf("expected non-zero symbol counts, got go_funcs=%d go_types=%d lean_decls=%d",
			scan1.GoFuncs, scan1.GoTypes, scan1.LeanDecls)
	}
	if scan1.Fingerprint == "" {
		t.Fatal("expected non-empty deterministic fingerprint")
	}

	// Deterministic second scan must match byte-for-byte.
	scan2, err := ScanGrowSubject(repoRoot)
	if err != nil {
		t.Fatalf("second ScanGrowSubject(repo): %v", err)
	}
	if scan1.Fingerprint != scan2.Fingerprint {
		t.Fatalf("fingerprint not deterministic: %s != %s", scan1.Fingerprint, scan2.Fingerprint)
	}

	// Temp subject checks .go/.lean/.py counting and skip dirs.
	tmp := grMakeTempSubject(t)
	tmpScan, err := ScanGrowSubject(tmp)
	if err != nil {
		t.Fatalf("ScanGrowSubject(tmp): %v", err)
	}
	if tmpScan.GoFuncs != 3 || tmpScan.GoTypes != 1 {
		t.Fatalf("tmp Go counts = funcs:%d types:%d, want funcs:3 types:1", tmpScan.GoFuncs, tmpScan.GoTypes)
	}
	if tmpScan.LeanDecls != 5 {
		t.Fatalf("tmp LeanDecls = %d, want 5", tmpScan.LeanDecls)
	}
	if tmpScan.PyDefs != 1 {
		t.Fatalf("tmp PyDefs = %d, want 1", tmpScan.PyDefs)
	}
	if tmpScan.FileCount != 6 {
		t.Fatalf("tmp FileCount = %d, want 6 (skip dirs excluded)", tmpScan.FileCount)
	}
}

func TestGrowOrganismObserveStopAndSteering(t *testing.T) {
	subject := grMakeTempSubject(t)
	statePath := filepath.Join(t.TempDir(), "state.json")

	org, err := AttachGrowOrganism(subject, statePath, map[string]float64{"quality": 3, "reliability": 1})
	if err != nil {
		t.Fatalf("AttachGrowOrganism: %v", err)
	}
	if org.State.StageAtAttach != "developed" {
		t.Fatalf("StageAtAttach = %q, want developed (inherit stage without reset)", org.State.StageAtAttach)
	}
	if org.Form().Name != "Sprout" {
		t.Fatalf("initial Form = %q, want Sprout", org.Form().Name)
	}
	if math.Abs(org.State.Steering["quality"]-0.75) > 1e-4 {
		t.Fatalf("steering[quality] = %g, want 0.75", org.State.Steering["quality"])
	}

	// Verify exact RL trait update (lr=0.08, score=1.0 -> reward=1.0, tags=["quality"] -> alignment=0.75).
	rep, err := org.Observe("proof-step", 1.0, []string{"quality"}, nil)
	if err != nil {
		t.Fatalf("Observe: %v", err)
	}
	wantTrait := grRound4(0.1 + 0.08*1.0*(0.5+0.75)) // 0.2
	if math.Abs(org.State.Traits["quality"]-wantTrait) > 1e-4 {
		t.Fatalf("traits[quality] = %g, want %g", org.State.Traits["quality"], wantTrait)
	}
	if !rep.Grew || rep.Stopped {
		t.Fatalf("expected Grew=true Stopped=false, got %+v", rep)
	}

	// Drive skill strength past 0.3 so it promotes to grown_skills.
	for i := 0; i < 3; i++ {
		if _, err := org.Observe("proof-step", 1.0, []string{"quality"}, nil); err != nil {
			t.Fatalf("Observe #%d: %v", i+2, err)
		}
	}
	if !grContainsString(org.State.GrownSkills, "proof-step") {
		t.Fatalf("expected 'proof-step' in grown_skills, got %v", org.State.GrownSkills)
	}

	// Stop halts all growth (Observe, Tick, Run, Evaluate).
	org.Stop()
	gpBefore := org.State.GrowthPoints
	genBefore := org.State.Generation
	obsStopped, err := org.Observe("blocked", 1.0, []string{"quality"}, nil)
	if err != nil {
		t.Fatalf("Observe while stopped: %v", err)
	}
	if !obsStopped.Stopped || obsStopped.Grew {
		t.Fatalf("expected Stopped=true Grew=false, got %+v", obsStopped)
	}
	tickStopped, err := org.Tick()
	if err != nil {
		t.Fatalf("Tick while stopped: %v", err)
	}
	if !tickStopped.Stopped || tickStopped.Grew {
		t.Fatalf("expected Tick Stopped=true Grew=false, got %+v", tickStopped)
	}
	runReports, err := org.Run(5)
	if err != nil {
		t.Fatalf("Run while stopped: %v", err)
	}
	if len(runReports) != 0 {
		t.Fatalf("expected 0 run reports while stopped, got %d", len(runReports))
	}
	evalStopped, err := org.Evaluate(context.Background(), "", 5*time.Second)
	if err != nil {
		t.Fatalf("Evaluate while stopped: %v", err)
	}
	if !evalStopped.Stopped {
		t.Fatalf("expected Evaluate Stopped=true, got %+v", evalStopped)
	}
	if org.State.GrowthPoints != gpBefore || org.State.Generation != genBefore {
		t.Fatalf("growth mutated while stopped: gp %g->%g, gen %d->%d",
			gpBefore, org.State.GrowthPoints, genBefore, org.State.Generation)
	}

	// Resume restarts growth and persists via LoadGrowOrganism.
	org.Resume()
	tickOK, err := org.Tick()
	if err != nil {
		t.Fatalf("Tick after resume: %v", err)
	}
	if !tickOK.Grew || tickOK.Stopped {
		t.Fatalf("expected Tick Grew=true after resume, got %+v", tickOK)
	}
	loaded, err := LoadGrowOrganism(statePath)
	if err != nil {
		t.Fatalf("LoadGrowOrganism: %v", err)
	}
	if loaded.State.Generation != org.State.Generation || loaded.State.GrowthPoints != org.State.GrowthPoints {
		t.Fatalf("reloaded state mismatch: gen=%d/%d gp=%g/%g",
			loaded.State.Generation, org.State.Generation, loaded.State.GrowthPoints, org.State.GrowthPoints)
	}
}

func TestGrowOrganismWallsMetamorphosisAndCeiling(t *testing.T) {
	subject := grMakeTempSubject(t)
	beforeFP, err := ScanGrowSubject(subject)
	if err != nil {
		t.Fatalf("ScanGrowSubject before: %v", err)
	}
	statePath := filepath.Join(t.TempDir(), "state.json")
	org, err := AttachGrowOrganism(subject, statePath, map[string]float64{"reliability": 1})
	if err != nil {
		t.Fatalf("AttachGrowOrganism: %v", err)
	}

	// Planner locked on Sprout.
	if p := org.Plan(); !p.Locked {
		t.Fatalf("expected planner locked on Sprout, got %+v", p)
	}

	// 3 consecutive failures trigger autonomous metamorphosis Sprout -> Juvenile.
	fail := false
	var meta *GrowMetamorphosisRecord
	for i := 0; i < WallFailureStreak; i++ {
		rep, err := org.Observe("hard-wall", 0.1, []string{"reliability"}, &fail)
		if err != nil {
			t.Fatalf("Observe failure %d: %v", i+1, err)
		}
		if rep.Metamorphosis != nil {
			meta = rep.Metamorphosis
		}
	}
	if meta == nil || meta.From != "Sprout" || meta.To != "Juvenile" || !meta.SubjectUntouched {
		t.Fatalf("unexpected metamorphosis record: %+v", meta)
	}
	if org.Form().Name != "Juvenile" {
		t.Fatalf("Form = %q, want Juvenile", org.Form().Name)
	}

	// Planner unlocked on Juvenile and includes open frontier watch.
	plan := org.Plan()
	if plan.Locked || len(plan.Steps) == 0 {
		t.Fatalf("expected unlocked planner with steps on Juvenile, got %+v", plan)
	}
	foundFrontier := false
	for _, step := range plan.Steps {
		if strings.Contains(step, FrontierStatusOpenUnsolved) {
			foundFrontier = true
		}
	}
	if !foundFrontier {
		t.Fatalf("expected open frontier watch in plan steps: %v", plan.Steps)
	}

	// Hitting trait ceiling on Tick also triggers metamorphosis Juvenile -> Adult.
	org.State.Traits["reliability"] = org.Form().Cap
	tickRep, err := org.Tick()
	if err != nil {
		t.Fatalf("Tick at ceiling: %v", err)
	}
	if tickRep.Metamorphosis == nil || tickRep.Metamorphosis.From != "Juvenile" || tickRep.Metamorphosis.To != "Adult" || !tickRep.Metamorphosis.SubjectUntouched {
		t.Fatalf("expected Juvenile->Adult ceiling metamorphosis, got %+v", tickRep)
	}

	// Evaluate runs subject test_command ("true") and feeds score 1.0 into Observe.
	ev, err := org.Evaluate(context.Background(), "", 10*time.Second)
	if err != nil {
		t.Fatalf("Evaluate: %v", err)
	}
	if ev.Score != 1.0 {
		t.Fatalf("Evaluate score = %g, want 1.0", ev.Score)
	}

	afterFP, err := ScanGrowSubject(subject)
	if err != nil {
		t.Fatalf("ScanGrowSubject after: %v", err)
	}
	if beforeFP.Fingerprint != afterFP.Fingerprint {
		t.Fatalf("subject fingerprint mutated during metamorphosis: %s != %s", beforeFP.Fingerprint, afterFP.Fingerprint)
	}
}

func TestGrowOrganismGraftDetachAndOriginalsByteIdentical(t *testing.T) {
	subject := grMakeTempSubject(t)
	beforeFP, err := ScanGrowSubject(subject)
	if err != nil {
		t.Fatalf("ScanGrowSubject before: %v", err)
	}
	statePath := filepath.Join(t.TempDir(), "state.json")
	org, err := AttachGrowOrganism(subject, statePath, map[string]float64{"quality": 1})
	if err != nil {
		t.Fatalf("AttachGrowOrganism: %v", err)
	}
	for i := 0; i < 4; i++ {
		if _, err := org.Observe("verify_lemma", 1.0, []string{"quality"}, nil); err != nil {
			t.Fatalf("Observe: %v", err)
		}
	}

	// Graft exports grown/ without deleting state file.
	graftRep, err := org.Graft()
	if err != nil {
		t.Fatalf("Graft: %v", err)
	}
	if !graftRep.Grafted || graftRep.Detached || !graftRep.KeptGrown {
		t.Fatalf("unexpected graft report: %+v", graftRep)
	}
	if _, err := os.Stat(statePath); err != nil {
		t.Fatalf("expected state file kept after Graft: %v", err)
	}

	// Detach exports grown/ and deletes state file.
	detRep, err := org.Detach(true)
	if err != nil {
		t.Fatalf("Detach: %v", err)
	}
	if !detRep.Detached || !detRep.KeptGrown {
		t.Fatalf("unexpected detach report: %+v", detRep)
	}
	if _, err := os.Stat(statePath); !os.IsNotExist(err) {
		t.Fatalf("expected state file deleted after Detach, got err=%v", err)
	}
	for _, rel := range []string{"grown/grown.json", "grown/GROWN.md", "grown/skills/verify_lemma.md"} {
		if _, err := os.Stat(filepath.Join(subject, rel)); err != nil {
			t.Fatalf("missing exported file %s: %v", rel, err)
		}
	}
	grownRaw, err := os.ReadFile(filepath.Join(subject, "grown", "grown.json"))
	if err != nil {
		t.Fatalf("read grown.json: %v", err)
	}
	var grownMap map[string]any
	if err := json.Unmarshal(grownRaw, &grownMap); err != nil {
		t.Fatalf("invalid grown.json: %v", err)
	}

	afterFP, err := ScanGrowSubject(subject)
	if err != nil {
		t.Fatalf("ScanGrowSubject after: %v", err)
	}
	if beforeFP.Fingerprint != afterFP.Fingerprint {
		t.Fatalf("original files modified after Graft/Detach: %s != %s", beforeFP.Fingerprint, afterFP.Fingerprint)
	}
}

func TestGrowOrganismForkMergeSnapshotRollbackAndTeach(t *testing.T) {
	subject := grMakeTempSubject(t)
	tmp := t.TempDir()
	statePath := filepath.Join(tmp, "parent.json")

	org, err := AttachGrowOrganism(subject, statePath, map[string]float64{"quality": 2, "covering_synthesis": 1})
	if err != nil {
		t.Fatalf("AttachGrowOrganism: %v", err)
	}
	if _, err := org.Observe("seed-skill", 0.9, []string{"quality"}, nil); err != nil {
		t.Fatalf("Observe: %v", err)
	}

	// Deterministic Fork check.
	forkA, err := org.Fork(filepath.Join(tmp, "fork-a.json"), 0.05, 7)
	if err != nil {
		t.Fatalf("Fork A: %v", err)
	}
	forkB, err := org.Fork(filepath.Join(tmp, "fork-b.json"), 0.05, 7)
	if err != nil {
		t.Fatalf("Fork B: %v", err)
	}
	for k, va := range forkA.State.Traits {
		if forkB.State.Traits[k] != va {
			t.Fatalf("fork not deterministic on trait %q: %g != %g", k, va, forkB.State.Traits[k])
		}
	}

	// Snapshot + Rollback.
	snapPath, err := org.Snapshot("before-change")
	if err != nil {
		t.Fatalf("Snapshot: %v", err)
	}
	gpAtSnap := org.State.GrowthPoints
	if _, err := org.Observe("extra-step", 0.95, []string{"quality"}, nil); err != nil {
		t.Fatalf("Observe extra: %v", err)
	}
	if org.State.GrowthPoints <= gpAtSnap {
		t.Fatal("expected growth points to advance after extra observation")
	}
	if _, err := org.Rollback(snapPath); err != nil {
		t.Fatalf("Rollback: %v", err)
	}
	if org.State.GrowthPoints != gpAtSnap {
		t.Fatalf("GrowthPoints after rollback = %g, want %g", org.State.GrowthPoints, gpAtSnap)
	}

	// Merge incorporates stronger skill from other organism.
	if _, err := forkA.Observe("other-only-skill", 1.0, []string{"covering_synthesis"}, nil); err != nil {
		t.Fatalf("forkA Observe: %v", err)
	}
	mergedStatus := org.Merge(forkA)
	if mergedStatus.Fitness <= 0 {
		t.Fatalf("unexpected merged fitness %g", mergedStatus.Fitness)
	}
	if _, ok := org.State.Skills["other-only-skill"]; !ok {
		t.Fatal("expected Merge to carry over other-only-skill")
	}

	// Teach requires Elder.
	if _, err := org.Teach(subject, filepath.Join(tmp, "child-early.json")); err == nil {
		t.Fatal("expected Teach to fail before Elder form")
	}
	fail := false
	for org.State.FormLevel < len(GrowForms) {
		for i := 0; i < WallFailureStreak; i++ {
			if _, err := org.Observe("climb-wall", 0.1, []string{"reliability"}, &fail); err != nil {
				t.Fatalf("Observe climb: %v", err)
			}
		}
	}
	child, err := org.Teach(subject, filepath.Join(tmp, "child-elder.json"))
	if err != nil {
		t.Fatalf("Teach at Elder: %v", err)
	}
	if child.State.Lineage.Parent != org.State.SubjectName {
		t.Fatalf("child parent = %q, want %q", child.State.Lineage.Parent, org.State.SubjectName)
	}
	if child.State.Traits["quality"] <= 0.1 {
		t.Fatalf("expected warmed child trait > 0.1, got %g", child.State.Traits["quality"])
	}
}

func TestGrowOrganismRenderDashboardHTMLEscaping(t *testing.T) {
	subject := grMakeTempSubject(t)
	statePath := filepath.Join(t.TempDir(), "state.json")
	org, err := AttachGrowOrganism(subject, statePath, map[string]float64{"quality": 1})
	if err != nil {
		t.Fatalf("AttachGrowOrganism: %v", err)
	}
	xss := `<script>alert("xss")</script>`
	if _, err := org.Observe(xss, 0.9, []string{"quality"}, nil); err != nil {
		t.Fatalf("Observe xss: %v", err)
	}
	org.State.SubjectName = "evil<img src=x onerror=alert(1)>"
	dashPath, err := org.RenderDashboardHTML(filepath.Join(t.TempDir(), "dashboard.html"))
	if err != nil {
		t.Fatalf("RenderDashboardHTML: %v", err)
	}
	raw, err := os.ReadFile(dashPath)
	if err != nil {
		t.Fatalf("read dashboard: %v", err)
	}
	body := string(raw)
	if strings.Contains(body, "<script>") || strings.Contains(body, "<img src=x") {
		t.Fatal("dashboard did not escape HTML payload")
	}
	for _, want := range []string{"Sprout", "memory", "routes", "Traits", "Chronicle", "OPEN_UNSOLVED", "NOT model-weight training", "Lean 4 kernel verification"} {
		if !strings.Contains(body, want) {
			t.Fatalf("dashboard missing expected section/text %q", want)
		}
	}
}

func TestGrowOrganismNoetherLifecycleDemo(t *testing.T) {
	subject := grMakeTempSubject(t)
	outDir := filepath.Join(t.TempDir(), "grow_demo")

	rep, err := RunNoetherGrowLifecycleDemo(subject, outDir)
	if err != nil {
		t.Fatalf("RunNoetherGrowLifecycleDemo: %v", err)
	}
	if rep.FinalForm != "Elder" || rep.FormLevel != 5 {
		t.Fatalf("FinalForm = %q (level %d), want Elder (5)", rep.FinalForm, rep.FormLevel)
	}
	if !rep.OriginalUntouched {
		t.Fatalf("expected OriginalUntouched=true, before=%s after=%s", rep.FingerprintBefore, rep.FingerprintAfter)
	}
	if rep.Metamorphoses != 4 {
		t.Fatalf("Metamorphoses = %d, want 4", rep.Metamorphoses)
	}
	if len(rep.GrownSkills) == 0 {
		t.Fatal("expected promoted grown_skills from Noether milestones")
	}
	for _, conj := range []string{"erdos_straus", "collatz"} {
		if got := rep.OpenConjectureStatuses[conj]; got != FrontierStatusOpenUnsolved {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want %q", conj, got, FrontierStatusOpenUnsolved)
		}
	}
	for _, path := range []string{rep.DashboardPath, rep.StatePath, rep.SnapshotPath, rep.ForkStatePath, filepath.Join(outDir, "grow_demo_report.json")} {
		if _, err := os.Stat(path); err != nil {
			t.Fatalf("expected demo artifact %s: %v", path, err)
		}
	}
}
