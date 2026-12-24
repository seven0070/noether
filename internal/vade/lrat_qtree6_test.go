package vade

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestLRATQTree6Generation(t *testing.T) {
	if got := idx6Str(0); got != "(.i6 .q0 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("idx6Str(0) = %q", got)
	}
	if got := idx6Str(4095); got != "(.i6 .q3 .q3 .q3 .q3 .q3 .q3)" {
		t.Fatalf("idx6Str(4095) = %q", got)
	}
	if got := idx6Str(1024); got != "(.i6 .q1 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("idx6Str(1024) = %q", got)
	}

	// Build a synthetic core with 1,050 triples (> 1,024 QTree5 ceiling, <= 4,096 QTree6 ceiling).
	pts := []affPt{{a: 0, b: 1}, {a: 0, b: 2}, {a: 0, b: 3}}
	triples := make([]symTriple, 1050)
	for i := range triples {
		triples[i] = symTriple{i: 0, j: 0, k: 1}
	}
	ivs := []AffineInterval{
		{Color: 0, LoM: 0, LoB: 1, HiM: 1, HiB: 1},
		{Color: 1, LoM: 1, LoB: 2, HiM: 2, HiB: 2},
	}
	spec := LiftSpec{
		Family:    FamilySpec{Name: "qtree6_test", Colors: 3, A: 1, B: 1, D: 1, ShiftStep: 1},
		Slope:     2,
		Intercept: 3,
		MinShift:  1,
	}
	src := emitLRATInfiniteLean4(spec, "QTree6Test", "qtree6_test", ivs, pts, triples, "private theorem c1 (P : Nat → Prop) (hE : CoreEnv P) : False := hE.w0 (fun h => hE.w1 (by sorry))\n", 1, 1)

	for _, want := range []string{
		"inductive Idx6 where | i6 (a b c d e f : Q4)",
		"def QTree.get6",
		"private theorem QTree.all_get6",
		"def tripleTree : QTree (Nat × Nat × Nat) 6 :=",
		"tripleTree.get6",
		"QTree.all_get6",
	} {
		if !strings.Contains(src, want) {
			t.Fatalf("QTree 6 Lean 4 output missing %q", want)
		}
	}
	if strings.Contains(src, "Idx5") || strings.Contains(src, "QTree.get5") {
		t.Fatalf("QTree 6 output should not contain Idx5 or QTree.get5")
	}

	// If lean is installed, kernel-check the Idx6/QTree 6/all_get6 definitions standalone!
	if leanBin, err := exec.LookPath("lean"); err == nil {
		snippet := `
inductive Q4 where | q0 | q1 | q2 | q3 deriving DecidableEq
inductive Idx6 where | i6 (a b c d e f : Q4) deriving DecidableEq
inductive QTree (α : Type) : Nat → Type where
  | leaf (v : α) : QTree α 0
  | node {d : Nat} (t0 t1 t2 t3 : QTree α d) : QTree α (d + 1)
def QTree.get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (q : Q4) : QTree α d :=
  match t, q with
  | .node t0 _ _ _, .q0 => t0
  | .node _ t1 _ _, .q1 => t1
  | .node _ _ t2 _, .q2 => t2
  | .node _ _ _ t3, .q3 => t3
def QTree.get6 {α : Type} (t : QTree α 6) (i : Idx6) : α :=
  match i with
  | .i6 a b c d e f => match (((((t.get1 a).get1 b).get1 c).get1 d).get1 e).get1 f with | .leaf v => v
def QTree.all {α : Type} : {d : Nat} → QTree α d → (α → Bool) → Bool
  | 0, .leaf v, p => p v
  | _ + 1, .node t0 t1 t2 t3, p => t0.all p && t1.all p && t2.all p && t3.all p
private theorem QTree.all_get1 {α : Type} {d : Nat} (t : QTree α (d + 1)) (p : α → Bool) (q : Q4)
    (h : t.all p = true) : (t.get1 q).all p = true := by
  cases t
  simp only [QTree.all, Bool.and_eq_true] at h
  cases q <;> simp [QTree.get1, h]
private theorem QTree.all_get6 {α : Type} (t : QTree α 6) (p : α → Bool) (i : Idx6)
    (h : t.all p = true) : p (t.get6 i) = true := by
  rcases i with ⟨a, b, c, d, e, f⟩
  have h1 := QTree.all_get1 t p a h
  have h2 := QTree.all_get1 _ p b h1
  have h3 := QTree.all_get1 _ p c h2
  have h4 := QTree.all_get1 _ p d h3
  have h5 := QTree.all_get1 _ p e h4
  have h6 := QTree.all_get1 _ p f h5
  dsimp only [QTree.get6]
  cases hleaf : (((((t.get1 a).get1 b).get1 c).get1 d).get1 e).get1 f with
  | leaf v => rw [hleaf] at h6; exact h6
#print axioms QTree.all_get6
`
		tmp := filepath.Join(t.TempDir(), "qtree6_check.lean")
		if werr := os.WriteFile(tmp, []byte(snippet), 0o644); werr != nil {
			t.Fatalf("write lean snippet: %v", werr)
		}
		if out, rerr := RunLeanCheck(leanBin, tmp, ""); rerr != nil {
			t.Fatalf("Lean 4 rejected QTree 6 kernel definitions: %v\n%s", rerr, out)
		}
	}
}

func TestLRATQTree7And8Generation(t *testing.T) {
	if got := qtreeIdxStr(7, 0); got != "(.i7 .q0 .q0 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("qtreeIdxStr(7, 0) = %q", got)
	}
	if got := qtreeIdxStr(7, 16383); got != "(.i7 .q3 .q3 .q3 .q3 .q3 .q3 .q3)" {
		t.Fatalf("qtreeIdxStr(7, 16383) = %q", got)
	}
	if got := qtreeIdxStr(7, 4096); got != "(.i7 .q1 .q0 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("qtreeIdxStr(7, 4096) = %q", got)
	}
	if got := qtreeIdxStr(8, 0); got != "(.i8 .q0 .q0 .q0 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("qtreeIdxStr(8, 0) = %q", got)
	}
	if got := qtreeIdxStr(8, 65535); got != "(.i8 .q3 .q3 .q3 .q3 .q3 .q3 .q3 .q3)" {
		t.Fatalf("qtreeIdxStr(8, 65535) = %q", got)
	}
	if got := qtreeIdxStr(8, 16384); got != "(.i8 .q1 .q0 .q0 .q0 .q0 .q0 .q0 .q0)" {
		t.Fatalf("qtreeIdxStr(8, 16384) = %q", got)
	}

	if d, capN, err := qtreeDepthFor(65536); err != nil || d != 8 || capN != 65536 {
		t.Fatalf("qtreeDepthFor(65536) = (%d, %d, %v)", d, capN, err)
	}
	if _, _, err := qtreeDepthFor(65537); err == nil {
		t.Fatalf("expected error for 65537 triples")
	}

	pts := []affPt{{a: 0, b: 1}, {a: 0, b: 2}, {a: 0, b: 3}}
	ivs := []AffineInterval{
		{Color: 0, LoM: 0, LoB: 1, HiM: 1, HiB: 1},
		{Color: 1, LoM: 1, LoB: 2, HiM: 2, HiB: 2},
	}
	spec := LiftSpec{
		Family:    FamilySpec{Name: "qtree78_test", Colors: 3, A: 1, B: 1, D: 1, ShiftStep: 1},
		Slope:     2,
		Intercept: 3,
		MinShift:  1,
	}

	triples7 := make([]symTriple, 5000)
	for i := range triples7 {
		triples7[i] = symTriple{i: 0, j: 0, k: 1}
	}
	src7 := emitLRATInfiniteLean4(spec, "QTree7Test", "qtree7_test", ivs, pts, triples7, "private theorem c1 (P : Nat → Prop) (hE : CoreEnv P) : False := hE.w0 (fun h => hE.w1 (by sorry))\n", 1, 1)
	for _, want := range []string{
		"inductive Idx7 where | i7 (a b c d e f g : Q4)",
		"def QTree.get7",
		"private theorem QTree.all_get7",
		"def tripleTree : QTree (Nat × Nat × Nat) 7 :=",
		"tripleTree.get7",
		"QTree.all_get7",
	} {
		if !strings.Contains(src7, want) {
			t.Fatalf("QTree 7 output missing %q", want)
		}
	}

	triples8 := make([]symTriple, 17000)
	for i := range triples8 {
		triples8[i] = symTriple{i: 0, j: 0, k: 1}
	}
	src8 := emitLRATInfiniteLean4(spec, "QTree8Test", "qtree8_test", ivs, pts, triples8, "private theorem c1 (P : Nat → Prop) (hE : CoreEnv P) : False := hE.w0 (fun h => hE.w1 (by sorry))\n", 1, 1)
	for _, want := range []string{
		"inductive Idx8 where | i8 (a b c d e f g h : Q4)",
		"def QTree.get8",
		"private theorem QTree.all_get8",
		"def tripleTree : QTree (Nat × Nat × Nat) 8 :=",
		"tripleTree.get8",
		"QTree.all_get8",
	} {
		if !strings.Contains(src8, want) {
			t.Fatalf("QTree 8 output missing %q", want)
		}
	}

	if leanBin, err := exec.LookPath("lean"); err == nil {
		for _, tc := range []struct {
			depth int
			name  string
		}{
			{7, "qtree7_check.lean"},
			{8, "qtree8_check.lean"},
		} {
			snippet := emitQTreeDefs(tc.depth) + "\n#print axioms QTree.all_get" + string(rune('0'+tc.depth)) + "\n"
			tmp := filepath.Join(t.TempDir(), tc.name)
			if werr := os.WriteFile(tmp, []byte(snippet), 0o644); werr != nil {
				t.Fatalf("write %s: %v", tc.name, werr)
			}
			if out, rerr := RunLeanCheck(leanBin, tmp, ""); rerr != nil {
				t.Fatalf("Lean 4 rejected QTree %d kernel definitions: %v\n%s", tc.depth, rerr, out)
			}
		}
	}
}
