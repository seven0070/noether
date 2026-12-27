package vade

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoadBenchmarkCasesFromFileJSONArray(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "suite.json")
	content := `
[
  {
    "name": "thm_true_expected",
    "category": "  number_theory  ",
    "statement": "∀ n : Nat, n + 0 = n",
    "expected": true
  },
  {
    "name": "trap_false_expected",
    "category": "false_traps",
    "statement": "∀ n : Nat, n + 1 = n",
    "expected": false
  },
  {
    "name": "trap_expect_refuted",
    "domain": "algebra",
    "category": "ignored_category",
    "statement": "∀ a b : Nat, a + b = a * b",
    "expect_refuted": true
  },
  {
    "name": "thm_default_domain",
    "statement": "∀ a : Nat, a = a"
  }
]
`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write json: %v", err)
	}

	cases, err := LoadBenchmarkCasesFromFile(path)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile(%q) error = %v", path, err)
	}
	if len(cases) != 4 {
		t.Fatalf("len(cases) = %d, want 4", len(cases))
	}

	if cases[0].Conjecture.Name != "thm_true_expected" || cases[0].Conjecture.Domain != "number_theory" || cases[0].ExpectRefuted {
		t.Fatalf("case[0] = %+v, want domain=number_theory expect_refuted=false", cases[0])
	}
	if cases[1].Conjecture.Name != "trap_false_expected" || cases[1].Conjecture.Domain != "false_traps" || !cases[1].ExpectRefuted {
		t.Fatalf("case[1] = %+v, want domain=false_traps expect_refuted=true", cases[1])
	}
	if cases[2].Conjecture.Name != "trap_expect_refuted" || cases[2].Conjecture.Domain != "algebra" || !cases[2].ExpectRefuted {
		t.Fatalf("case[2] = %+v, want domain=algebra expect_refuted=true", cases[2])
	}
	if cases[3].Conjecture.Name != "thm_default_domain" || cases[3].Conjecture.Domain != "external" || cases[3].ExpectRefuted {
		t.Fatalf("case[3] = %+v, want domain=external expect_refuted=false", cases[3])
	}
}

func TestLoadBenchmarkCasesFromFileJSONL(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "suite.jsonl")
	// Include UTF-8 BOM, blank lines, nested conjecture format, and both expected/expect_refuted.
	content := "\xef\xbb\xbf\n" +
		`{"name":"jsonl_one","category":"int","statement":"∀ a : Int, a + 0 = a","expected":true}` + "\n\n" +
		`{"name":"jsonl_two","statement":"∀ n : Nat, n = 0","expected":false}` + "\n" +
		`{"conjecture":{"name":"jsonl_nested","statement":"∀ n : Nat, n < n","domain":"order"},"expect_refuted":true}` + "\n"
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write jsonl: %v", err)
	}

	cases, err := LoadBenchmarkCasesFromFile(path)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile(%q) error = %v", path, err)
	}
	if len(cases) != 3 {
		t.Fatalf("len(cases) = %d, want 3", len(cases))
	}
	if cases[0].Conjecture.Domain != "int" || cases[0].ExpectRefuted {
		t.Fatalf("case[0] = %+v", cases[0])
	}
	if cases[1].Conjecture.Domain != "external" || !cases[1].ExpectRefuted {
		t.Fatalf("case[1] = %+v", cases[1])
	}
	if cases[2].Conjecture.Name != "jsonl_nested" || cases[2].Conjecture.Domain != "order" || !cases[2].ExpectRefuted {
		t.Fatalf("case[2] = %+v", cases[2])
	}
}

func TestLoadBenchmarkCasesFromFileErrors(t *testing.T) {
	dir := t.TempDir()

	tests := []struct {
		name      string
		filename  string
		content   string
		skipWrite bool
		wantSub   string
	}{
		{
			name:      "missing file",
			filename:  "does_not_exist.json",
			skipWrite: true,
			wantSub:   "read benchmark file",
		},
		{
			name:     "empty file",
			filename: "empty.json",
			content:  "   \n\t  ",
			wantSub:  "is empty",
		},
		{
			name:     "empty array",
			filename: "empty_arr.json",
			content:  "[]",
			wantSub:  "contains no benchmark cases",
		},
		{
			name:     "invalid start byte",
			filename: "bad_start.json",
			content:  "123",
			wantSub:  "expected JSON array",
		},
		{
			name:     "malformed json array",
			filename: "bad_arr.json",
			content:  `[{"name":"a","statement":"x"}`,
			wantSub:  "invalid JSON array",
		},
		{
			name:     "non-object array entry",
			filename: "null_elem.json",
			content:  `[null]`,
			wantSub:  "expected JSON object",
		},
		{
			name:     "malformed jsonl line",
			filename: "bad_jsonl.jsonl",
			content:  "{\"name\":\"ok\",\"statement\":\"∀ n : Nat, n = n\"}\n{\"name\":\"bad\"",
			wantSub:  "line 2 invalid JSON",
		},
		{
			name:     "missing name",
			filename: "no_name.json",
			content:  `[{"name":"  ","statement":"∀ n : Nat, n = n"}]`,
			wantSub:  `missing required field "name"`,
		},
		{
			name:     "missing statement",
			filename: "no_stmt.jsonl",
			content:  `{"name":"missing_stmt","statement":"   "}`,
			wantSub:  `missing required field "statement"`,
		},
		{
			name:     "duplicate name in array",
			filename: "dup.json",
			content:  `[{"name":"dup_case","statement":"∀ n : Nat, n = n"},{"name":"dup_case","statement":"∀ n : Nat, n + 0 = n"}]`,
			wantSub:  `duplicate benchmark name "dup_case"`,
		},
		{
			name:     "duplicate name in jsonl",
			filename: "dup.jsonl",
			content:  "{\"name\":\"dup_j\",\"statement\":\"∀ n : Nat, n = n\"}\n{\"name\":\"dup_j\",\"statement\":\"∀ n : Nat, n = n\"}\n",
			wantSub:  `duplicate benchmark name "dup_j"`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			path := filepath.Join(dir, tc.filename)
			if !tc.skipWrite {
				if err := os.WriteFile(path, []byte(tc.content), 0o644); err != nil {
					t.Fatalf("write %s: %v", path, err)
				}
			}
			_, err := LoadBenchmarkCasesFromFile(path)
			if err == nil {
				t.Fatalf("expected error containing %q, got nil", tc.wantSub)
			}
			if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("error = %q, want substring %q", err.Error(), tc.wantSub)
			}
		})
	}

	if _, err := LoadBenchmarkCasesFromFile("   "); err == nil {
		t.Fatal("expected error for empty path")
	}
}

func TestLoadBenchmarkCasesFromFileMultilineStatements(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "multiline.json")
	content := `[
  {
    "name": "wrapped_prop",
    "category": "graph_theory",
    "statement": "∀ (a b : Nat),\n  a ≤ 1 →\n  a + b ≤ 2",
    "expected": true
  },
  {
    "name": "single_let_rec",
    "category": "recurrences",
    "statement": "let rec f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n + 1\n∀ (n : Nat), f n = n",
    "expected": true
  },
  {
    "name": "chained_let_rec",
    "category": "discovery_seed",
    "statement": "  let rec a : Nat → Nat\n    | 0 => 0\n    | n + 1 => a n + 1\n  let rec b : Nat → Nat\n    | 0 => 0\n    | n + 1 => b n + a n\n  ∀ (n : Nat), b n ≤ n * n",
    "expected": true
  }
]`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write multiline json: %v", err)
	}

	cases, err := LoadBenchmarkCasesFromFile(path)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile(%q) error = %v", path, err)
	}
	if len(cases) != 3 {
		t.Fatalf("len(cases) = %d, want 3", len(cases))
	}

	want0 := "∀ (a b : Nat), a ≤ 1 → a + b ≤ 2"
	if cases[0].Conjecture.Statement != want0 {
		t.Fatalf("case[0] = %q, want %q", cases[0].Conjecture.Statement, want0)
	}
	want1 := "let rec f : Nat → Nat | 0 => 0 | n + 1 => f n + 1; ∀ (n : Nat), f n = n"
	if cases[1].Conjecture.Statement != want1 {
		t.Fatalf("case[1] = %q, want %q", cases[1].Conjecture.Statement, want1)
	}
	want2 := "let rec a : Nat → Nat | 0 => 0 | n + 1 => a n + 1; let rec b : Nat → Nat | 0 => 0 | n + 1 => b n + a n; ∀ (n : Nat), b n ≤ n * n"
	if cases[2].Conjecture.Statement != want2 {
		t.Fatalf("case[2] = %q, want %q", cases[2].Conjecture.Statement, want2)
	}
	for _, c := range cases {
		if err := ValidateLeanStatement(c.Conjecture.Statement); err != nil {
			t.Fatalf("ValidateLeanStatement(%q) failed: %v", c.Conjecture.Name, err)
		}
	}
}

func TestLoadBenchmarkCasesFromFileMultilineLetBindings(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "multiline_let.json")
	content := `[
  {
    "name": "chained_let",
    "category": "algebra",
    "statement": "∀ (a b : Int),\n  let s := a + b\n  let d := a - b\n  s * s - d * d = 4 * a * b",
    "expected": true
  },
  {
    "name": "wrapped_let_lambda",
    "category": "algebra",
    "statement": "∀ (a b c d : Int),\n  let f := fun x y : Int =>\n    x * y + 1\n  let p := f a b\n  p = a * b + 1",
    "expected": true
  },
  {
    "name": "multi_let_same_line",
    "category": "algebra",
    "statement": "∀ (a b : Int),\n  let s := a + b; let p := a * b\n  s = b + a ∧\n  p = b * a",
    "expected": true
  },
  {
    "name": "let_then_in",
    "category": "algebra",
    "statement": "∀ (a : Int),\n  let x := a + 1\n  in x > a",
    "expected": true
  },
  {
    "name": "let_rec_then_let",
    "category": "lists",
    "statement": "let rec f : Nat → Nat\n  | 0 => 0\n  | n + 1 => f n + 1\n∀ (n : Nat),\n  let y := f n\n  y = n",
    "expected": true
  }
]`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write multiline_let json: %v", err)
	}
	cases, err := LoadBenchmarkCasesFromFile(path)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile(%q) error = %v", path, err)
	}
	wants := []string{
		"∀ (a b : Int), let s := a + b; let d := a - b; s * s - d * d = 4 * a * b",
		"∀ (a b c d : Int), let f := fun x y : Int => x * y + 1; let p := f a b; p = a * b + 1",
		"∀ (a b : Int), let s := a + b; let p := a * b; s = b + a ∧ p = b * a",
		"∀ (a : Int), let x := a + 1 in x > a",
		"let rec f : Nat → Nat | 0 => 0 | n + 1 => f n + 1; ∀ (n : Nat), let y := f n; y = n",
	}
	if len(cases) != len(wants) {
		t.Fatalf("len(cases) = %d, want %d", len(cases), len(wants))
	}
	for i, w := range wants {
		if cases[i].Conjecture.Statement != w {
			t.Errorf("case[%d] (%s):\n got: %q\nwant: %q", i, cases[i].Conjecture.Name, cases[i].Conjecture.Statement, w)
		}
		if err := ValidateLeanStatement(cases[i].Conjecture.Statement); err != nil {
			t.Errorf("ValidateLeanStatement(%q) failed: %v", cases[i].Conjecture.Name, err)
		}
	}
}

func TestLoadBenchmarkCasesFromFileNestedLetAndLayoutPreservation(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "nested_and_layout.json")
	content := `[
  {
    "name": "nested_let_in_fun",
    "category": "inequalities",
    "statement": "let g := fun (t : Int) =>\n  let a := if 0 ≤ t then t else -t\n  if a ≤ 1 then t * t else 2 * a - 1\n∀ (x y : Int), g x ≤ g y ∨ g y ≤ g x",
    "expected": true
  },
  {
    "name": "nested_let_in_let_rec_and_parens",
    "category": "compositional",
    "statement": "let rec step : List Bool → Int × Int\n  | [] => (1, 2)\n  | b :: rest =>\n    let p := step rest\n    if b then (p.1 + p.2, p.2)\n    else (p.1, p.1 + p.2)\n(∀ (xs : List Bool),\n  let r := step xs\n  r.1 ≥ 1 ∧\n  r.2 ≥ 1)",
    "expected": true
  },
  {
    "name": "nested_let_in_else",
    "category": "number_theory",
    "statement": "let rec f : Nat → Nat → Nat\n  | 0, _ => 1\n  | k + 1, n =>\n    if n == 0 then 1\n    else\n      let h := f k (n / 2)\n      if n % 2 == 1 then h * 2 else h\n∀ (n : Nat), f 4 n ≥ 1",
    "expected": true
  },
  {
    "name": "nested_let_in_fun_and_paren_forall",
    "category": "algebra",
    "statement": "∀ (u v : Int),\n  let s := u * u + v * v\n  let r := fun (x y : Int) =>\n    let d := u * x + v * y\n    (x - d, y - s)\n  (∀ x y : Int,\n    let p := r x y\n    p.1 = p.1 ∧\n    p.2 = p.2)",
    "expected": true
  },
  {
    "name": "inductive_and_match_preserved",
    "category": "adt",
    "statement": "  inductive BinTree where\n    | leaf : Int → BinTree\n    | node : BinTree → BinTree → BinTree\n  let isLeaf := fun (t : BinTree) =>\n    match t with\n    | .leaf _ => true\n    | .node _ _ => false\n  ∀ (t : BinTree), isLeaf t = isLeaf t",
    "expected": true
  },
  {
    "name": "structure_preserved",
    "category": "algebra",
    "statement": "structure Pair2 where\n  a : Int\n  b : Int\n∀ (p : Pair2), p.a = p.a",
    "expected": true
  }
]`
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write nested_and_layout json: %v", err)
	}
	cases, err := LoadBenchmarkCasesFromFile(path)
	if err != nil {
		t.Fatalf("LoadBenchmarkCasesFromFile(%q) error = %v", path, err)
	}
	wants := []string{
		"let g := fun (t : Int) => (let a := if 0 ≤ t then t else -t; if a ≤ 1 then t * t else 2 * a - 1); ∀ (x y : Int), g x ≤ g y ∨ g y ≤ g x",
		"let rec step : List Bool → Int × Int | [] => (1, 2) | b :: rest => (let p := step rest; if b then (p.1 + p.2, p.2) else (p.1, p.1 + p.2)); (∀ (xs : List Bool), let r := step xs; r.1 ≥ 1 ∧ r.2 ≥ 1)",
		"let rec f : Nat → Nat → Nat | 0, _ => 1 | k + 1, n => if n == 0 then 1 else (let h := f k (n / 2); if n % 2 == 1 then h * 2 else h); ∀ (n : Nat), f 4 n ≥ 1",
		"∀ (u v : Int), let s := u * u + v * v; let r := fun (x y : Int) => (let d := u * x + v * y; (x - d, y - s)); (∀ x y : Int, let p := r x y; p.1 = p.1 ∧ p.2 = p.2)",
		"inductive BinTree where\n  | leaf : Int → BinTree\n  | node : BinTree → BinTree → BinTree\nlet isLeaf := fun (t : BinTree) =>\n  match t with\n  | .leaf _ => true\n  | .node _ _ => false\n∀ (t : BinTree), isLeaf t = isLeaf t",
		"structure Pair2 where\n  a : Int\n  b : Int\n∀ (p : Pair2), p.a = p.a",
	}
	if len(cases) != len(wants) {
		t.Fatalf("len(cases) = %d, want %d", len(cases), len(wants))
	}
	for i, w := range wants {
		if cases[i].Conjecture.Statement != w {
			t.Errorf("case[%d] (%s):\n got: %q\nwant: %q", i, cases[i].Conjecture.Name, cases[i].Conjecture.Statement, w)
		}
		if err := ValidateLeanStatement(cases[i].Conjecture.Statement); err != nil {
			t.Errorf("ValidateLeanStatement(%q) failed: %v", cases[i].Conjecture.Name, err)
		}
	}
}
