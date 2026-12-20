package parser

import (
	"testing"

	"noether/internal/ast"
)

func TestParserPopulatesDocComments(t *testing.T) {
	src := `// File banner — separated by blank line, must NOT attach.

/// Spatial velocity dimension.
dimension Vel = L / T

// Kilometer unit.
pub unit km = 1000 * m

// General note above doc comment.
/// Complex state record.
pub type State = {
	psi: Complex[Rat],
	amp: Qty[Complex[Float], L*T^-1],
}

/// Euler line collinearity theorem.
/// Proved via Grobner basis cofactors.
theorem euler_line(u: Rat, v: Rat) requires v != 0 {
	u * 0 == 0
} by grobner

let helper = 42 // trailing comment must NOT attach to next decl
pub fn unattached(x: Int) -> Int { x }

/* Block doc for compute.
 * Supports multi-line text.
 */
fn compute(t: Tensor[Float]) -> Tensor[Float] { t }
`
	p := New("docs.noe", src)
	f := p.ParseFile()
	if p.bag.HasErrors() {
		t.Fatalf("unexpected parse errors:\n%s", p.bag.Render(map[string]string{"docs.noe": src}))
	}
	if len(p.Trivia()) == 0 {
		t.Fatalf("expected Parser.Trivia() to contain captured comments")
	}

	var gotDim, gotUnit, gotType, gotThm, gotUnatt, gotCompute string
	for _, item := range f.Items {
		switch d := item.(type) {
		case *ast.DimDecl:
			if d.Name == "Vel" {
				gotDim = d.Doc
			}
		case *ast.UnitDecl:
			if d.Name == "km" {
				gotUnit = d.Doc
			}
		case *ast.TypeDecl:
			if d.Name == "State" {
				gotType = d.Doc
			}
		case *ast.TheoremDecl:
			if d.Name == "euler_line" {
				gotThm = d.Doc
			}
		case *ast.FnDecl:
			if d.Name == "unattached" {
				gotUnatt = d.Doc
			}
			if d.Name == "compute" {
				gotCompute = d.Doc
			}
		}
	}

	checks := []struct {
		decl string
		got  string
		want string
	}{
		{"DimDecl(Vel)", gotDim, "Spatial velocity dimension."},
		{"UnitDecl(km)", gotUnit, "Kilometer unit."},
		{"TypeDecl(State)", gotType, "Complex state record."},
		{"TheoremDecl(euler_line)", gotThm, "Euler line collinearity theorem.\nProved via Grobner basis cofactors."},
		{"FnDecl(unattached)", gotUnatt, ""},
		{"FnDecl(compute)", gotCompute, "Block doc for compute.\nSupports multi-line text."},
	}
	for _, c := range checks {
		if c.got != c.want {
			t.Errorf("%s.Doc:\n got: %q\nwant: %q", c.decl, c.got, c.want)
		}
	}
}

func TestV2DemoSyntaxParsesCleanly(t *testing.T) {
	src := `
module v2.syntax_check

type Wave = {
	psi: List[Complex[Rat]],
	energy: Qty[Complex[Float], M*L^2*T^-2],
	grid: Tensor[Float, 1],
}

fn demo(xs: List[Int]) -> List[Int] {
	let ys = par_map(xs, |x| x * 2, 4)
	let total = par_reduce(ys, 0, |a, b| a + b)
	let g = rev_grad(|v| v[0]^2 + v[1]^2, [1.0, 2.0])
	let z = foo::[Complex[Rat], L*T^-1](total, g)
	let m = #{
		order: "grevlex",
		mode: "k_induction",
		scheme: "rk4",
		init: "taylor_green",
		k: 1,
	}
	let p1 = prove (z == z) by grobner
	let p2 = prove (total >= 0) by nullstellensatz
	let p3 = prove (m.k == 1) by smt
	ys
}
`
	f := mustParseFile(t, src)
	if len(f.Items) < 3 {
		t.Fatalf("expected module + type + fn items, got %d", len(f.Items))
	}
}
