// Command valuation_coloring checks the hypothesis of the published
// valuation coloring for a*x + b*y = c*z.
//
// If a prime p makes v_p(a), v_p(b), and v_p(c) pairwise distinct modulo
// the number of colors, the coloring chi(n) = v_p(n) mod colors is the
// coloring in Chang, De Loera, and Wesley, Lemma 3.4. That lemma concludes
// that the ordinary Rado number is infinite. A finite scan is only a
// consistency check of the coloring on a bounded interval.
package main

import (
	"flag"
	"fmt"
	"os"
)

func main() {
	colors := flag.Int("colors", 3, "number of colors")
	a := flag.Int("a", 1, "coefficient of x")
	b := flag.Int("b", 2, "coefficient of y")
	c := flag.Int("c", 4, "coefficient of z")
	prime := flag.Int("prime", 2, "prime used by the valuation")
	limit := flag.Int("n", 4000, "finite scan limit")
	flag.Parse()
	if *colors < 2 || *a == 0 || *b == 0 || *c == 0 || *prime < 2 || *limit < 1 {
		fmt.Fprintln(os.Stderr, "usage: valuation_coloring --colors=3 --a=1 --b=2 --c=4 --prime=2 --n=4000")
		os.Exit(2)
	}
	va, vb, vc := vp(*a, *prime), vp(*b, *prime), vp(*c, *prime)
	if !pairwiseDistinctMod(va, vb, vc, *colors) {
		fmt.Fprintf(os.Stderr, "hypothesis failed: valuations %d %d %d are not pairwise distinct modulo %d\n", va, vb, vc, *colors)
		os.Exit(1)
	}
	hits := scan(*a, *b, *c, *colors, *prime, *limit)
	if hits != 0 {
		fmt.Fprintf(os.Stderr, "coloring failed: monochromatic_solutions=%d\n", hits)
		os.Exit(1)
	}
	fmt.Printf("VALID coloring n=%d equation=%d*x+%d*y=%d*z prime=%d colors=%d valuations=%d,%d,%d monochromatic_solutions=0\n",
		*limit, *a, *b, *c, *prime, *colors, va, vb, vc)
}

func scan(a, b, c, colors, prime, limit int) int {
	hits := 0
	for x := 1; x <= limit; x++ {
		for y := 1; y <= limit; y++ {
			sum := a*x + b*y
			if sum%c != 0 {
				continue
			}
			z := sum / c
			if z < 1 || z > limit {
				continue
			}
			if color(x, prime, colors) == color(y, prime, colors) && color(y, prime, colors) == color(z, prime, colors) {
				hits++
			}
		}
	}
	return hits
}

func color(n, prime, colors int) int { return vp(n, prime) % colors }

func vp(n, prime int) int {
	if n < 0 {
		n = -n
	}
	count := 0
	for n%prime == 0 {
		n /= prime
		count++
	}
	return count
}

func pairwiseDistinctMod(a, b, c, mod int) bool {
	return a%mod != b%mod && b%mod != c%mod && a%mod != c%mod
}
