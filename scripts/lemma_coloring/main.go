// Command lemma_coloring checks the hypothesis of Chang, De Loera, and
// Wesley, Lemma 3.1 condition (ii), for the 3-color equation x + 2y = k z.
//
// For this equation the left coefficients are 1 and 2, so the hypothesis
// 1+2 <= sqrt(1*k) holds exactly when k >= 9. The lemma then gives the
// 3-coloring chi(n) = ceil(log_d n) mod 3 with d = 1/sqrt(k). A finite scan
// is only a consistency check. The infinite conclusion rests on the lemma.
package main

import (
	"flag"
	"fmt"
	"os"
)

func main() {
	k := flag.Int("k", 9, "coefficient of z in x + 2y = k z")
	limit := flag.Int("n", 4000, "finite scan limit")
	flag.Parse()
	if *k < 1 || *limit < 1 {
		fmt.Fprintln(os.Stderr, "usage: lemma_coloring --k=9 --n=4000")
		os.Exit(2)
	}
	if !hypothesis(*k) {
		fmt.Fprintf(os.Stderr, "hypothesis failed: 3 <= sqrt(%d) is false\n", *k)
		os.Exit(1)
	}
	hits, first := scan(*k, *limit)
	if hits != 0 {
		fmt.Fprintf(os.Stderr, "coloring failed: monochromatic_solutions=%d first=%v\n", hits, first)
		os.Exit(1)
	}
	fmt.Printf("VALID coloring n=%d equation=1*x+2*y=%d*z colors=3 hypothesis=3<=sqrt(%d) monochromatic_solutions=0\n",
		*limit, *k, *k)
}

func hypothesis(k int) bool {
	// 3 <= sqrt(k) for integer k is exactly k >= 9.
	return k >= 9
}

func color(n, k int) int {
	// d = k^(-1/2), so ceil(log_d n) = -floor(2*log_k n) = -floor(log_k(n^2)).
	target := int64(n) * int64(n)
	m := 0
	power := int64(1)
	kk := int64(k)
	for power*kk <= target {
		power *= kk
		m++
	}
	mod := (-m) % 3
	if mod < 0 {
		mod += 3
	}
	return mod
}

func scan(k, limit int) (int, [3]int) {
	colors := make([]int, limit+1)
	for n := 1; n <= limit; n++ {
		colors[n] = color(n, k)
	}
	hits := 0
	var first [3]int
	for x := 1; x <= limit; x++ {
		for y := 1; y <= limit; y++ {
			sum := x + 2*y
			if sum%k != 0 {
				continue
			}
			z := sum / k
			if z < 1 || z > limit {
				continue
			}
			if colors[x] == colors[y] && colors[y] == colors[z] {
				hits++
				if hits == 1 {
					first = [3]int{x, y, z}
				}
			}
		}
	}
	return hits, first
}
