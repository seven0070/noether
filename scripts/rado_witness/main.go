// Command rado_witness checks a Rado coloring witness without using the SAT solver.
//
// It reads a strict {"model":[...]} assignment, decodes the one-hot coloring
// v_{i,c} = (i-1)*colors + c, and reports whether any monochromatic solution of
// a*x + b*y + d = c*z exists in {1..n}. With --distinct, x, y, and z must be
// pairwise distinct.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
)

func main() {
	n := flag.Int("n", 0, "domain size")
	colors := flag.Int("colors", 3, "number of colors")
	a := flag.Int("a", 1, "coefficient a")
	b := flag.Int("b", 2, "coefficient b")
	c := flag.Int("c", 1, "coefficient c")
	d := flag.Int("d", 0, "offset d")
	distinct := flag.Bool("distinct", true, "require pairwise distinct x, y, z")
	modelPath := flag.String("model", "", "model JSON path")
	flag.Parse()
	if *n <= 0 || *colors <= 0 || *c == 0 || *modelPath == "" {
		fmt.Fprintln(os.Stderr, "usage: rado_witness --n=N --model=path [--colors=3] [--a=1] [--b=2] [--c=1] [--d=0] [--distinct=true]")
		os.Exit(2)
	}

	raw, err := os.ReadFile(*modelPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read model: %v\n", err)
		os.Exit(1)
	}
	var payload struct {
		Model []bool `json:"model"`
	}
	if err := json.Unmarshal(raw, &payload); err != nil {
		fmt.Fprintf(os.Stderr, "decode model: %v\n", err)
		os.Exit(1)
	}
	if len(payload.Model) != *n**colors {
		fmt.Fprintf(os.Stderr, "model length %d, want %d\n", len(payload.Model), *n**colors)
		os.Exit(1)
	}

	color := make([]int, *n)
	for i := 0; i < *n; i++ {
		chosen := -1
		for k := 0; k < *colors; k++ {
			if !payload.Model[i**colors+k] {
				continue
			}
			if chosen >= 0 {
				fmt.Fprintf(os.Stderr, "integer %d has more than one color\n", i+1)
				os.Exit(1)
			}
			chosen = k
		}
		if chosen < 0 {
			fmt.Fprintf(os.Stderr, "integer %d has no color\n", i+1)
			os.Exit(1)
		}
		color[i] = chosen
	}

	hits := 0
	var first [4]int
	for x := 1; x <= *n; x++ {
		for y := 1; y <= *n; y++ {
			sum := *a*x + *b*y + *d
			if sum%*c != 0 {
				continue
			}
			z := sum / *c
			if z < 1 || z > *n {
				continue
			}
			if *distinct && (x == y || x == z || y == z) {
				continue
			}
			if color[x-1] == color[y-1] && color[y-1] == color[z-1] {
				if hits == 0 {
					first = [4]int{x, y, z, color[x-1]}
				}
				hits++
			}
		}
	}
	if hits != 0 {
		fmt.Printf("INVALID witness n=%d monochromatic_solutions=%d first=(%d,%d,%d) color=%d\n", *n, hits, first[0], first[1], first[2], first[3])
		os.Exit(1)
	}
	fmt.Printf("VALID witness n=%d colors=%d equation=%d*x+%d*y+%d=%d*z distinct=%t monochromatic_solutions=0\n", *n, *colors, *a, *b, *d, *c, *distinct)
}
