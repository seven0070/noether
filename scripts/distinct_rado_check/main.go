// Command distinct_rado_check rechecks the 3-color distinct-variable family
// x + 2y = kz without calling the Noether SAT encoder or solver.
//
// It decodes stored one-hot models, enumerates pairwise-distinct solutions,
// rebuilds the DIMACS encoding from the mathematical definition, checks the
// interval coloring of {1..785} for k = 8, and checks that every odd integer
// from 417 through 783 can be recolored independently.
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

type witnessCase struct {
	K     int
	N     int
	Model string
	CNF   string
}

var finiteWitnesses = []witnessCase{
	{1, 57, "family-3color-x-2y-1z_n57.model.json", "family-3color-x-2y-1z_n57.cnf"},
	{2, 23, "family-3color-x-2y-2z_n23.model.json", "family-3color-x-2y-2z_n23.cnf"},
	{3, 28, "family-3color-x-2y-3z_n28.model.json", "family-3color-x-2y-3z_n28.cnf"},
	{5, 84, "family-3color-x-2y-5z_n84.model.json", "family-3color-x-2y-5z_n84.cnf"},
	{6, 87, "family-3color-x-2y-6z_n87.model.json", "family-3color-x-2y-6z_n87.cnf"},
	{7, 182, "family-3color-x-2y-7z_n182.model.json", "family-3color-x-2y-7z_n182.cnf"},
	{8, 785, "family-3color-x-2y-8z_n785.model.json", "family-3color-x-2y-8z_n785.cnf"},
}

var unsatCases = []witnessCase{
	{1, 58, "", "family-3color-x-2y-1z_n58.cnf"},
	{2, 24, "", "family-3color-x-2y-2z_n24.cnf"},
	{3, 29, "", "family-3color-x-2y-3z_n29.cnf"},
	{5, 85, "", "family-3color-x-2y-5z_n85.cnf"},
	{6, 88, "", "family-3color-x-2y-6z_n88.cnf"},
	{7, 183, "", "family-3color-x-2y-7z_n183.cnf"},
	{8, 786, "", "family-3color-x-2y-8z_n786.cnf"},
}

func main() {
	root := flag.String("root", ".", "repository root")
	selfTest := flag.Bool("self-test", false, "also confirm that altered evidence is rejected")
	flag.Parse()

	proofDir := filepath.Join(*root, "discoveries", "autonomous", "proofs")
	if err := checkCampaign(proofDir); err != nil {
		fmt.Fprintf(os.Stderr, "FAIL: %v\n", err)
		os.Exit(1)
	}
	if err := checkStructure(proofDir); err != nil {
		fmt.Fprintf(os.Stderr, "FAIL: %v\n", err)
		os.Exit(1)
	}
	if *selfTest {
		if err := runSelfTest(proofDir); err != nil {
			fmt.Fprintf(os.Stderr, "FAIL: %v\n", err)
			os.Exit(1)
		}
	}
	fmt.Println("PASS: independent distinct-variable checks")
	fmt.Println("Levels 3, 4, and 5 remain open: novelty is unconfirmed.")
}

func checkCampaign(proofDir string) error {
	for _, item := range finiteWitnesses {
		color, err := decodeModel(filepath.Join(proofDir, item.Model), item.N, 3)
		if err != nil {
			return fmt.Errorf("k=%d witness: %w", item.K, err)
		}
		solutions := distinctSolutions(item.N, item.K)
		violations := monochromatic(color, solutions)
		if violations != 0 {
			return fmt.Errorf("k=%d stored witness has %d monochromatic distinct solutions", item.K, violations)
		}
		if err := compareEncoding(filepath.Join(proofDir, item.CNF), item.N, item.K, 3); err != nil {
			return fmt.Errorf("k=%d SAT encoding: %w", item.K, err)
		}
		fmt.Printf("witness k=%d n=%d distinct_solutions=%d monochromatic=0 runs=%d\n",
			item.K, item.N, len(solutions), runCount(color))
	}
	for _, item := range unsatCases {
		if err := compareEncoding(filepath.Join(proofDir, item.CNF), item.N, item.K, 3); err != nil {
			return fmt.Errorf("k=%d UNSAT encoding: %w", item.K, err)
		}
		fmt.Printf("encoding k=%d n=%d matches independent reconstruction\n", item.K, item.N)
	}
	return nil
}

func checkStructure(proofDir string) error {
	color := intervalColoring()
	ordinary := ordinaryMono(color, 785, 8)
	want := [][3]int{{2, 7, 2}, {12, 2, 2}, {40, 40, 15}, {784, 784, 294}}
	if !sameTriples(ordinary, want) {
		return fmt.Errorf("interval coloring ordinary monochromatic solutions = %v, want %v", ordinary, want)
	}
	solutions := distinctSolutions(785, 8)
	if got := monochromatic(color, solutions); got != 0 {
		return fmt.Errorf("interval coloring has %d monochromatic distinct solutions", got)
	}
	free := freeOdds()
	if len(free) != 184 {
		return fmt.Errorf("free set size %d, want 184", len(free))
	}
	if err := checkFreeSolutions(solutions, free); err != nil {
		return err
	}
	for _, t := range sortedKeys(free) {
		flipped := append([]int(nil), color...)
		flipped[t] = 0
		if monochromatic(flipped, solutions) != 0 {
			return fmt.Errorf("recoloring free integer %d red created a distinct violation", t)
		}
	}
	allRed := append([]int(nil), color...)
	for _, t := range sortedKeys(free) {
		allRed[t] = 0
	}
	if monochromatic(allRed, solutions) != 0 {
		return fmt.Errorf("recoloring every free integer red created a distinct violation")
	}
	broken := append([]int(nil), color...)
	broken[415] = 0
	if monochromatic(broken, solutions) == 0 {
		return fmt.Errorf("recoloring 415 red was expected to create a violation")
	}
	storedMismatch, err := storedWitnessMismatch(proofDir)
	if err != nil {
		return err
	}
	fmt.Printf("interval n=785 distinct_solutions=%d monochromatic=0 ordinary_mono=%d free_odds=%d stored_witness_mismatch=%d\n",
		len(solutions), len(ordinary), len(free), storedMismatch)
	return nil
}

func storedWitnessMismatch(proofDir string) (int, error) {
	color, err := decodeModel(filepath.Join(proofDir, "family-3color-x-2y-8z_n785.model.json"), 785, 3)
	if err != nil {
		return 0, err
	}
	interval := intervalColoring()
	best := 785
	for _, perm := range permutations3() {
		mismatch := 0
		for i := 1; i <= 785; i++ {
			if perm[color[i]] != interval[i] {
				mismatch++
			}
		}
		if mismatch < best {
			best = mismatch
		}
	}
	if best == 0 {
		return 0, fmt.Errorf("stored k=8 witness matched the interval coloring; the two constructions must stay distinct")
	}
	return best, nil
}

func runSelfTest(proofDir string) error {
	broken := intervalColoring()
	broken[15] = 0
	if monochromatic(broken, distinctSolutions(785, 8)) == 0 {
		return fmt.Errorf("self-test: recoloring 15 red did not create a violation")
	}
	path := filepath.Join(proofDir, "family-3color-x-2y-2z_n24.cnf")
	clauses, vars, err := readDIMACS(path)
	if err != nil {
		return err
	}
	if vars != 72 || len(clauses) == 0 {
		return fmt.Errorf("self-test: unexpected CNF shape")
	}
	clauses = clauses[1:]
	want := reconstructedClauses(24, 2, 3)
	if clauseSetsEqual(clauses, want) {
		return fmt.Errorf("self-test: dropping a clause still matched the independent encoding")
	}
	fmt.Println("self-test ok: altered coloring and altered CNF are rejected")
	return nil
}

func decodeModel(path string, n, colors int) ([]int, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var payload struct {
		Model []bool `json:"model"`
	}
	if err := json.Unmarshal(raw, &payload); err != nil {
		return nil, err
	}
	if len(payload.Model) != n*colors {
		return nil, fmt.Errorf("model length %d, want %d", len(payload.Model), n*colors)
	}
	color := make([]int, n+1)
	for i := 0; i < n; i++ {
		chosen := -1
		for c := 0; c < colors; c++ {
			if !payload.Model[i*colors+c] {
				continue
			}
			if chosen >= 0 {
				return nil, fmt.Errorf("integer %d has more than one color", i+1)
			}
			chosen = c
		}
		if chosen < 0 {
			return nil, fmt.Errorf("integer %d has no color", i+1)
		}
		color[i+1] = chosen
	}
	return color, nil
}

func distinctSolutions(n, k int) [][3]int {
	var out [][3]int
	for x := 1; x <= n; x++ {
		for y := 1; y <= n; y++ {
			sum := x + 2*y
			if sum%k != 0 {
				continue
			}
			z := sum / k
			if z < 1 || z > n || x == y || x == z || y == z {
				continue
			}
			out = append(out, [3]int{x, y, z})
		}
	}
	return out
}

func monochromatic(color []int, solutions [][3]int) int {
	hits := 0
	for _, sol := range solutions {
		if color[sol[0]] == color[sol[1]] && color[sol[1]] == color[sol[2]] {
			hits++
		}
	}
	return hits
}

func checkFreeSolutions(solutions [][3]int, free map[int]bool) error {
	usingFree := 0
	for _, sol := range solutions {
		x, y, z := sol[0], sol[1], sol[2]
		freeCount := 0
		if free[x] {
			freeCount++
		}
		if free[y] {
			freeCount++
		}
		if free[z] {
			freeCount++
		}
		if freeCount == 0 {
			continue
		}
		usingFree++
		if freeCount >= 2 {
			return fmt.Errorf("distinct solution (%d,%d,%d) uses two free integers", x, y, z)
		}
		if free[x] || free[z] {
			return fmt.Errorf("distinct solution (%d,%d,%d) uses a free integer as x or z", x, y, z)
		}
		if !free[y] || z < 105 || z > 293 {
			return fmt.Errorf("free y=%d does not force z into [105,293]", y)
		}
		// Green free y cannot meet a green z in [105,293].
		// Red free y can meet a red z only in [105,109], and then x is even and at most 38.
		if z <= 109 {
			if x < 1 || x > 38 || x%2 != 0 {
				return fmt.Errorf("red completion (%d,%d,%d) left the even range [2,38]", x, y, z)
			}
		}
	}
	if usingFree == 0 {
		return fmt.Errorf("expected some distinct solutions to use a free odd integer")
	}
	return nil
}

func ordinaryMono(color []int, n, k int) [][3]int {
	var out [][3]int
	for x := 1; x <= n; x++ {
		for y := 1; y <= n; y++ {
			sum := x + 2*y
			if sum%k != 0 {
				continue
			}
			z := sum / k
			if z < 1 || z > n {
				continue
			}
			if color[x] == color[y] && color[y] == color[z] {
				out = append(out, [3]int{x, y, z})
			}
		}
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i][0] != out[j][0] {
			return out[i][0] < out[j][0]
		}
		if out[i][1] != out[j][1] {
			return out[i][1] < out[j][1]
		}
		return out[i][2] < out[j][2]
	})
	return out
}

func intervalColoring() []int {
	color := make([]int, 786)
	paint := func(lo, hi, c int) {
		for i := lo; i <= hi; i++ {
			color[i] = c
		}
	}
	paint(1, 1, 0)
	paint(3, 5, 0)
	paint(41, 109, 0)
	paint(785, 785, 0)
	paint(2, 2, 1)
	paint(6, 14, 1)
	paint(110, 293, 1)
	paint(15, 40, 2)
	paint(294, 784, 2)
	return color
}

func freeOdds() map[int]bool {
	free := make(map[int]bool)
	for t := 417; t <= 783; t += 2 {
		free[t] = true
	}
	return free
}

func compareEncoding(path string, n, k, colors int) error {
	clauses, vars, err := readDIMACS(path)
	if err != nil {
		return err
	}
	if vars != n*colors {
		return fmt.Errorf("variable count %d, want %d", vars, n*colors)
	}
	want := uniqueClauses(reconstructedClauses(n, k, colors))
	if len(clauses) != len(uniqueClauses(clauses)) {
		return fmt.Errorf("stored CNF repeats a clause")
	}
	if !clauseSetsEqual(clauses, want) {
		return fmt.Errorf("stored clauses do not match the independent encoding")
	}
	return nil
}

func uniqueClauses(clauses [][]int) [][]int {
	seen := make(map[string]bool, len(clauses))
	var out [][]int
	for _, key := range normalizedClauses(clauses) {
		if seen[key] {
			continue
		}
		seen[key] = true
		fields := strings.Fields(key)
		clause := make([]int, len(fields))
		for i, field := range fields {
			lit, err := strconv.Atoi(field)
			if err != nil {
				return nil
			}
			clause[i] = lit
		}
		out = append(out, clause)
	}
	return out
}

func reconstructedClauses(n, k, colors int) [][]int {
	var clauses [][]int
	variable := func(i, c int) int { return (i-1)*colors + c + 1 }
	for i := 1; i <= n; i++ {
		atLeast := make([]int, colors)
		for c := 0; c < colors; c++ {
			atLeast[c] = variable(i, c)
		}
		clauses = append(clauses, atLeast)
		for c := 0; c < colors; c++ {
			for d := c + 1; d < colors; d++ {
				clauses = append(clauses, []int{-variable(i, c), -variable(i, d)})
			}
		}
	}
	for _, sol := range distinctSolutions(n, k) {
		for c := 0; c < colors; c++ {
			clauses = append(clauses, []int{-variable(sol[0], c), -variable(sol[1], c), -variable(sol[2], c)})
		}
	}
	return clauses
}

func readDIMACS(path string) ([][]int, int, error) {
	file, err := os.Open(path)
	if err != nil {
		return nil, 0, err
	}
	defer file.Close()
	scanner := bufio.NewScanner(file)
	scanner.Buffer(make([]byte, 0, 64*1024), 1024*1024)
	vars := 0
	var clauses [][]int
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "c") {
			continue
		}
		if strings.HasPrefix(line, "p ") {
			fields := strings.Fields(line)
			if len(fields) != 4 || fields[1] != "cnf" {
				return nil, 0, fmt.Errorf("bad problem line %q", line)
			}
			parsed, err := strconv.Atoi(fields[2])
			if err != nil {
				return nil, 0, err
			}
			vars = parsed
			continue
		}
		fields := strings.Fields(line)
		if len(fields) == 0 || fields[len(fields)-1] != "0" {
			return nil, 0, fmt.Errorf("bad clause line %q", line)
		}
		clause := make([]int, 0, len(fields)-1)
		for _, field := range fields[:len(fields)-1] {
			lit, err := strconv.Atoi(field)
			if err != nil {
				return nil, 0, err
			}
			clause = append(clause, lit)
		}
		clauses = append(clauses, clause)
	}
	if err := scanner.Err(); err != nil {
		return nil, 0, err
	}
	return clauses, vars, nil
}

func clauseSetsEqual(got, want [][]int) bool {
	if len(got) != len(want) {
		return false
	}
	left := normalizedClauses(got)
	right := normalizedClauses(want)
	for i := range left {
		if left[i] != right[i] {
			return false
		}
	}
	return true
}

func normalizedClauses(clauses [][]int) []string {
	out := make([]string, len(clauses))
	for i, clause := range clauses {
		copied := append([]int(nil), clause...)
		sort.Ints(copied)
		parts := make([]string, len(copied))
		for j, lit := range copied {
			parts[j] = strconv.Itoa(lit)
		}
		out[i] = strings.Join(parts, " ")
	}
	sort.Strings(out)
	return out
}

func runCount(color []int) int {
	runs := 1
	for i := 2; i < len(color); i++ {
		if color[i] != color[i-1] {
			runs++
		}
	}
	return runs
}

func sameTriples(got, want [][3]int) bool {
	if len(got) != len(want) {
		return false
	}
	sortedWant := append([][3]int(nil), want...)
	sort.Slice(sortedWant, func(i, j int) bool {
		if sortedWant[i][0] != sortedWant[j][0] {
			return sortedWant[i][0] < sortedWant[j][0]
		}
		if sortedWant[i][1] != sortedWant[j][1] {
			return sortedWant[i][1] < sortedWant[j][1]
		}
		return sortedWant[i][2] < sortedWant[j][2]
	})
	for i := range got {
		if got[i] != sortedWant[i] {
			return false
		}
	}
	return true
}

func sortedKeys(set map[int]bool) []int {
	keys := make([]int, 0, len(set))
	for key := range set {
		keys = append(keys, key)
	}
	sort.Ints(keys)
	return keys
}

func permutations3() [][3]int {
	return [][3]int{
		{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0},
	}
}
