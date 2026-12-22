package main

import (
	"bufio"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

type batchEntry struct {
	ID        string  `json:"id"`
	Mode      string  `json:"mode"`
	Valid     bool    `json:"valid"`
	Status    string  `json:"status,omitempty"`
	Path      string  `json:"path,omitempty"`
	DIMACS    string  `json:"dimacs,omitempty"`
	DRAT      string  `json:"drat,omitempty"`
	Model     string  `json:"model,omitempty"`
	Digest    string  `json:"digest,omitempty"`
	RUPSteps  int     `json:"rup_steps,omitempty"`
	RATSteps  int     `json:"rat_steps,omitempty"`
	DelSteps  int     `json:"del_steps,omitempty"`
	ElapsedMs float64 `json:"elapsed_ms"`
	Error     string  `json:"error,omitempty"`
}

type batchReport struct {
	Mode      string       `json:"mode"`
	Source    string       `json:"source"`
	Valid     bool         `json:"valid"`
	Total     int          `json:"total"`
	Passed    int          `json:"passed"`
	Failed    int          `json:"failed"`
	ElapsedMs float64      `json:"elapsed_ms"`
	Entries   []batchEntry `json:"entries"`
	Error     string       `json:"error,omitempty"`
}

type batchTask struct {
	id         string
	mode       string
	certPath   string
	dimacsPath string
	dratPath   string
	modelPath  string
	errMsg     string
}

func runBatch(source string, allowDanglingDelete bool) batchReport {
	start := time.Now()
	rep := batchReport{
		Mode:    "batch",
		Source:  source,
		Entries: []batchEntry{},
	}

	info, err := os.Stat(source)
	if err != nil {
		rep.Error = fmt.Sprintf("stat batch source %q: %v", source, err)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}

	var tasks []batchTask
	if info.IsDir() {
		tasks, err = discoverDirTasks(source)
	} else {
		tasks, err = readManifestTasks(source)
	}
	if err != nil {
		rep.Error = err.Error()
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}
	if len(tasks) == 0 {
		rep.Error = fmt.Sprintf("no verifiable artifacts found in %q", source)
		rep.ElapsedMs = elapsedMs(start)
		return rep
	}

	entries := make([]batchEntry, len(tasks))
	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if workers > len(tasks) {
		workers = len(tasks)
	}
	jobs := make(chan int, len(tasks))
	for i := range tasks {
		jobs <- i
	}
	close(jobs)

	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for idx := range jobs {
				t := tasks[idx]
				if t.errMsg != "" {
					entries[idx] = batchEntry{
						ID:     t.id,
						Mode:   t.mode,
						Valid:  false,
						Path:   t.certPath,
						DIMACS: t.dimacsPath,
						DRAT:   t.dratPath,
						Model:  t.modelPath,
						Error:  t.errMsg,
					}
					continue
				}
				var vr verifyReport
				switch t.mode {
				case "cert":
					vr = verifyCertFile(t.certPath)
				case "drat":
					vr = verifyDIMACSDRAT(t.dimacsPath, t.dratPath, allowDanglingDelete)
				case "model":
					vr = verifyDIMACSModel(t.dimacsPath, t.modelPath)
				default:
					vr = verifyReport{Mode: t.mode, Error: fmt.Sprintf("unknown batch task mode %q", t.mode)}
				}
				entries[idx] = batchEntry{
					ID:        t.id,
					Mode:      vr.Mode,
					Valid:     vr.Valid,
					Status:    vr.Status,
					Path:      vr.Path,
					DIMACS:    vr.DIMACS,
					DRAT:      vr.DRAT,
					Model:     vr.Model,
					Digest:    vr.Digest,
					RUPSteps:  vr.RUPSteps,
					RATSteps:  vr.RATSteps,
					DelSteps:  vr.DelSteps,
					ElapsedMs: vr.ElapsedMs,
					Error:     vr.Error,
				}
			}
		}()
	}
	wg.Wait()

	rep.Entries = entries
	rep.Total = len(entries)
	for _, entry := range entries {
		if entry.Valid {
			rep.Passed++
		} else {
			rep.Failed++
		}
	}

	rep.Valid = rep.Total > 0 && rep.Failed == 0
	rep.ElapsedMs = elapsedMs(start)
	return rep
}

func discoverDirTasks(dir string) ([]batchTask, error) {
	certs := []string{}
	cnfs := make(map[string]string)   // stem -> path
	drats := make(map[string]string)  // stem -> path
	models := make(map[string]string) // stem -> path

	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			return nil
		}
		switch {
		case strings.HasSuffix(path, ".cert.json"):
			certs = append(certs, path)
		case strings.HasSuffix(path, ".cnf"):
			cnfs[strings.TrimSuffix(path, ".cnf")] = path
		case strings.HasSuffix(path, ".drat"):
			drats[strings.TrimSuffix(path, ".drat")] = path
		case strings.HasSuffix(path, ".model.json"):
			models[strings.TrimSuffix(path, ".model.json")] = path
		}
		return nil
	})
	if err != nil {
		return nil, fmt.Errorf("walk batch directory %q: %w", dir, err)
	}

	var tasks []batchTask
	rel := func(p string) string {
		r, err := filepath.Rel(dir, p)
		if err != nil {
			return p
		}
		return filepath.ToSlash(r)
	}

	sort.Strings(certs)
	for _, p := range certs {
		tasks = append(tasks, batchTask{
			id:       rel(p),
			mode:     "cert",
			certPath: p,
		})
	}

	dratStems := sortedKeys(drats)
	for _, stem := range dratStems {
		dp := drats[stem]
		cp, ok := cnfs[stem]
		if !ok {
			tasks = append(tasks, batchTask{
				id:       rel(dp),
				mode:     "drat",
				dratPath: dp,
				errMsg:   fmt.Sprintf("missing matching DIMACS file %q", stem+".cnf"),
			})
			continue
		}
		tasks = append(tasks, batchTask{
			id:         rel(dp),
			mode:       "drat",
			dimacsPath: cp,
			dratPath:   dp,
		})
	}

	modelStems := sortedKeys(models)
	for _, stem := range modelStems {
		mp := models[stem]
		cp, ok := cnfs[stem]
		if !ok {
			tasks = append(tasks, batchTask{
				id:        rel(mp),
				mode:      "model",
				modelPath: mp,
				errMsg:    fmt.Sprintf("missing matching DIMACS file %q", stem+".cnf"),
			})
			continue
		}
		tasks = append(tasks, batchTask{
			id:         rel(mp),
			mode:       "model",
			dimacsPath: cp,
			modelPath:  mp,
		})
	}

	sort.Slice(tasks, func(i, j int) bool {
		return tasks[i].id < tasks[j].id
	})
	return tasks, nil
}

func readManifestTasks(path string) ([]batchTask, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, fmt.Errorf("open manifest %q: %w", path, err)
	}
	defer f.Close()

	baseDir := filepath.Dir(path)
	resolve := func(p string) string {
		if filepath.IsAbs(p) {
			return p
		}
		return filepath.Join(baseDir, p)
	}

	var tasks []batchTask
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := strings.TrimSpace(sc.Text())
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}

		// Handle a single existing file path (including paths containing spaces).
		single := resolve(line)
		if info, err := os.Stat(single); err == nil && !info.IsDir() {
			tasks = append(tasks, tasksForSinglePath(line, single)...)
			continue
		}

		fields := strings.Fields(line)
		switch len(fields) {
		case 1:
			p := resolve(fields[0])
			tasks = append(tasks, tasksForSinglePath(fields[0], p)...)
		case 2:
			a, b := resolve(fields[0]), resolve(fields[1])
			switch {
			case strings.HasSuffix(a, ".cnf") && strings.HasSuffix(b, ".drat"):
				tasks = append(tasks, batchTask{
					id:         fields[1],
					mode:       "drat",
					dimacsPath: a,
					dratPath:   b,
				})
			case strings.HasSuffix(a, ".cnf") && strings.HasSuffix(b, ".json"):
				tasks = append(tasks, batchTask{
					id:         fields[1],
					mode:       "model",
					dimacsPath: a,
					modelPath:  b,
				})
			default:
				tasks = append(tasks, batchTask{
					id:     fmt.Sprintf("line:%d", lineNo),
					mode:   "manifest",
					errMsg: fmt.Sprintf("invalid manifest pair %q (expected <.cnf> <.drat|.model.json>)", line),
				})
			}
		default:
			tasks = append(tasks, batchTask{
				id:     fmt.Sprintf("line:%d", lineNo),
				mode:   "manifest",
				errMsg: fmt.Sprintf("invalid manifest line %d: expected 1 or 2 paths, got %d", lineNo, len(fields)),
			})
		}
	}
	if err := sc.Err(); err != nil {
		return nil, fmt.Errorf("read manifest %q: %w", path, err)
	}
	return tasks, nil
}

func tasksForSinglePath(label, path string) []batchTask {
	switch {
	case strings.HasSuffix(path, ".drat"):
		cnf := strings.TrimSuffix(path, ".drat") + ".cnf"
		if _, err := os.Stat(cnf); err != nil {
			return []batchTask{{
				id:       label,
				mode:     "drat",
				dratPath: path,
				errMsg:   fmt.Sprintf("missing matching DIMACS file %q", cnf),
			}}
		}
		return []batchTask{{
			id:         label,
			mode:       "drat",
			dimacsPath: cnf,
			dratPath:   path,
		}}

	case strings.HasSuffix(path, ".model.json"):
		cnf := strings.TrimSuffix(path, ".model.json") + ".cnf"
		if _, err := os.Stat(cnf); err != nil {
			return []batchTask{{
				id:        label,
				mode:      "model",
				modelPath: path,
				errMsg:    fmt.Sprintf("missing matching DIMACS file %q", cnf),
			}}
		}
		return []batchTask{{
			id:         label,
			mode:       "model",
			dimacsPath: cnf,
			modelPath:  path,
		}}

	case strings.HasSuffix(path, ".cnf"):
		stem := strings.TrimSuffix(path, ".cnf")
		var out []batchTask
		if _, err := os.Stat(stem + ".drat"); err == nil {
			out = append(out, batchTask{
				id:         strings.TrimSuffix(label, ".cnf") + ".drat",
				mode:       "drat",
				dimacsPath: path,
				dratPath:   stem + ".drat",
			})
		}
		if _, err := os.Stat(stem + ".model.json"); err == nil {
			out = append(out, batchTask{
				id:         strings.TrimSuffix(label, ".cnf") + ".model.json",
				mode:       "model",
				dimacsPath: path,
				modelPath:  stem + ".model.json",
			})
		}
		if len(out) == 0 {
			return []batchTask{{
				id:         label,
				mode:       "cnf",
				dimacsPath: path,
				errMsg:     fmt.Sprintf("no matching .drat or .model.json found for %q", path),
			}}
		}
		return out

	default:
		return []batchTask{{
			id:       label,
			mode:     "cert",
			certPath: path,
		}}
	}
}

func sortedKeys(m map[string]string) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func printBatchReport(w io.Writer, rep batchReport) {
	if rep.Error != "" && rep.Total == 0 {
		fmt.Fprintf(w, "INVALID batch %s: %s\n", rep.Source, rep.Error)
		return
	}
	for _, e := range rep.Entries {
		if e.Valid {
			fmt.Fprintf(w, "PASS [%s] %s (status=%s %.2fms)\n", e.Mode, e.ID, e.Status, e.ElapsedMs)
		} else {
			fmt.Fprintf(w, "FAIL [%s] %s: %s\n", e.Mode, e.ID, e.Error)
		}
	}
	verdict := "VALID"
	if !rep.Valid {
		verdict = "INVALID"
	}
	fmt.Fprintf(w, "%s batch %s: total=%d passed=%d failed=%d (%.2fms)\n",
		verdict, rep.Source, rep.Total, rep.Passed, rep.Failed, rep.ElapsedMs)
}
