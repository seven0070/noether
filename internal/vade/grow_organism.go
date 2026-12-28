package vade

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"html"
	"io/fs"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"
)

// GrowStateVersion is the serialized schema version compatible with grow.py.
const GrowStateVersion = 1

// WallFailureStreak is the number of consecutive failures on a tag that triggers
// autonomous metamorphosis into the next organism form.
const WallFailureStreak = 3

const (
	grLearningRate        = 0.08
	grSkillRate           = 0.1
	grGrownSkillThreshold = 0.3
	grTickStepBase        = 0.03
	grTickGrowthPoints    = 0.05
	grChronicleTail       = 30
)

// GrowForm defines one stage on Grow's metamorphosis ladder.
// Each form unlocks new organs and raises the ceiling on how strong a trait can grow.
type GrowForm struct {
	Level  int      `json:"level"`
	Name   string   `json:"name"`
	Organs []string `json:"organs"`
	Cap    float64  `json:"cap"`
}

// GrowForms is the exact 5-form metamorphosis ladder matching grow.py.
var GrowForms = []GrowForm{
	{Level: 1, Name: "Sprout", Organs: []string{"memory", "routes"}, Cap: 1.0},
	{Level: 2, Name: "Juvenile", Organs: []string{"memory", "routes", "planner"}, Cap: 1.5},
	{Level: 3, Name: "Adult", Organs: []string{"memory", "routes", "planner", "verifier"}, Cap: 2.25},
	{Level: 4, Name: "Apex", Organs: []string{"memory", "routes", "planner", "verifier", "inventor"}, Cap: 3.5},
	{Level: 5, Name: "Elder", Organs: []string{"memory", "routes", "planner", "verifier", "inventor", "teacher"}, Cap: 5.0},
}

var grSkipDirs = map[string]bool{
	".git":         true,
	".lake":        true,
	".grow":        true,
	"grown":        true,
	"node_modules": true,
	".venv":        true,
	".idea":        true,
	"__pycache__":  true,
	"bin":          true,
	"dist":         true,
	"target":       true,
	"discoveries":  true,
	"tools":        true,
}

var grTextExts = map[string]bool{
	".go":   true,
	".lean": true,
	".noe":  true,
	".py":   true,
	".md":   true,
	".json": true,
	".toml": true,
	".yml":  true,
	".yaml": true,
	".sh":   true,
	".txt":  true,
}

// GrowManifest matches subject.json / grow-subject.json declared at a subject root.
type GrowManifest struct {
	Name         string   `json:"name"`
	Kind         string   `json:"kind"`
	Stage        string   `json:"stage"`
	Capabilities []string `json:"capabilities"`
	Limits       []string `json:"limits"`
	TestCommand  string   `json:"test_command"`
}

// GrowFileInfo records metadata and content digest for one scanned file.
type GrowFileInfo struct {
	Path   string `json:"path"`
	Bytes  int64  `json:"bytes"`
	Lines  int    `json:"lines"`
	SHA256 string `json:"sha256"`
}

// GrowScan holds the full non-destructive scan of a subject directory.
type GrowScan struct {
	Root         string         `json:"root"`
	Name         string         `json:"name"`
	Kind         string         `json:"kind"`
	Capabilities []string       `json:"capabilities"`
	Limits       []string       `json:"limits"`
	TestCommand  string         `json:"test_command,omitempty"`
	Stage        string         `json:"stage"`
	StageScore   float64        `json:"stage_score"`
	Files        []GrowFileInfo `json:"files,omitempty"`
	FileCount    int            `json:"file_count"`
	TotalLines   int            `json:"total_lines"`
	Extensions   map[string]int `json:"extensions"`
	Functions    []string       `json:"functions"`
	Classes      []string       `json:"classes"`
	GoFuncs      int            `json:"go_funcs"`
	GoTypes      int            `json:"go_types"`
	LeanDecls    int            `json:"lean_decls"`
	PyDefs       int            `json:"py_defs"`
	HasTests     bool           `json:"has_tests"`
	HasReadme    bool           `json:"has_readme"`
	Gaps         []string       `json:"gaps"`
	Fingerprint  string         `json:"fingerprint"`
}

// GrowScanSummary is the compact scan summary stored inside GrowState.
type GrowScanSummary struct {
	Stage        string         `json:"stage"`
	StageScore   float64        `json:"stage_score"`
	FileCount    int            `json:"file_count"`
	TotalLines   int            `json:"total_lines"`
	Extensions   map[string]int `json:"extensions"`
	Capabilities []string       `json:"capabilities"`
	Limits       []string       `json:"limits"`
	Gaps         []string       `json:"gaps"`
	HasTests     bool           `json:"has_tests"`
	HasReadme    bool           `json:"has_readme"`
	Fingerprint  string         `json:"fingerprint"`
	TestCommand  string         `json:"test_command,omitempty"`
}

// GrowSkill tracks accumulated performance for one task/skill name.
type GrowSkill struct {
	Attempts  int     `json:"attempts"`
	Successes int     `json:"successes"`
	AvgScore  float64 `json:"avg_score"`
	Strength  float64 `json:"strength"`
}

// GrowInventedSkill mirrors grow.py's invented_skills entry schema.
type GrowInventedSkill struct {
	Code     string              `json:"code"`
	Keywords map[string][]string `json:"keywords"`
	Score    float64             `json:"score"`
}

// GrowExperience records one scored observation fed into the organism.
type GrowExperience struct {
	Task    string   `json:"task"`
	Score   float64  `json:"score"`
	Success bool     `json:"success"`
	Tags    []string `json:"tags"`
	At      float64  `json:"at"`
}

// GrowWall records a failure streak or ceiling wall event.
type GrowWall struct {
	Reason  string  `json:"reason"`
	At      float64 `json:"at"`
	Outcome string  `json:"outcome"`
}

// GrowMetamorphosisRecord captures one autonomous form transition (or rollback).
type GrowMetamorphosisRecord struct {
	RolledBack       bool     `json:"rolled_back,omitempty"`
	Reason           string   `json:"reason"`
	From             string   `json:"from,omitempty"`
	To               string   `json:"to,omitempty"`
	NewOrgans        []string `json:"new_organs,omitempty"`
	FitnessBefore    float64  `json:"fitness_before"`
	FitnessAfter     float64  `json:"fitness_after"`
	SubjectUntouched bool     `json:"subject_untouched"`
	At               float64  `json:"at,omitempty"`
}

// GrowLineage records parent/fork relationships between organisms.
type GrowLineage struct {
	Parent string   `json:"parent"`
	Forks  []string `json:"forks"`
}

// GrowState is the JSON-persistent organism state, schema-compatible with grow.py.
type GrowState struct {
	Version                int                          `json:"version"`
	AttachedAt             float64                      `json:"attached_at"`
	SubjectRoot            string                       `json:"subject_root"`
	SubjectName            string                       `json:"subject_name"`
	SubjectKind            string                       `json:"subject_kind"`
	StageAtAttach          string                       `json:"stage_at_attach"`
	Scan                   GrowScanSummary              `json:"scan"`
	FormLevel              int                          `json:"form_level"`
	Traits                 map[string]float64           `json:"traits"`
	Skills                 map[string]*GrowSkill        `json:"skills"`
	GrownSkills            []string                     `json:"grown_skills"`
	InventedSkills         map[string]GrowInventedSkill `json:"invented_skills"`
	Experience             []GrowExperience             `json:"experience"`
	FailureStreaks         map[string]int               `json:"failure_streaks"`
	GrowthPoints           float64                      `json:"growth_points"`
	Generation             int                          `json:"generation"`
	Walls                  []GrowWall                   `json:"walls"`
	Metamorphoses          []GrowMetamorphosisRecord    `json:"metamorphoses"`
	Chronicle              []string                     `json:"chronicle"`
	Stopped                bool                         `json:"stopped"`
	Steering               map[string]float64           `json:"steering"`
	Lineage                GrowLineage                  `json:"lineage"`
	Snapshots              []string                     `json:"snapshots"`
	OpenConjectureStatuses map[string]string            `json:"open_conjecture_statuses"`
}

// GrowOrganism is a non-destructive virtual organism shell attached to a subject.
// Growth lives strictly in traits, skills, routes, walls, metamorphoses, and memory
// inside StatePath; it is NOT model-weight training and never replaces Lean 4 kernel
// verification or claims open conjectures solved.
type GrowOrganism struct {
	StatePath string
	State     *GrowState
}

// GrowObserveReport is returned by Observe.
type GrowObserveReport struct {
	Stopped       bool                     `json:"stopped"`
	Grew          bool                     `json:"grew"`
	Task          string                   `json:"task,omitempty"`
	Score         float64                  `json:"score,omitempty"`
	Success       bool                     `json:"success,omitempty"`
	GrowthGained  float64                  `json:"growth_gained,omitempty"`
	GrowthPoints  float64                  `json:"growth_points,omitempty"`
	Form          string                   `json:"form,omitempty"`
	Metamorphosis *GrowMetamorphosisRecord `json:"metamorphosis,omitempty"`
}

// GrowTickReport is returned by Tick.
type GrowTickReport struct {
	Stopped       bool                     `json:"stopped"`
	Grew          bool                     `json:"grew"`
	Target        string                   `json:"target,omitempty"`
	From          float64                  `json:"from,omitempty"`
	To            float64                  `json:"to,omitempty"`
	Generation    int                      `json:"generation,omitempty"`
	GrowthPoints  float64                  `json:"growth_points,omitempty"`
	Metamorphosis *GrowMetamorphosisRecord `json:"metamorphosis,omitempty"`
}

// GrowPlanReport is returned by Plan (Juvenile+ planner organ).
type GrowPlanReport struct {
	Locked bool     `json:"locked"`
	Needs  string   `json:"needs,omitempty"`
	Form   string   `json:"form"`
	Steps  []string `json:"steps,omitempty"`
}

// GrowEvalReport is returned by Evaluate (Adult+ verifier organ).
type GrowEvalReport struct {
	Stopped bool               `json:"stopped,omitempty"`
	Method  string             `json:"method,omitempty"`
	Score   float64            `json:"score,omitempty"`
	Detail  []string           `json:"detail,omitempty"`
	Observe *GrowObserveReport `json:"observe,omitempty"`
}

// GrowDetachReport is returned by Detach and Graft.
type GrowDetachReport struct {
	Detached  bool     `json:"detached,omitempty"`
	Grafted   bool     `json:"grafted,omitempty"`
	KeptGrown bool     `json:"kept_grown"`
	Exported  []string `json:"exported"`
	FinalForm string   `json:"final_form"`
}

// GrowStatus summarizes an organism's current state.
type GrowStatus struct {
	Subject                string             `json:"subject"`
	Kind                   string             `json:"kind"`
	StageAtAttach          string             `json:"stage_at_attach"`
	Form                   string             `json:"form"`
	FormLevel              int                `json:"form_level"`
	Organs                 []string           `json:"organs"`
	TraitCeiling           float64            `json:"trait_ceiling"`
	Traits                 map[string]float64 `json:"traits"`
	Steering               map[string]float64 `json:"steering"`
	GrowthPoints           float64            `json:"growth_points"`
	Generation             int                `json:"generation"`
	Experience             int                `json:"experience"`
	GrownSkills            []string           `json:"grown_skills"`
	InventedSkills         []string           `json:"invented_skills"`
	Fitness                float64            `json:"fitness"`
	Metamorphoses          int                `json:"metamorphoses"`
	Stopped                bool               `json:"stopped"`
	OpenConjectureStatuses map[string]string  `json:"open_conjecture_statuses"`
}

// GrowDemoReport summarizes RunNoetherGrowLifecycleDemo.
type GrowDemoReport struct {
	Subject                string            `json:"subject"`
	StageAtAttach          string            `json:"stage_at_attach"`
	FileCount              int               `json:"file_count"`
	TotalLines             int               `json:"total_lines"`
	GoFuncs                int               `json:"go_funcs"`
	GoTypes                int               `json:"go_types"`
	LeanDecls              int               `json:"lean_decls"`
	FinalForm              string            `json:"final_form"`
	FormLevel              int               `json:"form_level"`
	Organs                 []string          `json:"organs"`
	Metamorphoses          int               `json:"metamorphoses"`
	GrowthPoints           float64           `json:"growth_points"`
	ExperienceCount        int               `json:"experience_count"`
	Generation             int               `json:"generation"`
	GrownSkills            []string          `json:"grown_skills"`
	Walls                  int               `json:"walls"`
	OriginalUntouched      bool              `json:"original_untouched"`
	FingerprintBefore      string            `json:"fingerprint_before"`
	FingerprintAfter       string            `json:"fingerprint_after"`
	OpenConjectureStatuses map[string]string `json:"open_conjecture_statuses"`
	DashboardPath          string            `json:"dashboard_path"`
	StatePath              string            `json:"state_path"`
	SnapshotPath           string            `json:"snapshot_path"`
	ForkStatePath          string            `json:"fork_state_path"`
	PlanSteps              []string          `json:"plan_steps"`
	Log                    []string          `json:"log"`
	WallTimeMs             int64             `json:"wall_time_ms"`
	EpistemicNote          string            `json:"epistemic_note"`
}

func grSHA256Hex(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

func grRound4(v float64) float64 {
	r := math.Round(v*10000) / 10000
	if r == 0 {
		return 0
	}
	return r
}

func grRound3(v float64) float64 {
	r := math.Round(v*1000) / 1000
	if r == 0 {
		return 0
	}
	return r
}

func grNowUnix() float64 {
	return float64(time.Now().UnixNano()) / 1e9
}

func grDefaultOpenStatuses() map[string]string {
	return map[string]string{
		"erdos_straus": FrontierStatusOpenUnsolved,
		"collatz":      FrontierStatusOpenUnsolved,
	}
}

func grEnsureStateDefaults(s *GrowState) {
	if s.Version == 0 {
		s.Version = GrowStateVersion
	}
	if s.FormLevel < 1 {
		s.FormLevel = 1
	}
	if s.FormLevel > len(GrowForms) {
		s.FormLevel = len(GrowForms)
	}
	if s.Traits == nil {
		s.Traits = map[string]float64{}
	}
	if s.Skills == nil {
		s.Skills = map[string]*GrowSkill{}
	}
	if s.GrownSkills == nil {
		s.GrownSkills = []string{}
	}
	if s.InventedSkills == nil {
		s.InventedSkills = map[string]GrowInventedSkill{}
	}
	if s.Experience == nil {
		s.Experience = []GrowExperience{}
	}
	if s.FailureStreaks == nil {
		s.FailureStreaks = map[string]int{}
	}
	if s.Walls == nil {
		s.Walls = []GrowWall{}
	}
	if s.Metamorphoses == nil {
		s.Metamorphoses = []GrowMetamorphosisRecord{}
	}
	if s.Chronicle == nil {
		s.Chronicle = []string{}
	}
	if s.Steering == nil {
		s.Steering = map[string]float64{}
	}
	if s.Lineage.Forks == nil {
		s.Lineage.Forks = []string{}
	}
	if s.Snapshots == nil {
		s.Snapshots = []string{}
	}
	if s.OpenConjectureStatuses == nil {
		s.OpenConjectureStatuses = grDefaultOpenStatuses()
	}
	if s.Scan.Extensions == nil {
		s.Scan.Extensions = map[string]int{}
	}
	if s.Scan.Capabilities == nil {
		s.Scan.Capabilities = []string{}
	}
	if s.Scan.Limits == nil {
		s.Scan.Limits = []string{}
	}
	if s.Scan.Gaps == nil {
		s.Scan.Gaps = []string{}
	}
}

func grExtractIdent(rest string) string {
	for i, r := range rest {
		if r == ' ' || r == '\t' || r == '(' || r == '[' || r == '{' || r == ':' || r == '=' || r == '<' {
			return rest[:i]
		}
	}
	return rest
}

func grCountLines(data []byte) int {
	if len(data) == 0 {
		return 0
	}
	lines := bytes.Count(data, []byte{'\n'})
	if data[len(data)-1] != '\n' {
		lines++
	}
	return lines
}

func grIndexSymbols(rel, ext string, text string, scan *GrowScan) {
	lines := strings.Split(text, "\n")
	for _, raw := range lines {
		line := strings.TrimSpace(raw)
		if line == "" {
			continue
		}
		switch ext {
		case ".go":
			if strings.HasPrefix(line, "func ") {
				scan.GoFuncs++
				rest := strings.TrimSpace(strings.TrimPrefix(line, "func "))
				if strings.HasPrefix(rest, "(") {
					if idx := strings.Index(rest, ")"); idx >= 0 {
						rest = strings.TrimSpace(rest[idx+1:])
					}
				}
				if name := grExtractIdent(rest); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			} else if strings.HasPrefix(line, "type ") {
				scan.GoTypes++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "type "))); name != "" {
					scan.Classes = append(scan.Classes, rel+":"+name)
				}
			}
		case ".lean":
			switch {
			case strings.HasPrefix(line, "theorem "):
				scan.LeanDecls++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "theorem "))); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			case strings.HasPrefix(line, "lemma "):
				scan.LeanDecls++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "lemma "))); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			case strings.HasPrefix(line, "def "):
				scan.LeanDecls++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "def "))); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			case strings.HasPrefix(line, "structure "):
				scan.LeanDecls++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "structure "))); name != "" {
					scan.Classes = append(scan.Classes, rel+":"+name)
				}
			case strings.HasPrefix(line, "inductive "):
				scan.LeanDecls++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "inductive "))); name != "" {
					scan.Classes = append(scan.Classes, rel+":"+name)
				}
			}
		case ".py":
			switch {
			case strings.HasPrefix(line, "def "):
				scan.PyDefs++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "def "))); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			case strings.HasPrefix(line, "async def "):
				scan.PyDefs++
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "async def "))); name != "" {
					scan.Functions = append(scan.Functions, rel+":"+name)
				}
			case strings.HasPrefix(line, "class "):
				if name := grExtractIdent(strings.TrimSpace(strings.TrimPrefix(line, "class "))); name != "" {
					scan.Classes = append(scan.Classes, rel+":"+name)
				}
			}
		}
	}
}

// ScanGrowSubject scans a subject directory without modifying any files and computes
// a deterministic SHA-256 fingerprint across all scanned files.
func ScanGrowSubject(subjectRoot string) (*GrowScan, error) {
	if strings.TrimSpace(subjectRoot) == "" {
		return nil, errors.New("subject root is required")
	}
	absRoot, err := filepath.Abs(subjectRoot)
	if err != nil {
		return nil, fmt.Errorf("resolve subject root: %w", err)
	}
	info, err := os.Stat(absRoot)
	if err != nil {
		return nil, fmt.Errorf("subject is not accessible: %w", err)
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("subject is not a directory: %s", absRoot)
	}

	scan := &GrowScan{
		Root:         absRoot,
		Capabilities: []string{},
		Limits:       []string{},
		Files:        []GrowFileInfo{},
		Extensions:   map[string]int{},
		Functions:    []string{},
		Classes:      []string{},
		Gaps:         []string{},
	}

	err = filepath.WalkDir(absRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if path != absRoot && grSkipDirs[d.Name()] {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type()&os.ModeSymlink != 0 {
			return nil
		}
		rel, err := filepath.Rel(absRoot, path)
		if err != nil {
			return err
		}
		rel = filepath.ToSlash(rel)
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		ext := strings.ToLower(filepath.Ext(d.Name()))
		if ext == "" {
			ext = "(none)"
		}
		scan.Extensions[ext]++
		lines := 0
		if grTextExts[ext] {
			lines = grCountLines(data)
			if ext == ".go" || ext == ".lean" || ext == ".py" {
				grIndexSymbols(rel, ext, string(data), scan)
			}
		}
		scan.TotalLines += lines
		scan.Files = append(scan.Files, GrowFileInfo{
			Path:   rel,
			Bytes:  int64(len(data)),
			Lines:  lines,
			SHA256: grSHA256Hex(data),
		})
		return nil
	})
	if err != nil {
		return nil, fmt.Errorf("scan subject %s: %w", absRoot, err)
	}

	sort.Slice(scan.Files, func(i, j int) bool {
		return scan.Files[i].Path < scan.Files[j].Path
	})
	scan.FileCount = len(scan.Files)

	var manifest GrowManifest
	for _, candidate := range []string{"subject.json", "grow-subject.json"} {
		mp := filepath.Join(absRoot, candidate)
		raw, readErr := os.ReadFile(mp)
		if readErr == nil {
			if json.Unmarshal(raw, &manifest) != nil {
				manifest = GrowManifest{}
			}
			break
		}
	}

	for _, f := range scan.Files {
		lowerPath := strings.ToLower(f.Path)
		if strings.Contains(lowerPath, "test") {
			scan.HasTests = true
		}
		base := strings.ToLower(filepath.Base(f.Path))
		if strings.HasPrefix(base, "readme") {
			scan.HasReadme = true
		}
	}

	scan.Name = manifest.Name
	if scan.Name == "" {
		scan.Name = filepath.Base(absRoot)
	}
	scan.Kind = manifest.Kind
	if scan.Kind == "" {
		scan.Kind = "tool"
	}
	if manifest.Capabilities != nil {
		scan.Capabilities = append([]string{}, manifest.Capabilities...)
	}
	if manifest.Limits != nil {
		scan.Limits = append([]string{}, manifest.Limits...)
	}
	scan.TestCommand = manifest.TestCommand

	stageScore := math.Min(float64(scan.FileCount), 20.0)/20.0 +
		math.Min(float64(len(scan.Functions)), 30.0)/30.0 +
		math.Min(float64(len(scan.Capabilities)), 5.0)/5.0
	if scan.HasTests {
		stageScore += 0.5
	}
	if scan.HasReadme {
		stageScore += 0.25
	}
	scan.StageScore = grRound3(stageScore)

	switch {
	case strings.TrimSpace(manifest.Stage) != "":
		scan.Stage = strings.TrimSpace(manifest.Stage)
	case stageScore < 0.5:
		scan.Stage = "seed"
	case stageScore < 1.25:
		scan.Stage = "juvenile"
	case stageScore < 2.0:
		scan.Stage = "developed"
	default:
		scan.Stage = "mature"
	}

	if !scan.HasTests {
		scan.Gaps = append(scan.Gaps, "no tests found — reliability can grow here")
	}
	if !scan.HasReadme {
		scan.Gaps = append(scan.Gaps, "no README found — quality/documentation can grow here")
	}
	if len(scan.Capabilities) == 0 {
		scan.Gaps = append(scan.Gaps, "no declared capabilities — add subject.json to name them")
	}

	var fpBuf strings.Builder
	for _, f := range scan.Files {
		fpBuf.WriteString(f.SHA256)
	}
	scan.Fingerprint = grSHA256Hex([]byte(fpBuf.String()))
	return scan, nil
}

// Form returns the organism's active GrowForm.
func (o *GrowOrganism) Form() GrowForm {
	lvl := 1
	if o != nil && o.State != nil {
		lvl = o.State.FormLevel
	}
	if lvl < 1 {
		lvl = 1
	}
	if lvl > len(GrowForms) {
		lvl = len(GrowForms)
	}
	return GrowForms[lvl-1]
}

func (o *GrowOrganism) grHasOrgan(name string) bool {
	for _, organ := range o.Form().Organs {
		if organ == name {
			return true
		}
	}
	return false
}

func grNormalizeSteering(weights map[string]float64) map[string]float64 {
	clean := make(map[string]float64, len(weights))
	total := 0.0
	for k, v := range weights {
		if v > 0 && !math.IsNaN(v) && !math.IsInf(v, 0) {
			clean[k] = v
			total += v
		}
	}
	if total <= 0 {
		return map[string]float64{}
	}
	out := make(map[string]float64, len(clean))
	for k, v := range clean {
		out[k] = grRound4(v / total)
	}
	return out
}

func grWriteFileAtomic(path string, data []byte) error {
	dir := filepath.Dir(path)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return fmt.Errorf("create dir %s: %w", dir, err)
	}
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, data, 0o644); err != nil {
		return fmt.Errorf("write temp file %s: %w", tmp, err)
	}
	if err := os.Rename(tmp, path); err != nil {
		_ = os.Remove(tmp)
		return fmt.Errorf("rename temp file %s -> %s: %w", tmp, path, err)
	}
	return nil
}

// AttachGrowOrganism attaches a new Grow organism shell to subjectRoot, inheriting
// its developmental stage without resetting from zero, and saves state atomically to statePath.
func AttachGrowOrganism(subjectRoot, statePath string, steering map[string]float64) (*GrowOrganism, error) {
	if strings.TrimSpace(statePath) == "" {
		return nil, errors.New("state path is required")
	}
	absState, err := filepath.Abs(statePath)
	if err != nil {
		return nil, fmt.Errorf("resolve state path: %w", err)
	}
	scan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, err
	}

	traits := make(map[string]float64, len(scan.Capabilities)+4)
	for _, capName := range scan.Capabilities {
		traits[capName] = 0.5
	}
	for _, dim := range []string{"speed", "quality", "reliability", "creativity"} {
		if _, ok := traits[dim]; !ok {
			traits[dim] = 0.1
		}
	}

	extCopy := make(map[string]int, len(scan.Extensions))
	for k, v := range scan.Extensions {
		extCopy[k] = v
	}

	state := &GrowState{
		Version:       GrowStateVersion,
		AttachedAt:    grNowUnix(),
		SubjectRoot:   scan.Root,
		SubjectName:   scan.Name,
		SubjectKind:   scan.Kind,
		StageAtAttach: scan.Stage,
		Scan: GrowScanSummary{
			Stage:        scan.Stage,
			StageScore:   scan.StageScore,
			FileCount:    scan.FileCount,
			TotalLines:   scan.TotalLines,
			Extensions:   extCopy,
			Capabilities: append([]string{}, scan.Capabilities...),
			Limits:       append([]string{}, scan.Limits...),
			Gaps:         append([]string{}, scan.Gaps...),
			HasTests:     scan.HasTests,
			HasReadme:    scan.HasReadme,
			Fingerprint:  scan.Fingerprint,
			TestCommand:  scan.TestCommand,
		},
		FormLevel:      1,
		Traits:         traits,
		Skills:         map[string]*GrowSkill{},
		GrownSkills:    []string{},
		InventedSkills: map[string]GrowInventedSkill{},
		Experience:     []GrowExperience{},
		FailureStreaks: map[string]int{},
		Walls:          []GrowWall{},
		Metamorphoses:  []GrowMetamorphosisRecord{},
		Chronicle: []string{
			fmt.Sprintf("attached to %s at stage '%s'; scanned %d files, %d lines; became one organism",
				scan.Name, scan.Stage, scan.FileCount, scan.TotalLines),
		},
		Steering:               map[string]float64{},
		Lineage:                GrowLineage{Parent: "", Forks: []string{}},
		Snapshots:              []string{},
		OpenConjectureStatuses: grDefaultOpenStatuses(),
	}

	org := &GrowOrganism{StatePath: absState, State: state}
	if len(steering) == 0 {
		steering = map[string]float64{"quality": 1.0, "reliability": 1.0}
	}
	org.State.Steering = grNormalizeSteering(steering)
	org.State.Chronicle = append(org.State.Chronicle, fmt.Sprintf("steered toward %s", grFormatMapJSON(org.State.Steering)))
	if err := org.Save(); err != nil {
		return nil, err
	}
	return org, nil
}

// LoadGrowOrganism loads an existing organism state JSON file.
func LoadGrowOrganism(statePath string) (*GrowOrganism, error) {
	if strings.TrimSpace(statePath) == "" {
		return nil, errors.New("state path is required")
	}
	absState, err := filepath.Abs(statePath)
	if err != nil {
		return nil, fmt.Errorf("resolve state path: %w", err)
	}
	raw, err := os.ReadFile(absState)
	if err != nil {
		return nil, fmt.Errorf("read grow state: %w", err)
	}
	var state GrowState
	if err := json.Unmarshal(raw, &state); err != nil {
		return nil, fmt.Errorf("parse grow state: %w", err)
	}
	grEnsureStateDefaults(&state)
	return &GrowOrganism{StatePath: absState, State: &state}, nil
}

// Save atomically persists organism state to StatePath via temp file + rename.
func (o *GrowOrganism) Save() error {
	if o == nil || o.State == nil {
		return errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	data, err := json.MarshalIndent(o.State, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal grow state: %w", err)
	}
	return grWriteFileAtomic(o.StatePath, append(data, '\n'))
}

// Steer updates normalized direction weights deciding which growth is rewarded.
func (o *GrowOrganism) Steer(weights map[string]float64) map[string]float64 {
	o.State.Steering = grNormalizeSteering(weights)
	o.State.Chronicle = append(o.State.Chronicle, fmt.Sprintf("steered toward %s", grFormatMapJSON(o.State.Steering)))
	_ = o.Save()
	out := make(map[string]float64, len(o.State.Steering))
	for k, v := range o.State.Steering {
		out[k] = v
	}
	return out
}

// Stop halts all organism growth until Resume is called.
func (o *GrowOrganism) Stop() {
	o.State.Stopped = true
	o.State.Chronicle = append(o.State.Chronicle, "stopped — growth halted until resumed")
	_ = o.Save()
}

// Resume restarts organism growth after Stop.
func (o *GrowOrganism) Resume() {
	o.State.Stopped = false
	o.State.Chronicle = append(o.State.Chronicle, "resumed")
	_ = o.Save()
}

func (o *GrowOrganism) grAlignment(tags []string) float64 {
	if len(tags) == 0 {
		return 0.5
	}
	sum := 0.0
	for _, t := range tags {
		sum += o.State.Steering[t]
	}
	return sum / float64(len(tags))
}

func grFitness(s *GrowState) float64 {
	traitScore := 0.0
	for k, v := range s.Traits {
		traitScore += v * (0.5 + s.Steering[k])
	}
	skillScore := 0.0
	for _, sk := range s.Skills {
		if sk != nil {
			skillScore += sk.Strength
		}
	}
	return grRound4(traitScore + skillScore + float64(s.FormLevel)*0.25)
}

func grCloneState(src *GrowState) *GrowState {
	dst := *src
	dst.Scan.Extensions = make(map[string]int, len(src.Scan.Extensions))
	for k, v := range src.Scan.Extensions {
		dst.Scan.Extensions[k] = v
	}
	dst.Scan.Capabilities = append([]string{}, src.Scan.Capabilities...)
	dst.Scan.Limits = append([]string{}, src.Scan.Limits...)
	dst.Scan.Gaps = append([]string{}, src.Scan.Gaps...)

	dst.Traits = make(map[string]float64, len(src.Traits))
	for k, v := range src.Traits {
		dst.Traits[k] = v
	}
	dst.Skills = make(map[string]*GrowSkill, len(src.Skills))
	for k, v := range src.Skills {
		if v != nil {
			cp := *v
			dst.Skills[k] = &cp
		}
	}
	dst.GrownSkills = append([]string{}, src.GrownSkills...)
	dst.InventedSkills = make(map[string]GrowInventedSkill, len(src.InventedSkills))
	for k, v := range src.InventedSkills {
		kw := make(map[string][]string, len(v.Keywords))
		for kk, vv := range v.Keywords {
			kw[kk] = append([]string{}, vv...)
		}
		dst.InventedSkills[k] = GrowInventedSkill{Code: v.Code, Keywords: kw, Score: v.Score}
	}
	dst.Experience = make([]GrowExperience, len(src.Experience))
	for i, e := range src.Experience {
		dst.Experience[i] = GrowExperience{
			Task:    e.Task,
			Score:   e.Score,
			Success: e.Success,
			Tags:    append([]string{}, e.Tags...),
			At:      e.At,
		}
	}
	dst.FailureStreaks = make(map[string]int, len(src.FailureStreaks))
	for k, v := range src.FailureStreaks {
		dst.FailureStreaks[k] = v
	}
	dst.Walls = append([]GrowWall{}, src.Walls...)
	dst.Metamorphoses = make([]GrowMetamorphosisRecord, len(src.Metamorphoses))
	for i, m := range src.Metamorphoses {
		cp := m
		cp.NewOrgans = append([]string{}, m.NewOrgans...)
		dst.Metamorphoses[i] = cp
	}
	dst.Chronicle = append([]string{}, src.Chronicle...)
	dst.Steering = make(map[string]float64, len(src.Steering))
	for k, v := range src.Steering {
		dst.Steering[k] = v
	}
	dst.Lineage = GrowLineage{
		Parent: src.Lineage.Parent,
		Forks:  append([]string{}, src.Lineage.Forks...),
	}
	dst.Snapshots = append([]string{}, src.Snapshots...)
	dst.OpenConjectureStatuses = make(map[string]string, len(src.OpenConjectureStatuses))
	for k, v := range src.OpenConjectureStatuses {
		dst.OpenConjectureStatuses[k] = v
	}
	return &dst
}

func grContainsString(slice []string, item string) bool {
	for _, s := range slice {
		if s == item {
			return true
		}
	}
	return false
}

func grSortedKeysFloat(m map[string]float64) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func grFormatMapJSON(m map[string]float64) string {
	b, _ := json.Marshal(m)
	return string(b)
}

func grSafeFileName(name string, underscoreOnly bool) string {
	var b strings.Builder
	for _, r := range name {
		isAlnum := (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9')
		if isAlnum || r == '_' || (!underscoreOnly && r == '-') {
			b.WriteRune(r)
		} else if underscoreOnly {
			b.WriteByte('_')
		} else {
			b.WriteByte('-')
		}
	}
	if b.Len() == 0 {
		return "item"
	}
	return b.String()
}

// Observe feeds one scored real use of the subject into the organism shell.
// It performs the exact RL trait update (lr=0.08), deepens skill memory, promotes
// skills at strength >= 0.3, and triggers autonomous metamorphosis upon 3 consecutive
// failures on a tag or when a trait hits its active form's ceiling.
func (o *GrowOrganism) Observe(task string, score float64, tags []string, success *bool) (*GrowObserveReport, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	if o.State.Stopped {
		return &GrowObserveReport{Stopped: true, Grew: false}, nil
	}

	if score < 0 {
		score = 0
	} else if score > 1 {
		score = 1
	}
	okVal := score >= 0.5
	if success != nil {
		okVal = *success
	}
	reward := 2.0*score - 1.0
	alignment := o.grAlignment(tags)
	curForm := o.Form()
	capVal := curForm.Cap

	tagsCopy := append([]string{}, tags...)
	wallReason := ""
	for _, tag := range tagsCopy {
		oldVal, exists := o.State.Traits[tag]
		if !exists {
			oldVal = 0.1
		}
		newVal := math.Max(0.0, math.Min(capVal, oldVal+grLearningRate*reward*(0.5+alignment)))
		o.State.Traits[tag] = grRound4(newVal)
		if reward > 0 && oldVal >= capVal-1e-9 {
			wallReason = fmt.Sprintf("trait '%s' is at the %s ceiling (%g)", tag, curForm.Name, capVal)
		}
		if okVal {
			o.State.FailureStreaks[tag] = 0
		} else {
			streak := o.State.FailureStreaks[tag] + 1
			o.State.FailureStreaks[tag] = streak
			if streak >= WallFailureStreak {
				wallReason = fmt.Sprintf("%d consecutive failures on '%s' — current form cannot pass this wall", streak, tag)
			}
		}
	}

	sk := o.State.Skills[task]
	if sk == nil {
		sk = &GrowSkill{}
		o.State.Skills[task] = sk
	}
	sk.Attempts++
	if okVal {
		sk.Successes++
	}
	sk.AvgScore = grRound4(sk.AvgScore + (score-sk.AvgScore)/float64(sk.Attempts))
	sk.Strength = grRound4(sk.Strength + grSkillRate*reward*(0.5+alignment))
	if sk.Strength >= grGrownSkillThreshold && !grContainsString(o.State.GrownSkills, task) {
		o.State.GrownSkills = append(o.State.GrownSkills, task)
		o.State.Chronicle = append(o.State.Chronicle, fmt.Sprintf("skill '%s' grew strong enough to keep", task))
	}

	gained := grRound4(0.1 + math.Max(0.0, reward)*(0.5+alignment))
	o.State.GrowthPoints = grRound4(o.State.GrowthPoints + gained)
	o.State.Experience = append(o.State.Experience, GrowExperience{
		Task:    task,
		Score:   score,
		Success: okVal,
		Tags:    tagsCopy,
		At:      grNowUnix(),
	})

	report := &GrowObserveReport{
		Stopped:      false,
		Grew:         true,
		Task:         task,
		Score:        score,
		Success:      okVal,
		GrowthGained: gained,
		GrowthPoints: o.State.GrowthPoints,
		Form:         o.Form().Name,
	}
	if wallReason != "" {
		meta, err := o.Metamorphose(wallReason)
		if err != nil {
			_ = o.Save()
			return report, err
		}
		report.Metamorphosis = meta
		report.Form = o.Form().Name
	}
	if err := o.Save(); err != nil {
		return report, err
	}
	return report, nil
}

// Tick executes one heartbeat of existence-growth on the weakest steered trait.
// Hitting the active form's ceiling triggers autonomous metamorphosis.
func (o *GrowOrganism) Tick() (*GrowTickReport, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	if o.State.Stopped {
		return &GrowTickReport{Stopped: true, Grew: false}, nil
	}

	steering := o.State.Steering
	if len(steering) == 0 {
		steering = map[string]float64{"quality": 1.0}
	}
	keys := grSortedKeysFloat(steering)
	target := keys[0]
	bestKey := o.grTraitOrDefault(target) - steering[target]
	for _, k := range keys[1:] {
		val := o.grTraitOrDefault(k) - steering[k]
		if val < bestKey {
			bestKey = val
			target = k
		}
	}

	curForm := o.Form()
	capVal := curForm.Cap
	oldVal := o.grTraitOrDefault(target)
	if oldVal >= capVal-1e-9 {
		meta, err := o.Metamorphose(fmt.Sprintf("trait '%s' is at the %s ceiling (%g)", target, curForm.Name, capVal))
		if err != nil {
			_ = o.Save()
			return nil, err
		}
		if err := o.Save(); err != nil {
			return nil, err
		}
		return &GrowTickReport{
			Stopped:       false,
			Grew:          true,
			Target:        target,
			From:          oldVal,
			To:            o.grTraitOrDefault(target),
			Generation:    o.State.Generation,
			GrowthPoints:  o.State.GrowthPoints,
			Metamorphosis: meta,
		}, nil
	}

	weight := steering[target]
	candidate := grRound4(math.Min(capVal, oldVal+grTickStepBase*(0.5+weight)))
	kept := candidate > oldVal
	if kept {
		o.State.Traits[target] = candidate
		o.State.GrowthPoints = grRound4(o.State.GrowthPoints + grTickGrowthPoints)
	}
	o.State.Generation++
	newVal := o.grTraitOrDefault(target)
	if kept {
		o.State.Chronicle = append(o.State.Chronicle,
			fmt.Sprintf("tick %d: grew '%s' %g -> %g", o.State.Generation, target, oldVal, newVal))
	} else {
		o.State.Chronicle = append(o.State.Chronicle,
			fmt.Sprintf("tick %d: proposed '%s' step, rolled back", o.State.Generation, target))
	}
	if err := o.Save(); err != nil {
		return nil, err
	}
	return &GrowTickReport{
		Stopped:      false,
		Grew:         kept,
		Target:       target,
		From:         oldVal,
		To:           newVal,
		Generation:   o.State.Generation,
		GrowthPoints: o.State.GrowthPoints,
	}, nil
}

func (o *GrowOrganism) grTraitOrDefault(name string) float64 {
	if v, ok := o.State.Traits[name]; ok {
		return v
	}
	return 0.1
}

// Run executes up to cycles existence-growth heartbeats, halting immediately if stopped.
func (o *GrowOrganism) Run(cycles int) ([]*GrowTickReport, error) {
	reports := make([]*GrowTickReport, 0, max(0, cycles))
	for i := 0; i < cycles; i++ {
		if o.State.Stopped {
			break
		}
		rep, err := o.Tick()
		if err != nil {
			return reports, err
		}
		reports = append(reports, rep)
	}
	return reports, nil
}

// Metamorphose transforms the organism into the next form in a shadow copy.
// It fingerprints the subject directory before and after to prove SubjectUntouched == true,
// evaluates shadow fitness, rolls back if weaker, and unlocks the next form's organs.
func (o *GrowOrganism) Metamorphose(reason string) (*GrowMetamorphosisRecord, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	if o.State.FormLevel >= len(GrowForms) {
		o.State.Walls = append(o.State.Walls, GrowWall{
			Reason:  reason,
			At:      grNowUnix(),
			Outcome: "final form — wall recorded",
		})
		o.State.Chronicle = append(o.State.Chronicle, fmt.Sprintf("wall at final form: %s", reason))
		return nil, nil
	}

	beforeScan, err := ScanGrowSubject(o.State.SubjectRoot)
	if err != nil {
		return nil, fmt.Errorf("fingerprint before metamorphosis: %w", err)
	}

	shadow := grCloneState(o.State)
	oldForm := GrowForms[shadow.FormLevel-1]
	newForm := GrowForms[shadow.FormLevel]
	shadow.FormLevel++

	avg := 0.1
	if len(shadow.Traits) > 0 {
		sum := 0.0
		for _, v := range shadow.Traits {
			sum += v
		}
		avg = sum / float64(len(shadow.Traits))
	}
	for k, v := range shadow.Traits {
		shadow.Traits[k] = grRound4(math.Min(newForm.Cap, v*1.1))
	}
	for _, organ := range newForm.Organs {
		if _, ok := shadow.Traits[organ]; !ok {
			shadow.Traits[organ] = grRound4(avg)
		}
	}
	shadow.FailureStreaks = map[string]int{}

	fitBefore := grFitness(o.State)
	fitAfter := grFitness(shadow)

	afterScan, err := ScanGrowSubject(o.State.SubjectRoot)
	if err != nil {
		return nil, fmt.Errorf("fingerprint after metamorphosis: %w", err)
	}
	if beforeScan.Fingerprint != afterScan.Fingerprint {
		return nil, fmt.Errorf("metamorphosis violated non-destructive invariant: subject fingerprint changed (%s != %s)",
			beforeScan.Fingerprint, afterScan.Fingerprint)
	}

	now := grNowUnix()
	if fitAfter < fitBefore {
		o.State.Walls = append(o.State.Walls, GrowWall{
			Reason:  reason,
			At:      now,
			Outcome: "metamorphosis rolled back (weaker)",
		})
		o.State.Chronicle = append(o.State.Chronicle,
			fmt.Sprintf("wall: %s — metamorphosis tried, rolled back (fitness %g < %g)", reason, fitAfter, fitBefore))
		return &GrowMetamorphosisRecord{
			RolledBack:       true,
			Reason:           reason,
			FitnessBefore:    fitBefore,
			FitnessAfter:     fitAfter,
			SubjectUntouched: true,
			At:               now,
		}, nil
	}

	var newOrgans []string
	for _, organ := range newForm.Organs {
		if !grContainsString(oldForm.Organs, organ) {
			newOrgans = append(newOrgans, organ)
		}
	}
	o.State = shadow
	rec := GrowMetamorphosisRecord{
		Reason:           reason,
		From:             oldForm.Name,
		To:               newForm.Name,
		NewOrgans:        newOrgans,
		FitnessBefore:    fitBefore,
		FitnessAfter:     fitAfter,
		SubjectUntouched: true,
		At:               now,
	}
	o.State.Metamorphoses = append(o.State.Metamorphoses, rec)
	o.State.Walls = append(o.State.Walls, GrowWall{
		Reason:  reason,
		At:      now,
		Outcome: fmt.Sprintf("metamorphosed %s -> %s", oldForm.Name, newForm.Name),
	})
	o.State.Chronicle = append(o.State.Chronicle,
		fmt.Sprintf("METAMORPHOSIS %s -> %s: %s; new organs %v; real tool untouched",
			oldForm.Name, newForm.Name, reason, newOrgans))
	return &rec, nil
}

// Plan returns ordered next growth steps using the planner organ (Juvenile+).
func (o *GrowOrganism) Plan() GrowPlanReport {
	curForm := o.Form()
	if !o.grHasOrgan("planner") {
		return GrowPlanReport{
			Locked: true,
			Needs:  "planner organ (Juvenile form)",
			Form:   curForm.Name,
		}
	}

	keys := grSortedKeysFloat(o.State.Steering)
	sort.SliceStable(keys, func(i, j int) bool {
		return o.grTraitOrDefault(keys[i]) < o.grTraitOrDefault(keys[j])
	})

	steps := make([]string, 0, 8)
	limit := min(3, len(keys))
	for _, d := range keys[:limit] {
		steps = append(steps, fmt.Sprintf("grow weakest steered trait '%s' (%g -> ceiling %g)",
			d, o.grTraitOrDefault(d), curForm.Cap))
	}
	for _, g := range o.State.Scan.Gaps {
		steps = append(steps, "close gap: "+g)
	}
	failTags := make([]string, 0, len(o.State.FailureStreaks))
	for tag, streak := range o.State.FailureStreaks {
		if streak > 0 {
			failTags = append(failTags, tag)
		}
	}
	sort.Strings(failTags)
	for _, tag := range failTags {
		steps = append(steps, fmt.Sprintf("wall watch: '%s' failing — metamorphosis armed", tag))
	}

	openKeys := make([]string, 0, len(o.State.OpenConjectureStatuses))
	for k, v := range o.State.OpenConjectureStatuses {
		if v == FrontierStatusOpenUnsolved {
			openKeys = append(openKeys, k)
		}
	}
	sort.Strings(openKeys)
	for _, k := range openKeys {
		steps = append(steps, fmt.Sprintf("open frontier watch: '%s' remains %s — Lean 4 kernel proof required", k, FrontierStatusOpenUnsolved))
	}

	if o.grHasOrgan("inventor") && len(o.State.InventedSkills) == 0 {
		steps = append(steps, "invent first skill module for the weakest capability")
	}
	if o.grHasOrgan("teacher") {
		steps = append(steps, "teach: seed a new subject with this organism's lessons")
	}
	return GrowPlanReport{
		Locked: false,
		Form:   curForm.Name,
		Steps:  steps,
	}
}

// Evaluate runs the subject's test_command (or falls back to a scan-health score)
// and feeds the ground-truth result back into Observe.
func (o *GrowOrganism) Evaluate(ctx context.Context, command string, timeout time.Duration) (*GrowEvalReport, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	if o.State.Stopped {
		return &GrowEvalReport{Stopped: true}, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if timeout <= 0 {
		timeout = 60 * time.Second
	}

	cmdStr := strings.TrimSpace(command)
	if cmdStr == "" {
		cmdStr = strings.TrimSpace(o.State.Scan.TestCommand)
	}
	if cmdStr == "" {
		sc := o.State.Scan
		score := 0.4
		if sc.HasTests {
			score += 0.3
		}
		if sc.HasReadme {
			score += 0.15
		}
		if len(sc.Capabilities) > 0 {
			score += 0.15
		}
		score = grRound3(math.Min(1.0, score))
		obs, err := o.Observe("self-evaluation", score, []string{"reliability", "quality"}, nil)
		if err != nil {
			return nil, err
		}
		return &GrowEvalReport{
			Method:  "scan-health (no test_command declared)",
			Score:   score,
			Observe: obs,
		}, nil
	}

	if runtime.GOOS == "js" {
		return nil, errors.New("command evaluation is unavailable on js/wasm")
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	cmd := exec.CommandContext(runCtx, "sh", "-c", cmdStr)
	cmd.Dir = o.State.SubjectRoot
	out, runErr := cmd.CombinedOutput()

	score := 1.0
	var detail []string
	if runErr != nil {
		if errors.Is(runCtx.Err(), context.DeadlineExceeded) {
			score = 0.0
			detail = []string{fmt.Sprintf("timed out after %s", timeout)}
		} else {
			score = 0.2
		}
	}
	if len(detail) == 0 {
		trimmed := strings.TrimSpace(string(out))
		if trimmed != "" {
			lines := strings.Split(trimmed, "\n")
			if len(lines) > 3 {
				lines = lines[len(lines)-3:]
			}
			detail = lines
		}
	}

	obs, err := o.Observe("self-evaluation", score, []string{"reliability", "quality"}, nil)
	if err != nil {
		return nil, err
	}
	return &GrowEvalReport{
		Method:  "subject tests: " + cmdStr,
		Score:   score,
		Detail:  detail,
		Observe: obs,
	}, nil
}

// Snapshot saves a point-in-time JSON snapshot alongside the organism state.
func (o *GrowOrganism) Snapshot(label string) (string, error) {
	if o == nil || o.State == nil {
		return "", errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	if strings.TrimSpace(label) == "" {
		label = "snap"
	}
	safeLabel := grSafeFileName(label, false)
	snapDir := filepath.Join(filepath.Dir(o.StatePath), "snapshots")
	if err := os.MkdirAll(snapDir, 0o755); err != nil {
		return "", fmt.Errorf("create snapshots dir: %w", err)
	}
	snapPath := filepath.Join(snapDir, fmt.Sprintf("%d-%s.json", time.Now().Unix(), safeLabel))
	data, err := json.MarshalIndent(o.State, "", "  ")
	if err != nil {
		return "", fmt.Errorf("marshal snapshot: %w", err)
	}
	if err := os.WriteFile(snapPath, append(data, '\n'), 0o644); err != nil {
		return "", fmt.Errorf("write snapshot: %w", err)
	}
	o.State.Snapshots = append(o.State.Snapshots, snapPath)
	if err := o.Save(); err != nil {
		return "", err
	}
	return snapPath, nil
}

// Rollback restores organism state from a previously saved snapshot JSON file.
func (o *GrowOrganism) Rollback(snapPath string) (GrowStatus, error) {
	if o == nil || o.State == nil {
		return GrowStatus{}, errors.New("grow organism is nil")
	}
	raw, err := os.ReadFile(snapPath)
	if err != nil {
		return GrowStatus{}, fmt.Errorf("read snapshot: %w", err)
	}
	var state GrowState
	if err := json.Unmarshal(raw, &state); err != nil {
		return GrowStatus{}, fmt.Errorf("parse snapshot: %w", err)
	}
	grEnsureStateDefaults(&state)
	state.Chronicle = append(state.Chronicle, fmt.Sprintf("rolled back to snapshot %s", snapPath))
	o.State = &state
	if err := o.Save(); err != nil {
		return GrowStatus{}, err
	}
	return o.Status(), nil
}

// Fork reproduces a child organism with deterministic SHA-256 seeded trait mutations.
func (o *GrowOrganism) Fork(newStatePath string, mutation float64, seed int64) (*GrowOrganism, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	absChild, err := filepath.Abs(newStatePath)
	if err != nil {
		return nil, fmt.Errorf("resolve child state path: %w", err)
	}
	childState := grCloneState(o.State)
	for _, trait := range grSortedKeysFloat(childState.Traits) {
		digest := sha256.Sum256([]byte(fmt.Sprintf("%d:%s", seed, trait)))
		delta := (float64(digest[0])/255.0 - 0.5) * 2.0 * mutation
		childState.Traits[trait] = grRound4(math.Max(0.0, childState.Traits[trait]+delta))
	}
	childState.Lineage = GrowLineage{Parent: o.State.SubjectName, Forks: []string{}}
	childState.Chronicle = append(childState.Chronicle,
		fmt.Sprintf("forked from %s (seed %d)", o.State.SubjectName, seed))
	child := &GrowOrganism{StatePath: absChild, State: childState}
	if err := child.Save(); err != nil {
		return nil, err
	}
	o.State.Lineage.Forks = append(o.State.Lineage.Forks, absChild)
	if err := o.Save(); err != nil {
		return nil, err
	}
	return child, nil
}

// Merge performs fitness-weighted crossover with another organism.
func (o *GrowOrganism) Merge(other *GrowOrganism) GrowStatus {
	if o == nil || o.State == nil || other == nil || other.State == nil {
		return GrowStatus{}
	}
	grEnsureStateDefaults(o.State)
	grEnsureStateDefaults(other.State)

	fitSelf := grFitness(o.State)
	fitOther := grFitness(other.State)
	total := fitSelf + fitOther
	if total == 0 {
		total = 1.0
	}
	wSelf := fitSelf / total
	wOther := fitOther / total

	traitSet := map[string]bool{}
	for k := range o.State.Traits {
		traitSet[k] = true
	}
	for k := range other.State.Traits {
		traitSet[k] = true
	}
	for k := range traitSet {
		selfVal := o.grTraitOrDefault(k)
		otherVal := other.grTraitOrDefault(k)
		o.State.Traits[k] = grRound4(selfVal*wSelf + otherVal*wOther)
	}
	for name, sk := range other.State.Skills {
		if sk == nil {
			continue
		}
		mine := o.State.Skills[name]
		if mine == nil || sk.Strength > mine.Strength {
			cp := *sk
			o.State.Skills[name] = &cp
		}
	}
	for name, spec := range other.State.InventedSkills {
		if _, exists := o.State.InventedSkills[name]; !exists {
			o.State.InventedSkills[name] = spec
		}
	}
	if other.State.FormLevel > o.State.FormLevel {
		o.State.FormLevel = other.State.FormLevel
	}
	for k, v := range other.State.OpenConjectureStatuses {
		if cur, ok := o.State.OpenConjectureStatuses[k]; !ok || v == FrontierStatusOpenUnsolved && cur != FrontierStatusOpenUnsolved {
			o.State.OpenConjectureStatuses[k] = v
		}
	}
	o.State.Chronicle = append(o.State.Chronicle,
		fmt.Sprintf("merged with %s (fitness %g + %g)", other.State.SubjectName, fitSelf, fitOther))
	_ = o.Save()
	return o.Status()
}

// Teach uses the Elder teacher organ to seed a child organism with inherited steering and warmed traits.
func (o *GrowOrganism) Teach(subjectRoot, childStatePath string) (*GrowOrganism, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	if !o.grHasOrgan("teacher") {
		return nil, fmt.Errorf("teacher organ locked at form %s (requires Elder)", o.Form().Name)
	}
	child, err := AttachGrowOrganism(subjectRoot, childStatePath, o.State.Steering)
	if err != nil {
		return nil, err
	}
	avg := 0.1
	if len(o.State.Traits) > 0 {
		sum := 0.0
		for _, v := range o.State.Traits {
			sum += v
		}
		avg = sum / float64(len(o.State.Traits))
	}
	childCap := child.Form().Cap
	for k, v := range child.State.Traits {
		warm := math.Min(childCap, math.Max(v, avg*0.5))
		child.State.Traits[k] = grRound4(warm)
	}
	child.State.Lineage.Parent = o.State.SubjectName
	child.State.Chronicle = append(child.State.Chronicle,
		fmt.Sprintf("taught by %s (%s): inherited steering and lessons", o.State.SubjectName, o.Form().Name))
	if err := child.Save(); err != nil {
		return nil, err
	}
	return child, nil
}

func (o *GrowOrganism) grExportGrownLayer() ([]string, error) {
	grownDir := filepath.Join(o.State.SubjectRoot, "grown")
	skillsDir := filepath.Join(grownDir, "skills")
	if err := os.MkdirAll(skillsDir, 0o755); err != nil {
		return nil, fmt.Errorf("create grown skills dir: %w", err)
	}

	curForm := o.Form()
	grown := map[string]any{
		"subject":                  o.State.SubjectName,
		"stage_at_attach":          o.State.StageAtAttach,
		"final_form":               curForm.Name,
		"form_level":               o.State.FormLevel,
		"organs":                   curForm.Organs,
		"traits":                   o.State.Traits,
		"skills":                   o.State.Skills,
		"grown_skills":             o.State.GrownSkills,
		"steering":                 o.State.Steering,
		"growth_points":            o.State.GrowthPoints,
		"generation":               o.State.Generation,
		"experience_count":         len(o.State.Experience),
		"metamorphoses":            o.State.Metamorphoses,
		"chronicle":                o.State.Chronicle,
		"open_conjecture_statuses": o.State.OpenConjectureStatuses,
	}
	grownJSON, err := json.MarshalIndent(grown, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("marshal grown.json: %w", err)
	}
	if err := os.WriteFile(filepath.Join(grownDir, "grown.json"), append(grownJSON, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("write grown.json: %w", err)
	}
	exported := []string{"grown/grown.json"}

	var md strings.Builder
	fmt.Fprintf(&md, "# %s — grown layer\n\n", o.State.SubjectName)
	fmt.Fprintf(&md, "Grown by Grow from stage '%s' to form **%s** (%g growth points, %d scored uses, %d metamorphoses).\n\n",
		o.State.StageAtAttach, curForm.Name, o.State.GrowthPoints, len(o.State.Experience), len(o.State.Metamorphoses))
	md.WriteString("## Traits\n\n")
	for _, k := range grSortedKeysFloat(o.State.Traits) {
		fmt.Fprintf(&md, "- %s: %g\n", k, o.State.Traits[k])
	}
	md.WriteString("\n## Grown skills\n\n")
	if len(o.State.GrownSkills) == 0 {
		md.WriteString("- (none yet)\n")
	} else {
		for _, s := range o.State.GrownSkills {
			fmt.Fprintf(&md, "- %s\n", s)
		}
	}
	md.WriteString("\n## Open conjectures\n\n")
	openKeys := make([]string, 0, len(o.State.OpenConjectureStatuses))
	for k := range o.State.OpenConjectureStatuses {
		openKeys = append(openKeys, k)
	}
	sort.Strings(openKeys)
	for _, k := range openKeys {
		fmt.Fprintf(&md, "- %s: %s\n", k, o.State.OpenConjectureStatuses[k])
	}
	md.WriteString("\n## Chronicle\n\n")
	for _, c := range o.State.Chronicle {
		fmt.Fprintf(&md, "- %s\n", c)
	}
	if err := os.WriteFile(filepath.Join(grownDir, "GROWN.md"), []byte(md.String()), 0o644); err != nil {
		return nil, fmt.Errorf("write GROWN.md: %w", err)
	}
	exported = append(exported, "grown/GROWN.md")

	for _, skillName := range o.State.GrownSkills {
		sk := o.State.Skills[skillName]
		if sk == nil {
			continue
		}
		safe := grSafeFileName(skillName, false)
		rel := "grown/skills/" + safe + ".md"
		content := fmt.Sprintf("# Skill: %s\n\n- attempts: %d\n- successes: %d\n- average score: %g\n- strength: %g\n",
			skillName, sk.Attempts, sk.Successes, sk.AvgScore, sk.Strength)
		if err := os.WriteFile(filepath.Join(skillsDir, safe+".md"), []byte(content), 0o644); err != nil {
			return nil, fmt.Errorf("write %s: %w", rel, err)
		}
		exported = append(exported, rel)
	}
	return exported, nil
}

// Graft exports the additive grown/ layer into the subject without deleting organism state.
func (o *GrowOrganism) Graft() (*GrowDetachReport, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	exported, err := o.grExportGrownLayer()
	if err != nil {
		return nil, err
	}
	o.State.Chronicle = append(o.State.Chronicle, "grafted grown layer into the tool")
	if err := o.Save(); err != nil {
		return nil, err
	}
	return &GrowDetachReport{
		Detached:  false,
		Grafted:   true,
		KeptGrown: true,
		Exported:  exported,
		FinalForm: o.Form().Name,
	}, nil
}

// Detach removes Grow's state file. When keepGrown is true, the subject keeps its
// additive grown/ layer (grown.json, GROWN.md, skills/*.md) while originals remain byte-identical.
func (o *GrowOrganism) Detach(keepGrown bool) (*GrowDetachReport, error) {
	if o == nil || o.State == nil {
		return nil, errors.New("grow organism is nil")
	}
	grEnsureStateDefaults(o.State)
	var exported []string
	if keepGrown {
		var err error
		exported, err = o.grExportGrownLayer()
		if err != nil {
			return nil, err
		}
	}
	if err := os.Remove(o.StatePath); err != nil && !errors.Is(err, os.ErrNotExist) {
		return nil, fmt.Errorf("remove state file: %w", err)
	}
	return &GrowDetachReport{
		Detached:  true,
		Grafted:   false,
		KeptGrown: keepGrown,
		Exported:  exported,
		FinalForm: o.Form().Name,
	}, nil
}

// Status returns a compact summary of the organism's current state.
func (o *GrowOrganism) Status() GrowStatus {
	curForm := o.Form()
	traitsCopy := make(map[string]float64, len(o.State.Traits))
	for k, v := range o.State.Traits {
		traitsCopy[k] = v
	}
	steerCopy := make(map[string]float64, len(o.State.Steering))
	for k, v := range o.State.Steering {
		steerCopy[k] = v
	}
	invented := make([]string, 0, len(o.State.InventedSkills))
	for k := range o.State.InventedSkills {
		invented = append(invented, k)
	}
	sort.Strings(invented)
	openCopy := make(map[string]string, len(o.State.OpenConjectureStatuses))
	for k, v := range o.State.OpenConjectureStatuses {
		openCopy[k] = v
	}
	return GrowStatus{
		Subject:                o.State.SubjectName,
		Kind:                   o.State.SubjectKind,
		StageAtAttach:          o.State.StageAtAttach,
		Form:                   curForm.Name,
		FormLevel:              o.State.FormLevel,
		Organs:                 append([]string{}, curForm.Organs...),
		TraitCeiling:           curForm.Cap,
		Traits:                 traitsCopy,
		Steering:               steerCopy,
		GrowthPoints:           o.State.GrowthPoints,
		Generation:             o.State.Generation,
		Experience:             len(o.State.Experience),
		GrownSkills:            append([]string{}, o.State.GrownSkills...),
		InventedSkills:         invented,
		Fitness:                grFitness(o.State),
		Metamorphoses:          len(o.State.Metamorphoses),
		Stopped:                o.State.Stopped,
		OpenConjectureStatuses: openCopy,
	}
}

// RenderDashboardHTML renders a standalone dark-mode emerald HTML organism dashboard
// with all dynamic fields HTML-escaped and an explicit honest epistemic footer.
func (o *GrowOrganism) RenderDashboardHTML(outPath string) (string, error) {
	if o == nil || o.State == nil {
		return "", errors.New("grow organism is nil")
	}
	if strings.TrimSpace(outPath) == "" {
		return "", errors.New("dashboard output path is required")
	}
	grEnsureStateDefaults(o.State)
	st := o.Status()
	capVal := st.TraitCeiling
	if capVal <= 0 {
		capVal = 1.0
	}

	allOrgans := []string{"memory", "routes", "planner", "verifier", "inventor", "teacher"}
	var organPills strings.Builder
	for _, organ := range allOrgans {
		cls := "pill locked"
		if o.grHasOrgan(organ) {
			cls = "pill active"
		}
		fmt.Fprintf(&organPills, `<span class="%s">%s</span>`, cls, html.EscapeString(organ))
	}

	traitKeys := grSortedKeysFloat(o.State.Traits)
	sort.SliceStable(traitKeys, func(i, j int) bool {
		return o.State.Traits[traitKeys[i]] > o.State.Traits[traitKeys[j]]
	})
	var bars strings.Builder
	for _, k := range traitKeys {
		v := o.State.Traits[k]
		pct := math.Min(100, math.Max(0, (v/capVal)*100))
		fmt.Fprintf(&bars, `<div class="row"><span class="label">%s</span><div class="bar"><i style="width:%.0f%%"></i></div><b>%g</b></div>`,
			html.EscapeString(k), pct, v)
	}

	var steerPills strings.Builder
	for _, k := range grSortedKeysFloat(o.State.Steering) {
		fmt.Fprintf(&steerPills, `<span class="pill steer">%s: %.2f</span>`, html.EscapeString(k), o.State.Steering[k])
	}
	if steerPills.Len() == 0 {
		steerPills.WriteString(`<span class="muted">(none)</span>`)
	}

	var skillItems strings.Builder
	if len(o.State.GrownSkills) == 0 {
		skillItems.WriteString(`<li class="muted">(none promoted yet)</li>`)
	} else {
		for _, s := range o.State.GrownSkills {
			fmt.Fprintf(&skillItems, `<li>%s</li>`, html.EscapeString(s))
		}
	}

	openKeys := make([]string, 0, len(o.State.OpenConjectureStatuses))
	for k := range o.State.OpenConjectureStatuses {
		openKeys = append(openKeys, k)
	}
	sort.Strings(openKeys)
	var openBadges strings.Builder
	for _, k := range openKeys {
		status := o.State.OpenConjectureStatuses[k]
		fmt.Fprintf(&openBadges, `<span class="pill open">%s: %s</span>`, html.EscapeString(k), html.EscapeString(status))
	}

	var wallItems strings.Builder
	if len(o.State.Walls) == 0 {
		wallItems.WriteString(`<li class="muted">(no walls recorded)</li>`)
	} else {
		for i := len(o.State.Walls) - 1; i >= 0; i-- {
			w := o.State.Walls[i]
			fmt.Fprintf(&wallItems, `<li><strong>%s</strong> — %s</li>`,
				html.EscapeString(w.Outcome), html.EscapeString(w.Reason))
		}
	}

	var chronItems strings.Builder
	start := max(0, len(o.State.Chronicle)-grChronicleTail)
	for i := len(o.State.Chronicle) - 1; i >= start; i-- {
		fmt.Fprintf(&chronItems, `<li>%s</li>`, html.EscapeString(o.State.Chronicle[i]))
	}

	runState := "growing"
	runCls := "badge live"
	if o.State.Stopped {
		runState = "STOPPED"
		runCls = "badge stopped"
	}

	page := fmt.Sprintf(`<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Grow — %s</title>
<style>
:root{color-scheme:dark}
body{font-family:system-ui,-apple-system,sans-serif;background:#0d1512;color:#e8f5ec;margin:0;padding:2rem;line-height:1.45}
.wrap{max-width:960px;margin:0 auto}
header{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:1rem;border-bottom:1px solid #1d2f24;padding-bottom:1rem;margin-bottom:1.5rem}
h1{margin:0;font-size:1.75rem}
h2{margin:1.5rem 0 .6rem;font-size:1.1rem;color:#b7e26b;letter-spacing:.02em}
.sub{color:#9fc7ab;margin:.3rem 0 0;font-size:.95rem}
.badge{display:inline-block;padding:.25rem .65rem;border-radius:999px;font-size:.82rem;font-weight:600;border:1px solid #2e4d3a;background:#16241c}
.badge.form{border-color:#3fae6a;color:#b7e26b}
.badge.live{color:#7ee787;border-color:#2f6f46}
.badge.stopped{color:#ff9b9b;border-color:#6b2e2e;background:#291616}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(130px,1fr));gap:.75rem;margin:1rem 0}
.card{background:#121e18;border:1px solid #1d2f24;border-radius:10px;padding:.75rem .9rem}
.card .k{font-size:.75rem;color:#9fc7ab;text-transform:uppercase;letter-spacing:.04em}
.card .v{font-size:1.25rem;font-weight:700;margin-top:.2rem}
.pills{display:flex;flex-wrap:wrap;gap:.45rem}
.pill{padding:.22rem .6rem;border-radius:999px;font-size:.82rem;border:1px solid #1d2f24}
.pill.active{background:#183324;border-color:#3fae6a;color:#c9f0d7}
.pill.locked{background:#111915;color:#637a6c;border-style:dashed}
.pill.steer{background:#152620;border-color:#2e5a42;color:#b7e26b}
.pill.open{background:#2a2214;border-color:#8a6a2a;color:#f2cc60}
.row{display:flex;gap:1rem;align-items:center;margin:.4rem 0}
.row .label{width:200px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:.9rem}
.bar{background:#1d2f24;height:14px;flex:1;border-radius:7px;overflow:hidden}
.bar i{display:block;height:100%%;background:linear-gradient(90deg,#3fae6a,#b7e26b)}
.row b{width:56px;text-align:right;font-variant-numeric:tabular-nums;font-size:.9rem}
ul{margin:.4rem 0;padding-left:1.2rem}
li{margin:.25rem 0;font-size:.92rem}
.muted{color:#789282}
footer{margin-top:2rem;padding-top:1rem;border-top:1px solid #1d2f24;color:#8bb097;font-size:.82rem}
</style>
</head>
<body>
<div class="wrap">
<header>
  <div>
    <h1>Grow — %s</h1>
    <p class="sub">stage at attach: <b>%s</b> · kind: %s · %d files · %d lines</p>
  </div>
  <div class="pills">
    <span class="badge form">Form %d: %s (cap %g)</span>
    <span class="%s">%s</span>
  </div>
</header>
<section class="stats">
  <div class="card"><div class="k">Growth Points</div><div class="v">%g</div></div>
  <div class="card"><div class="k">Generation</div><div class="v">%d</div></div>
  <div class="card"><div class="k">Experience</div><div class="v">%d</div></div>
  <div class="card"><div class="k">Metamorphoses</div><div class="v">%d</div></div>
  <div class="card"><div class="k">Fitness</div><div class="v">%g</div></div>
  <div class="card"><div class="k">Walls</div><div class="v">%d</div></div>
</section>
<h2>Organs</h2>
<div class="pills">%s</div>
<h2>Traits (ceiling %g)</h2>
%s
<h2>Steering</h2>
<div class="pills">%s</div>
<h2>Grown Skills</h2>
<ul>%s</ul>
<h2>Open Conjectures</h2>
<div class="pills">%s</div>
<h2>Walls &amp; Metamorphoses</h2>
<ul>%s</ul>
<h2>Chronicle</h2>
<ul>%s</ul>
<footer>
  Honest scope: Grow is a non-destructive organism shell (traits, skills, routes, memory, walls, metamorphoses, dashboard) around the subject. It is NOT model-weight training, and it never modifies original subject files or replaces Lean 4 kernel verification. Open conjectures remain OPEN_UNSOLVED until a full kernel-verified proof exists.
</footer>
</div>
</body>
</html>
`,
		html.EscapeString(st.Subject),
		html.EscapeString(st.Subject),
		html.EscapeString(st.StageAtAttach),
		html.EscapeString(st.Kind),
		o.State.Scan.FileCount,
		o.State.Scan.TotalLines,
		st.FormLevel,
		html.EscapeString(st.Form),
		capVal,
		runCls,
		html.EscapeString(runState),
		st.GrowthPoints,
		st.Generation,
		st.Experience,
		st.Metamorphoses,
		st.Fitness,
		len(o.State.Walls),
		organPills.String(),
		capVal,
		bars.String(),
		steerPills.String(),
		skillItems.String(),
		openBadges.String(),
		wallItems.String(),
		chronItems.String(),
	)

	absOut, err := filepath.Abs(outPath)
	if err != nil {
		return "", fmt.Errorf("resolve dashboard path: %w", err)
	}
	if err := grWriteFileAtomic(absOut, []byte(page)); err != nil {
		return "", err
	}
	return absOut, nil
}

// RunNoetherGrowLifecycleDemo runs a full non-destructive Sprout -> Elder lifecycle
// demo against subjectRoot, writing state, snapshot, fork, dashboard HTML, and report
// strictly into outDir without modifying subjectRoot.
func RunNoetherGrowLifecycleDemo(subjectRoot, outDir string) (*GrowDemoReport, error) {
	started := time.Now()
	if strings.TrimSpace(outDir) == "" {
		return nil, errors.New("output directory is required")
	}
	absOut, err := filepath.Abs(outDir)
	if err != nil {
		return nil, fmt.Errorf("resolve out dir: %w", err)
	}
	if err := os.MkdirAll(absOut, 0o755); err != nil {
		return nil, fmt.Errorf("create out dir: %w", err)
	}

	beforeScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, err
	}
	statePath := filepath.Join(absOut, "state.json")
	org, err := AttachGrowOrganism(beforeScan.Root, statePath, map[string]float64{
		"quality":            2.0,
		"reliability":        1.0,
		"lean4_proof_search": 1.5,
		"covering_synthesis": 1.5,
	})
	if err != nil {
		return nil, err
	}

	logLines := []string{
		fmt.Sprintf("attached: %s at stage '%s' (%d files, %d lines, %d go funcs, %d lean decls), form %s",
			beforeScan.Name, beforeScan.Stage, beforeScan.FileCount, beforeScan.TotalLines, beforeScan.GoFuncs, beforeScan.LeanDecls, org.Form().Name),
	}

	milestones := []struct {
		task  string
		score float64
		tags  []string
		reps  int
	}{
		{"mordell_erdos_straus_834_of_840", 0.95, []string{"covering_synthesis", "lean4_proof_search", "quality"}, 5},
		{"collatz_terras_1024", 0.92, []string{"covering_synthesis", "reliability"}, 6},
		{"lean_pilot_v26", 0.90, []string{"lean4_proof_search", "expert_iteration_rlvr"}, 6},
		{"concept_invention_v25_5", 0.88, []string{"concept_invention", "proof_dag_compression"}, 8},
	}
	for _, m := range milestones {
		for i := 0; i < m.reps; i++ {
			if _, err := org.Observe(m.task, m.score, m.tags, nil); err != nil {
				return nil, err
			}
		}
		logLines = append(logLines, fmt.Sprintf("milestone: %s x%d (score %.2f) -> growth %g", m.task, m.reps, m.score, org.State.GrowthPoints))
	}

	if _, err := org.Run(5); err != nil {
		return nil, err
	}
	logLines = append(logLines, fmt.Sprintf("existed 5 heartbeats: generation %d, growth %g", org.State.Generation, org.State.GrowthPoints))

	openWalls := []struct {
		task string
		tags []string
	}{
		{"erdos_straus_6_mod_840_wall", []string{"erdos_straus_frontier", "covering_synthesis"}},
		{"collatz_64_mod_1024_wall", []string{"collatz_frontier", "reliability"}},
	}
	failBool := false
	wallIdx := 0
	for org.State.FormLevel < len(GrowForms) {
		w := openWalls[wallIdx%len(openWalls)]
		wallIdx++
		var meta *GrowMetamorphosisRecord
		for i := 0; i < WallFailureStreak; i++ {
			rep, err := org.Observe(w.task, 0.1, w.tags, &failBool)
			if err != nil {
				return nil, err
			}
			if rep.Metamorphosis != nil {
				meta = rep.Metamorphosis
			}
		}
		if meta == nil {
			return nil, fmt.Errorf("expected autonomous metamorphosis on wall %s", w.task)
		}
		if meta.RolledBack {
			return nil, fmt.Errorf("unexpected metamorphosis rollback on wall %s", w.task)
		}
		logLines = append(logLines, fmt.Sprintf("wall %s -> METAMORPHOSIS %s -> %s (new organs %v, subject untouched=%v)",
			w.task, meta.From, meta.To, meta.NewOrgans, meta.SubjectUntouched))
	}

	// Ensure open conjectures stay strictly OPEN_UNSOLVED.
	org.State.OpenConjectureStatuses = grDefaultOpenStatuses()
	if err := org.Save(); err != nil {
		return nil, err
	}

	plan := org.Plan()
	logLines = append(logLines, fmt.Sprintf("planner (%s): %d ordered steps", plan.Form, len(plan.Steps)))

	snapPath, err := org.Snapshot("elder-milestone")
	if err != nil {
		return nil, err
	}
	logLines = append(logLines, "snapshot saved: "+snapPath)

	forkPath := filepath.Join(absOut, "fork-state.json")
	forked, err := org.Fork(forkPath, 0.05, 42)
	if err != nil {
		return nil, err
	}
	logLines = append(logLines, fmt.Sprintf("forked child (seed 42): form %s, fitness %g", forked.Form().Name, forked.Status().Fitness))

	dashPath, err := org.RenderDashboardHTML(filepath.Join(absOut, "dashboard.html"))
	if err != nil {
		return nil, err
	}
	logLines = append(logLines, "dashboard rendered: "+dashPath)

	afterScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, err
	}
	untouched := beforeScan.Fingerprint == afterScan.Fingerprint
	logLines = append(logLines, fmt.Sprintf("subject SHA-256 fingerprint unchanged: %v", untouched))

	st := org.Status()
	report := &GrowDemoReport{
		Subject:                beforeScan.Name,
		StageAtAttach:          st.StageAtAttach,
		FileCount:              beforeScan.FileCount,
		TotalLines:             beforeScan.TotalLines,
		GoFuncs:                beforeScan.GoFuncs,
		GoTypes:                beforeScan.GoTypes,
		LeanDecls:              beforeScan.LeanDecls,
		FinalForm:              st.Form,
		FormLevel:              st.FormLevel,
		Organs:                 st.Organs,
		Metamorphoses:          st.Metamorphoses,
		GrowthPoints:           st.GrowthPoints,
		ExperienceCount:        st.Experience,
		Generation:             st.Generation,
		GrownSkills:            st.GrownSkills,
		Walls:                  len(org.State.Walls),
		OriginalUntouched:      untouched,
		FingerprintBefore:      beforeScan.Fingerprint,
		FingerprintAfter:       afterScan.Fingerprint,
		OpenConjectureStatuses: st.OpenConjectureStatuses,
		DashboardPath:          dashPath,
		StatePath:              statePath,
		SnapshotPath:           snapPath,
		ForkStatePath:          forkPath,
		PlanSteps:              plan.Steps,
		Log:                    logLines,
		WallTimeMs:             time.Since(started).Milliseconds(),
		EpistemicNote:          "Grow is a non-destructive organism shell (traits, skills, routes, memory, walls, metamorphoses, dashboard) around Noether. It is NOT model-weight training, never modifies original subject files, never replaces Lean 4 kernel verification, and keeps open conjectures OPEN_UNSOLVED.",
	}

	reportBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("marshal demo report: %w", err)
	}
	if err := grWriteFileAtomic(filepath.Join(absOut, "grow_demo_report.json"), append(reportBytes, '\n')); err != nil {
		return nil, err
	}
	return report, nil
}
