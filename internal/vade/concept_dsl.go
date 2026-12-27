package vade

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"
)

// ConceptKind classifies the mathematical role of an invented concept.
type ConceptKind string

const (
	ConceptKindPredicate  ConceptKind = "predicate"
	ConceptKindInvariant  ConceptKind = "invariant"
	ConceptKindPotential  ConceptKind = "potential"
	ConceptKindRelation   ConceptKind = "relation"
	ConceptKindCombinator ConceptKind = "combinator"
)

// Rejection codes emitted by the Concept DSL validation, elaboration,
// triviality, consistency, novelty, and utility gates.
const (
	ConceptRejectSyntax         = "REJECT_SYNTAX"
	ConceptRejectForbiddenToken = "REJECT_FORBIDDEN_TOKEN"
	ConceptRejectElab           = "REJECT_ELAB"
	ConceptRejectAxiom          = "REJECT_AXIOM"
	ConceptRejectTrivial        = "REJECT_TRIVIAL"
	ConceptRejectInconsistent   = "REJECT_INCONSISTENT"
	ConceptRejectLowNovelty     = "REJECT_LOW_NOVELTY"
	ConceptRejectLowUtility     = "REJECT_LOW_UTILITY"
)

// ConceptParam describes a single typed parameter of a candidate concept.
// Only pure-core Lean 4 types in {Nat, Int, Bool, List Nat} are allowlisted.
type ConceptParam struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

// ConceptExample specifies a positive or negative witness for a candidate
// concept. For Prop/Bool concepts, Expr is the proposition or equality to
// verify (NonExamples are negated as `¬ (<Expr>)` unless already negated).
// For value-returning concepts (Nat, Int, List Nat), Expr is an equality
// `f args = val` and ExpectedValue holds the normalized RHS value so distinct
// outputs can be verified without spoofing.
type ConceptExample struct {
	ID            string `json:"id"`
	Expr          string `json:"expr"`
	ProofHint     string `json:"proof_hint,omitempty"`
	ExpectedValue string `json:"expected_value,omitempty"`
}

// ConceptCharLemma specifies a characterization theorem about a candidate
// concept that must compile cleanly in pure-core Lean 4, pass `#print axioms`,
// and satisfy ValidateSoundnessGate.
type ConceptCharLemma struct {
	Name      string `json:"name"`
	Statement string `json:"statement"`
	ProofBody string `json:"proof_body"`
}

// ConceptCandidate represents a proposed mathematical concept together with its
// witnesses and characterization lemmas.
type ConceptCandidate struct {
	ID          string             `json:"id"`
	Name        string             `json:"name"`
	Kind        ConceptKind        `json:"kind"`
	Params      []ConceptParam     `json:"params"`
	ReturnType  string             `json:"return_type"`
	Body        string             `json:"body"`
	Examples    []ConceptExample   `json:"examples,omitempty"`
	NonExamples []ConceptExample   `json:"non_examples,omitempty"`
	CharLemmas  []ConceptCharLemma `json:"char_lemmas,omitempty"`
	Notes       string             `json:"notes,omitempty"`
}

// ConceptVerifyOptions configures Lean 4 verification for candidate concepts.
type ConceptVerifyOptions struct {
	LeanBin string        `json:"lean_bin,omitempty"`
	LakeDir string        `json:"lake_dir,omitempty"`
	Timeout time.Duration `json:"timeout,omitempty"`
}

// ConceptElabResult reports the result of elaborating and axiom-auditing a
// candidate concept definition in Lean 4.
type ConceptElabResult struct {
	Passed          bool     `json:"passed"`
	ModuleSource    string   `json:"module_source,omitempty"`
	Axioms          []string `json:"axioms,omitempty"`
	SoundnessPassed bool     `json:"soundness_passed"`
	RejectReason    string   `json:"reject_reason,omitempty"`
	LeanOutput      string   `json:"lean_output,omitempty"`
}

// ConceptFilterResult reports the result of checking examples, non-examples,
// triviality bounds, and characterization lemmas for a candidate concept.
type ConceptFilterResult struct {
	Passed              bool   `json:"passed"`
	VerifiedExamples    int    `json:"verified_examples"`
	VerifiedNonExamples int    `json:"verified_non_examples"`
	DistinctOutputs     int    `json:"distinct_outputs"`
	VerifiedCharLemmas  int    `json:"verified_char_lemmas"`
	RejectCode          string `json:"reject_code,omitempty"`
	RejectReason        string `json:"reject_reason,omitempty"`
}

// ConceptRegistryEntry is a single tamper-evident, SHA-256 hash-chained record
// of a promoted concept in a ConceptRegistry JSONL log.
type ConceptRegistryEntry struct {
	Seq          int              `json:"seq"`
	Timestamp    string           `json:"timestamp"`
	Concept      ConceptCandidate `json:"concept"`
	UtilityScore float64          `json:"utility_score"`
	NoveltyScore float64          `json:"novelty_score"`
	PrevHash     string           `json:"prev_hash"`
	EntryHash    string           `json:"entry_hash"`
}

// ConceptRegistry is a mutex-protected, append-only SHA-256 hash-chained JSONL
// registry of promoted concepts.
type ConceptRegistry struct {
	mu       sync.RWMutex
	path     string
	seq      int
	lastHash string
	entries  []ConceptRegistryEntry
}

var (
	cdIdentRe      = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
	cdTokenIdentRe = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)
	cdShingleTokRe = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*|[0-9]+|:=|=>|->|<=|>=|!=|≠|≤|≥|∧|∨|¬|∀|∃|[^\sA-Za-z0-9_]`)
	cdAllowedKinds = map[ConceptKind]bool{
		ConceptKindPredicate:  true,
		ConceptKindInvariant:  true,
		ConceptKindPotential:  true,
		ConceptKindRelation:   true,
		ConceptKindCombinator: true,
	}
	cdAllowedParamTypes = map[string]bool{
		"Nat":      true,
		"Int":      true,
		"Bool":     true,
		"List Nat": true,
	}
	cdAllowedReturnTypes = map[string]bool{
		"Prop":     true,
		"Bool":     true,
		"Nat":      true,
		"Int":      true,
		"List Nat": true,
	}
	cdForbiddenTokens = map[string]bool{
		"axiom":          true,
		"sorry":          true,
		"sorryAx":        true,
		"admit":          true,
		"partial":        true,
		"unsafe":         true,
		"noncomputable":  true,
		"native_decide":  true,
		"ofReduceBool":   true,
		"trustCompiler":  true,
		"implemented_by": true,
		"extern":         true,
		"macro":          true,
		"elab":           true,
		"syntax":         true,
		"import":         true,
		"open":           true,
		"set_option":     true,
	}
)

// ValidateConceptSyntax validates identifier names, allowlisted pure-core Lean
// types, non-empty body, and strictly rejects forbidden Lean keywords/tokens
// across Body, Examples, NonExamples, and CharLemmas.
func ValidateConceptSyntax(cand ConceptCandidate) (string, error) {
	name := strings.TrimSpace(cand.Name)
	if name == "" || !cdIdentRe.MatchString(name) {
		return ConceptRejectSyntax, fmt.Errorf("invalid concept name %q", cand.Name)
	}
	if cdForbiddenTokens[name] {
		return ConceptRejectForbiddenToken, fmt.Errorf("concept name %q is a forbidden Lean token", name)
	}
	if !cdAllowedKinds[cand.Kind] {
		return ConceptRejectSyntax, fmt.Errorf("unsupported concept kind %q", cand.Kind)
	}

	retType := cdNormalizeType(cand.ReturnType)
	if !cdAllowedReturnTypes[retType] {
		return ConceptRejectSyntax, fmt.Errorf("disallowed return type %q", cand.ReturnType)
	}

	seenParams := make(map[string]bool, len(cand.Params))
	for i, p := range cand.Params {
		pName := strings.TrimSpace(p.Name)
		if pName == "" || !cdIdentRe.MatchString(pName) {
			return ConceptRejectSyntax, fmt.Errorf("param[%d] has invalid name %q", i, p.Name)
		}
		if cdForbiddenTokens[pName] {
			return ConceptRejectForbiddenToken, fmt.Errorf("param[%d] name %q is a forbidden Lean token", i, pName)
		}
		if pName == name {
			return ConceptRejectSyntax, fmt.Errorf("param[%d] %q shadows concept name", i, pName)
		}
		if seenParams[pName] {
			return ConceptRejectSyntax, fmt.Errorf("duplicate param name %q", pName)
		}
		seenParams[pName] = true

		pType := cdNormalizeType(p.Type)
		if !cdAllowedParamTypes[pType] {
			return ConceptRejectSyntax, fmt.Errorf("param %q has disallowed type %q", pName, p.Type)
		}
	}

	if strings.TrimSpace(cand.Body) == "" {
		return ConceptRejectSyntax, errors.New("concept body is empty")
	}
	if code, err := cdCheckTextForbidden("body", cand.Body); err != nil {
		return code, err
	}

	for i, ex := range cand.Examples {
		if strings.TrimSpace(ex.Expr) == "" {
			return ConceptRejectSyntax, fmt.Errorf("example[%d] expr is empty", i)
		}
		if code, err := cdCheckTextForbidden(fmt.Sprintf("example[%d].expr", i), ex.Expr); err != nil {
			return code, err
		}
		if strings.TrimSpace(ex.ProofHint) != "" {
			if code, err := cdCheckTextForbidden(fmt.Sprintf("example[%d].proof_hint", i), ex.ProofHint); err != nil {
				return code, err
			}
		}
		if strings.TrimSpace(ex.ExpectedValue) != "" {
			if code, err := cdCheckTextForbidden(fmt.Sprintf("example[%d].expected_value", i), ex.ExpectedValue); err != nil {
				return code, err
			}
		}
	}

	for i, ex := range cand.NonExamples {
		if strings.TrimSpace(ex.Expr) == "" {
			return ConceptRejectSyntax, fmt.Errorf("non_example[%d] expr is empty", i)
		}
		if code, err := cdCheckTextForbidden(fmt.Sprintf("non_example[%d].expr", i), ex.Expr); err != nil {
			return code, err
		}
		if strings.TrimSpace(ex.ProofHint) != "" {
			if code, err := cdCheckTextForbidden(fmt.Sprintf("non_example[%d].proof_hint", i), ex.ProofHint); err != nil {
				return code, err
			}
		}
		if strings.TrimSpace(ex.ExpectedValue) != "" {
			if code, err := cdCheckTextForbidden(fmt.Sprintf("non_example[%d].expected_value", i), ex.ExpectedValue); err != nil {
				return code, err
			}
		}
	}

	seenLemmas := make(map[string]bool, len(cand.CharLemmas))
	for i, lem := range cand.CharLemmas {
		lName := strings.TrimSpace(lem.Name)
		if lName == "" || !cdIdentRe.MatchString(lName) {
			return ConceptRejectSyntax, fmt.Errorf("char_lemma[%d] has invalid name %q", i, lem.Name)
		}
		if cdForbiddenTokens[lName] {
			return ConceptRejectForbiddenToken, fmt.Errorf("char_lemma[%d] name %q is a forbidden Lean token", i, lName)
		}
		if lName == name {
			return ConceptRejectSyntax, fmt.Errorf("char_lemma[%d] %q collides with concept name", i, lName)
		}
		if seenLemmas[lName] {
			return ConceptRejectSyntax, fmt.Errorf("duplicate char_lemma name %q", lName)
		}
		seenLemmas[lName] = true

		if strings.TrimSpace(lem.Statement) == "" {
			return ConceptRejectSyntax, fmt.Errorf("char_lemma %q has empty statement", lName)
		}
		if strings.TrimSpace(lem.ProofBody) == "" {
			return ConceptRejectSyntax, fmt.Errorf("char_lemma %q has empty proof_body", lName)
		}
		if code, err := cdCheckTextForbidden(fmt.Sprintf("char_lemma[%s].statement", lName), lem.Statement); err != nil {
			return code, err
		}
		if code, err := cdCheckTextForbidden(fmt.Sprintf("char_lemma[%s].proof_body", lName), lem.ProofBody); err != nil {
			return code, err
		}
	}

	return "", nil
}

// RenderConceptLeanModule renders an isolated pure-core Lean 4 module for cand
// inside `namespace NoetherConcept_<sanitized>`, including `#print axioms` for
// the definition and (when includeCharLemmas is true) for every characterization
// lemma.
func RenderConceptLeanModule(cand ConceptCandidate, includeCharLemmas bool) (string, error) {
	if _, err := ValidateConceptSyntax(cand); err != nil {
		return "", err
	}
	ns := cdConceptNamespace(cand.Name)
	var b strings.Builder
	fmt.Fprintf(&b, "namespace %s\n\n", ns)
	b.WriteString(cdRenderConceptDef(cand))
	fmt.Fprintf(&b, "\n#print axioms %s.%s\n", ns, strings.TrimSpace(cand.Name))
	if includeCharLemmas {
		for _, lem := range cand.CharLemmas {
			b.WriteString("\n")
			b.WriteString(cdRenderCharLemma(lem))
			fmt.Fprintf(&b, "\n#print axioms %s.%s\n", ns, strings.TrimSpace(lem.Name))
		}
	}
	fmt.Fprintf(&b, "\nend %s\n", ns)
	return b.String(), nil
}

// VerifyConceptElaboration validates syntax, renders the isolated Lean 4 module
// in an ephemeral temporary directory, checks elaboration via
// RunLeanCheckWithLeanPathContext, and audits `#print axioms` via
// VerifyLeanAxiomOutput.
func VerifyConceptElaboration(ctx context.Context, cand ConceptCandidate, opts ConceptVerifyOptions) (ConceptElabResult, error) {
	var res ConceptElabResult
	if code, err := ValidateConceptSyntax(cand); err != nil {
		res.RejectReason = fmt.Sprintf("%s: %v", code, err)
		return res, nil
	}

	modSrc, err := RenderConceptLeanModule(cand, false)
	if err != nil {
		res.RejectReason = fmt.Sprintf("%s: %v", ConceptRejectSyntax, err)
		return res, nil
	}
	res.ModuleSource = modSrc

	leanBin, err := cdResolveLeanBin(opts.LeanBin)
	if err != nil {
		return res, err
	}

	runCtx := ctx
	if runCtx == nil {
		runCtx = context.Background()
	}
	var cancel context.CancelFunc
	if opts.Timeout > 0 {
		runCtx, cancel = context.WithTimeout(runCtx, opts.Timeout)
		defer cancel()
	}

	tmpDir, err := os.MkdirTemp("", "noether-concept-*")
	if err != nil {
		return res, fmt.Errorf("vade: create concept temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	leanPath := filepath.Join(tmpDir, "concept.lean")
	if err := os.WriteFile(leanPath, []byte(modSrc), 0o644); err != nil {
		return res, fmt.Errorf("vade: write concept lean file: %w", err)
	}

	out, runErr := RunLeanCheckWithLeanPathContext(runCtx, leanBin, leanPath, "", opts.LakeDir)
	res.LeanOutput = out
	if runErr != nil {
		rejectCode := ConceptRejectElab
		errStr := runErr.Error()
		if !strings.Contains(out, "error:") && !strings.Contains(errStr, "error:") &&
			(strings.Contains(errStr, "axiom") || strings.Contains(errStr, "sorryAx") || strings.Contains(errStr, "ofReduceBool") || strings.Contains(errStr, "trustCompiler")) {
			rejectCode = ConceptRejectAxiom
		}
		res.RejectReason = fmt.Sprintf("%s: %v", rejectCode, runErr)
		return res, nil
	}

	qualName := cdConceptNamespace(cand.Name) + "." + strings.TrimSpace(cand.Name)
	axiomLine, axErr := VerifyLeanAxiomOutput(out, qualName)
	if axErr != nil {
		res.RejectReason = fmt.Sprintf("%s: %v", ConceptRejectAxiom, axErr)
		return res, nil
	}

	res.Axioms = cdParseAxioms(axiomLine)
	res.Passed = true
	res.SoundnessPassed = true
	return res, nil
}

// VerifyConceptExamplesAndTriviality verifies positive examples, negative
// non-examples, triviality bounds, and characterization lemmas in an ephemeral
// temporary directory (leaving zero global state).
//
// Example verification convention:
//   - Positive `Examples`: verified as `example : <Expr> := by <ProofHint>`
//     (defaulting ProofHint to `decide` when empty).
//   - Negative `NonExamples`: verified as `example : ¬ (<Expr>) := by <ProofHint>`
//     unless `Expr` already starts with `¬` or `Not `, in which case it is
//     verified directly as `example : <Expr> := by <ProofHint>`.
//   - Triviality bounds:
//   - `Prop` / `Bool`: requires VerifiedExamples >= 1 AND VerifiedNonExamples >= 1.
//   - `Nat` / `Int` / `List Nat`: requires VerifiedExamples >= 2 AND DistinctOutputs >= 2.
//   - Characterization lemmas: every lemma in `CharLemmas` must compile cleanly
//     in Lean 4, pass `#print axioms` (VerifyLeanAxiomOutput), and satisfy
//     ValidateSoundnessGate.
func VerifyConceptExamplesAndTriviality(ctx context.Context, cand ConceptCandidate, opts ConceptVerifyOptions) (ConceptFilterResult, error) {
	var res ConceptFilterResult
	if code, err := ValidateConceptSyntax(cand); err != nil {
		res.RejectCode = code
		res.RejectReason = err.Error()
		return res, nil
	}

	leanBin, err := cdResolveLeanBin(opts.LeanBin)
	if err != nil {
		return res, err
	}

	runCtx := ctx
	if runCtx == nil {
		runCtx = context.Background()
	}
	var cancel context.CancelFunc
	if opts.Timeout > 0 {
		runCtx, cancel = context.WithTimeout(runCtx, opts.Timeout)
		defer cancel()
	}

	tmpDir, err := os.MkdirTemp("", "noether-concept-filter-*")
	if err != nil {
		return res, fmt.Errorf("vade: create concept filter temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	ns := cdConceptNamespace(cand.Name)
	defSrc := cdRenderConceptDef(cand)
	retType := cdNormalizeType(cand.ReturnType)
	isValueReturning := retType == "Nat" || retType == "Int" || retType == "List Nat"
	distinctVals := make(map[string]bool)

	// 1. Verify positive examples.
	for i, ex := range cand.Examples {
		hint := strings.TrimSpace(ex.ProofHint)
		if hint == "" {
			hint = "decide"
		}
		exSrc := fmt.Sprintf("namespace %s\n\n%s\nexample : %s := by\n%s\n\nend %s\n",
			ns, defSrc, strings.TrimSpace(ex.Expr), cdIndentLines(hint, "  "), ns)
		exPath := filepath.Join(tmpDir, fmt.Sprintf("ex_%d.lean", i))
		if err := os.WriteFile(exPath, []byte(exSrc), 0o644); err != nil {
			return res, fmt.Errorf("vade: write example file: %w", err)
		}
		if _, runErr := RunLeanCheckWithLeanPathContext(runCtx, leanBin, exPath, "", opts.LakeDir); runErr != nil {
			continue
		}
		if isValueReturning {
			rhs, ok := cdExtractEquationRHS(ex.Expr)
			if !ok {
				continue
			}
			expNorm := cdNormalizeValue(ex.ExpectedValue)
			if expNorm != "" && expNorm != rhs {
				continue
			}
			distinctVals[rhs] = true
		}
		res.VerifiedExamples++
	}
	res.DistinctOutputs = len(distinctVals)

	// 2. Verify negative non-examples.
	for i, ex := range cand.NonExamples {
		hint := strings.TrimSpace(ex.ProofHint)
		if hint == "" {
			hint = "decide"
		}
		goal := cdFormatNonExampleGoal(ex.Expr)
		exSrc := fmt.Sprintf("namespace %s\n\n%s\nexample : %s := by\n%s\n\nend %s\n",
			ns, defSrc, goal, cdIndentLines(hint, "  "), ns)
		exPath := filepath.Join(tmpDir, fmt.Sprintf("nonex_%d.lean", i))
		if err := os.WriteFile(exPath, []byte(exSrc), 0o644); err != nil {
			return res, fmt.Errorf("vade: write non-example file: %w", err)
		}
		if _, runErr := RunLeanCheckWithLeanPathContext(runCtx, leanBin, exPath, "", opts.LakeDir); runErr != nil {
			continue
		}
		res.VerifiedNonExamples++
	}

	// 3. Enforce triviality filter.
	if retType == "Prop" || retType == "Bool" {
		if res.VerifiedExamples < 1 || res.VerifiedNonExamples < 1 {
			res.RejectCode = ConceptRejectTrivial
			res.RejectReason = fmt.Sprintf("trivial %s concept: verified_examples=%d (need >=1), verified_non_examples=%d (need >=1)",
				retType, res.VerifiedExamples, res.VerifiedNonExamples)
			return res, nil
		}
	} else {
		if res.VerifiedExamples < 2 || res.DistinctOutputs < 2 {
			res.RejectCode = ConceptRejectTrivial
			res.RejectReason = fmt.Sprintf("trivial %s concept: verified_examples=%d (need >=2), distinct_outputs=%d (need >=2)",
				retType, res.VerifiedExamples, res.DistinctOutputs)
			return res, nil
		}
	}

	// 4. Verify all characterization lemmas with Lean 4, `#print axioms`, and ValidateSoundnessGate.
	if len(cand.CharLemmas) > 0 {
		trajPath := filepath.Join(tmpDir, "char_lemmas_traj.jsonl")
		trajStore, err := OpenTrajectoryStore(trajPath)
		if err != nil {
			return res, fmt.Errorf("vade: open ephemeral trajectory store: %w", err)
		}
		toolchainID := cdDetectToolchainID(runCtx, leanBin)

		var priorLemmas strings.Builder
		for i, lem := range cand.CharLemmas {
			lemName := strings.TrimSpace(lem.Name)
			qualLem := ns + "." + lemName
			lemCode := cdRenderCharLemma(lem)
			var mod strings.Builder
			fmt.Fprintf(&mod, "namespace %s\n\n%s", ns, defSrc)
			if priorLemmas.Len() > 0 {
				mod.WriteString("\n")
				mod.WriteString(priorLemmas.String())
			}
			mod.WriteString("\n")
			mod.WriteString(lemCode)
			fmt.Fprintf(&mod, "\nend %s\n", ns)

			lemPath := filepath.Join(tmpDir, fmt.Sprintf("char_%d_%s.lean", i, lemName))
			if err := os.WriteFile(lemPath, []byte(mod.String()), 0o644); err != nil {
				return res, fmt.Errorf("vade: write char lemma file: %w", err)
			}

			start := time.Now()
			axiomLine, runErr := RunLeanCheckWithLeanPathContext(runCtx, leanBin, lemPath, qualLem, opts.LakeDir)
			elapsedMs := time.Since(start).Milliseconds()
			if runErr != nil {
				res.RejectCode = ConceptRejectInconsistent
				res.RejectReason = fmt.Sprintf("characterization lemma %q failed Lean check: %v", lemName, runErr)
				return res, nil
			}
			if _, axErr := VerifyLeanAxiomOutput(axiomLine, qualLem); axErr != nil {
				res.RejectCode = ConceptRejectInconsistent
				res.RejectReason = fmt.Sprintf("characterization lemma %q failed axiom audit: %v", lemName, axErr)
				return res, nil
			}

			if _, err := trajStore.Append(TrajectoryEntry{
				RecordType:      TrajRecordLemmaVerified,
				SearchID:        "concept-char-" + cdSanitizeIdent(cand.Name),
				GoalName:        qualLem,
				Statement:       strings.TrimSpace(lem.Statement),
				ProofBody:       strings.TrimSpace(lem.ProofBody),
				VerifiedByLean:  true,
				EpistemicStatus: "PROVED",
				Axioms:          axiomLine,
				ElapsedMs:       elapsedMs,
				ToolchainID:     toolchainID,
			}); err != nil {
				return res, fmt.Errorf("vade: append ephemeral trajectory entry: %w", err)
			}

			outcome := &LeanProofOutcome{
				Name:            qualLem,
				Statement:       strings.TrimSpace(lem.Statement),
				EpistemicStatus: "PROVED",
				VerifiedByLean:  true,
				Axioms:          axiomLine,
				LeanPath:        lemPath,
				ElapsedMs:       elapsedMs,
			}
			gate := ValidateSoundnessGate(outcome, lem.ProofBody, toolchainID, trajStore)
			if !gate.Passed {
				res.RejectCode = ConceptRejectInconsistent
				res.RejectReason = fmt.Sprintf("characterization lemma %q failed soundness gate: %s",
					lemName, strings.Join(gate.FailureReasons, "; "))
				return res, nil
			}

			priorLemmas.WriteString(lemCode)
			priorLemmas.WriteString("\n")
			res.VerifiedCharLemmas++
		}
	}

	res.Passed = true
	return res, nil
}

// ScoreConceptNovelty alpha-normalizes parameter names (p0, p1, ...) in cand.Body
// and computes the minimum token-shingle Jaccard distance against all candidates
// in existing. Returns 1.0 when existing is empty, and 0.0 for alpha-equivalent
// duplicates.
func ScoreConceptNovelty(cand ConceptCandidate, existing []ConceptCandidate) float64 {
	if len(existing) == 0 {
		return 1.0
	}
	candShingles := cdConceptShingles(cand)
	minDist := 1.0
	for _, other := range existing {
		otherShingles := cdConceptShingles(other)
		dist := cdJaccardDistance(candShingles, otherShingles)
		if dist < minDist {
			minDist = dist
		}
	}
	if minDist < 0.0 {
		return 0.0
	}
	if minDist > 1.0 {
		return 1.0
	}
	return minDist
}

// OpenConceptRegistry opens an existing SHA-256 hash-chained concept registry
// (rejecting any tampered chain) or initializes a new lazy registry at path
// without creating the file until AppendPromoted is called.
func OpenConceptRegistry(path string) (*ConceptRegistry, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("vade: concept registry path is empty")
	}
	r := &ConceptRegistry{
		path:     path,
		lastHash: genesisHash,
	}
	if _, err := os.Stat(path); os.IsNotExist(err) {
		return r, nil
	}
	entries, valid, err := cdLoadRegistryEntries(path)
	if err != nil {
		return nil, err
	}
	if !valid {
		return nil, fmt.Errorf("vade: concept registry %q failed hash-chain verification", path)
	}
	r.entries = entries
	if len(entries) > 0 {
		last := entries[len(entries)-1]
		r.seq = last.Seq
		r.lastHash = last.EntryHash
	}
	return r, nil
}

// AppendPromoted appends a promoted concept entry to the SHA-256 hash-chained
// JSONL registry and flushes it to disk.
func (r *ConceptRegistry) AppendPromoted(cand ConceptCandidate, utility, novelty float64) (ConceptRegistryEntry, error) {
	r.mu.Lock()
	defer r.mu.Unlock()

	if err := os.MkdirAll(filepath.Dir(r.path), 0o755); err != nil {
		return ConceptRegistryEntry{}, fmt.Errorf("vade: mkdir concept registry dir: %w", err)
	}
	entry := ConceptRegistryEntry{
		Seq:          r.seq + 1,
		Timestamp:    time.Now().UTC().Format(time.RFC3339Nano),
		Concept:      cdCloneCandidate(cand),
		UtilityScore: utility,
		NoveltyScore: novelty,
		PrevHash:     r.lastHash,
	}
	hash, err := cdComputeRegistryHash(entry)
	if err != nil {
		return ConceptRegistryEntry{}, err
	}
	entry.EntryHash = hash

	line, err := json.Marshal(entry)
	if err != nil {
		return ConceptRegistryEntry{}, fmt.Errorf("vade: marshal concept registry entry: %w", err)
	}
	f, err := os.OpenFile(r.path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return ConceptRegistryEntry{}, fmt.Errorf("vade: open concept registry %q: %w", r.path, err)
	}
	if _, err := f.Write(append(line, '\n')); err != nil {
		_ = f.Close()
		return ConceptRegistryEntry{}, fmt.Errorf("vade: write concept registry %q: %w", r.path, err)
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		return ConceptRegistryEntry{}, fmt.Errorf("vade: sync concept registry %q: %w", r.path, err)
	}
	if err := f.Close(); err != nil {
		return ConceptRegistryEntry{}, fmt.Errorf("vade: close concept registry %q: %w", r.path, err)
	}

	r.seq = entry.Seq
	r.lastHash = entry.EntryHash
	r.entries = append(r.entries, entry)
	return entry, nil
}

// Entries returns a defensive copy of all promoted concept entries.
func (r *ConceptRegistry) Entries() []ConceptRegistryEntry {
	r.mu.RLock()
	defer r.mu.RUnlock()
	out := make([]ConceptRegistryEntry, len(r.entries))
	for i, e := range r.entries {
		e.Concept = cdCloneCandidate(e.Concept)
		out[i] = e
	}
	return out
}

// VerifyConceptRegistryChain verifies the SHA-256 hash chain of the JSONL
// concept registry at path. If the file does not exist, it returns (true, 0, nil).
func VerifyConceptRegistryChain(path string) (bool, int, error) {
	if _, err := os.Stat(path); os.IsNotExist(err) {
		return true, 0, nil
	}
	entries, valid, err := cdLoadRegistryEntries(path)
	if err != nil {
		return false, 0, err
	}
	return valid, len(entries), nil
}

// ConceptRegistrySnapshotHash returns the deterministic SHA-256 hex digest of
// the registry file bytes at path, or "EMPTY" if the file does not exist.
func ConceptRegistrySnapshotHash(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		if os.IsNotExist(err) {
			return "EMPTY", nil
		}
		return "", fmt.Errorf("vade: read concept registry snapshot %q: %w", path, err)
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

// --- Unexported helpers (all cd-prefixed) ---

func cdNormalizeType(t string) string {
	return strings.Join(strings.Fields(strings.TrimSpace(t)), " ")
}

func cdCheckTextForbidden(field, text string) (string, error) {
	norm := strings.ReplaceAll(text, "\r\n", "\n")
	stripped, err := StripLeanComments(norm)
	if err != nil {
		return ConceptRejectSyntax, fmt.Errorf("%s failed Lean lexical check: %w", field, err)
	}
	if strings.Contains(stripped, "#exit") {
		return ConceptRejectForbiddenToken, fmt.Errorf("%s contains forbidden #exit directive", field)
	}
	for _, tok := range cdTokenIdentRe.FindAllString(stripped, -1) {
		if cdForbiddenTokens[tok] {
			return ConceptRejectForbiddenToken, fmt.Errorf("%s contains forbidden Lean token %q", field, tok)
		}
	}
	return "", nil
}

func cdSanitizeIdent(name string) string {
	var b strings.Builder
	for _, r := range strings.TrimSpace(name) {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	s := b.String()
	if s == "" || (s[0] >= '0' && s[0] <= '9') {
		return "c_" + s
	}
	return s
}

func cdConceptNamespace(name string) string {
	return "NoetherConcept_" + cdSanitizeIdent(name)
}

func cdRenderConceptDef(cand ConceptCandidate) string {
	var b strings.Builder
	fmt.Fprintf(&b, "def %s", strings.TrimSpace(cand.Name))
	for _, p := range cand.Params {
		fmt.Fprintf(&b, " (%s : %s)", strings.TrimSpace(p.Name), cdNormalizeType(p.Type))
	}
	fmt.Fprintf(&b, " : %s :=\n%s\n", cdNormalizeType(cand.ReturnType), cdIndentLines(strings.TrimSpace(cand.Body), "  "))
	return b.String()
}

func cdRenderCharLemma(lem ConceptCharLemma) string {
	return fmt.Sprintf("theorem %s : %s := by\n%s\n",
		strings.TrimSpace(lem.Name),
		strings.TrimSpace(lem.Statement),
		cdIndentLines(strings.TrimSpace(lem.ProofBody), "  "))
}

func cdIndentLines(s, prefix string) string {
	lines := strings.Split(strings.ReplaceAll(s, "\r\n", "\n"), "\n")
	for i, ln := range lines {
		lines[i] = prefix + ln
	}
	return strings.Join(lines, "\n")
}

func cdResolveLeanBin(leanBin string) (string, error) {
	if strings.TrimSpace(leanBin) != "" {
		return strings.TrimSpace(leanBin), nil
	}
	p, err := exec.LookPath("lean")
	if err != nil {
		return "", fmt.Errorf("vade: lean binary not found in PATH: %w", err)
	}
	return p, nil
}

func cdParseAxioms(axiomLine string) []string {
	idx := strings.Index(axiomLine, "[")
	end := strings.LastIndex(axiomLine, "]")
	if idx < 0 || end <= idx {
		return nil
	}
	parts := strings.Split(axiomLine[idx+1:end], ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		ax := strings.TrimSpace(p)
		if ax != "" {
			out = append(out, ax)
		}
	}
	return out
}

func cdFormatNonExampleGoal(expr string) string {
	trimmed := strings.TrimSpace(expr)
	if strings.HasPrefix(trimmed, "¬") || strings.HasPrefix(trimmed, "Not ") || strings.HasPrefix(trimmed, "Not(") {
		return trimmed
	}
	return fmt.Sprintf("¬ (%s)", trimmed)
}

func cdExtractEquationRHS(expr string) (string, bool) {
	// Locate top-level `=` (not `:=`, `<=`, `>=`, `!=`, `=>`, `==`).
	s := strings.TrimSpace(expr)
	depth := 0
	eqIdx := -1
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case '=':
			if depth != 0 {
				continue
			}
			prev := byte(0)
			if i > 0 {
				prev = s[i-1]
			}
			next := byte(0)
			if i+1 < len(s) {
				next = s[i+1]
			}
			if prev == ':' || prev == '<' || prev == '>' || prev == '!' || prev == '=' || next == '>' || next == '=' {
				continue
			}
			eqIdx = i
		}
	}
	if eqIdx < 0 || eqIdx+1 >= len(s) {
		return "", false
	}
	rhs := cdNormalizeValue(s[eqIdx+1:])
	if rhs == "" {
		return "", false
	}
	return rhs, true
}

func cdNormalizeValue(v string) string {
	s := strings.Join(strings.Fields(strings.TrimSpace(v)), " ")
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		balanced := true
		for i := 0; i < len(s); i++ {
			if s[i] == '(' {
				depth++
			} else if s[i] == ')' {
				depth--
				if depth == 0 && i < len(s)-1 {
					balanced = false
					break
				}
			}
		}
		if !balanced {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func cdDetectToolchainID(ctx context.Context, leanBin string) string {
	out, err := runSubprocessWithTimeout(ctx, 5*time.Second, leanBin, []string{"--version"}, nil, nil)
	if err == nil {
		first := strings.TrimSpace(strings.SplitN(strings.ReplaceAll(string(out), "\r\n", "\n"), "\n", 2)[0])
		if first != "" {
			return first
		}
	}
	return "lean4-unknown"
}

func cdAlphaNormalizeTokens(cand ConceptCandidate) []string {
	paramMap := make(map[string]string, len(cand.Params)+1)
	for i, p := range cand.Params {
		paramMap[strings.TrimSpace(p.Name)] = fmt.Sprintf("p%d", i)
	}
	if n := strings.TrimSpace(cand.Name); n != "" {
		paramMap[n] = "__self__"
	}

	raw := cdShingleTokRe.FindAllString(cand.Body, -1)
	norm := make([]string, 0, len(raw))
	for _, tok := range raw {
		if repl, ok := paramMap[tok]; ok {
			norm = append(norm, repl)
		} else {
			norm = append(norm, tok)
		}
	}
	return norm
}

func cdConceptShingles(cand ConceptCandidate) map[string]struct{} {
	toks := cdAlphaNormalizeTokens(cand)
	shingles := make(map[string]struct{}, len(toks)*2)
	for _, t := range toks {
		shingles["1:"+t] = struct{}{}
	}
	for i := 0; i+1 < len(toks); i++ {
		shingles["2:"+toks[i]+" "+toks[i+1]] = struct{}{}
	}
	return shingles
}

func cdJaccardDistance(a, b map[string]struct{}) float64 {
	if len(a) == 0 && len(b) == 0 {
		return 0.0
	}
	inter := 0
	for k := range a {
		if _, ok := b[k]; ok {
			inter++
		}
	}
	union := len(a) + len(b) - inter
	if union == 0 {
		return 0.0
	}
	return 1.0 - float64(inter)/float64(union)
}

func cdComputeRegistryHash(e ConceptRegistryEntry) (string, error) {
	e.EntryHash = ""
	b, err := json.Marshal(e)
	if err != nil {
		return "", fmt.Errorf("vade: concept registry hash marshal: %w", err)
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

func cdLoadRegistryEntries(path string) ([]ConceptRegistryEntry, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, false, fmt.Errorf("vade: open concept registry %q: %w", path, err)
	}
	defer f.Close()

	var entries []ConceptRegistryEntry
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var e ConceptRegistryEntry
		if err := json.Unmarshal([]byte(txt), &e); err != nil {
			return nil, false, fmt.Errorf("vade: concept registry line %d invalid JSON: %w", lineNo, err)
		}
		entries = append(entries, e)
	}
	if err := sc.Err(); err != nil {
		return nil, false, fmt.Errorf("vade: read concept registry %q: %w", path, err)
	}
	return entries, cdVerifyRegistryChainEntries(entries), nil
}

func cdVerifyRegistryChainEntries(entries []ConceptRegistryEntry) bool {
	prev := genesisHash
	for i, e := range entries {
		if e.Seq != i+1 {
			return false
		}
		if e.PrevHash != prev {
			return false
		}
		want, err := cdComputeRegistryHash(e)
		if err != nil || e.EntryHash != want {
			return false
		}
		prev = e.EntryHash
	}
	return true
}

func cdCloneCandidate(c ConceptCandidate) ConceptCandidate {
	if len(c.Params) > 0 {
		cp := make([]ConceptParam, len(c.Params))
		copy(cp, c.Params)
		c.Params = cp
	}
	if len(c.Examples) > 0 {
		cp := make([]ConceptExample, len(c.Examples))
		copy(cp, c.Examples)
		c.Examples = cp
	}
	if len(c.NonExamples) > 0 {
		cp := make([]ConceptExample, len(c.NonExamples))
		copy(cp, c.NonExamples)
		c.NonExamples = cp
	}
	if len(c.CharLemmas) > 0 {
		cp := make([]ConceptCharLemma, len(c.CharLemmas))
		copy(cp, c.CharLemmas)
		c.CharLemmas = cp
	}
	return c
}
