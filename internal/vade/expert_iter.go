package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
	"unicode"
)

// ExpertGoal describes a single Lean 4 theorem proving goal in a train or held-out split.
type ExpertGoal struct {
	Name      string `json:"name"`
	Domain    string `json:"domain"`
	FamilyKey string `json:"family_key,omitempty"` // optional explicit group key; also computed via StatementSkeletonHash
	Statement string `json:"statement"`
}

// LeakageAuditReport records the exact and structural-skeleton leakage audit between
// training and held-out goal splits.
type LeakageAuditReport struct {
	Passed              bool   `json:"passed"`
	ZeroExactOverlap    bool   `json:"zero_exact_overlap"`
	ZeroSkeletonOverlap bool   `json:"zero_skeleton_overlap"`
	TrainCount          int    `json:"train_count"`
	HeldOutCount        int    `json:"held_out_count"`
	TrainGroups         int    `json:"train_groups"`
	HeldOutGroups       int    `json:"held_out_groups"`
	SplitHash           string `json:"split_hash"`
	LeakDetails         string `json:"leak_details,omitempty"`
}

// ExpertDatasetSplit pairs validated training and held-out goals with their leakage audit.
type ExpertDatasetSplit struct {
	Train   []ExpertGoal       `json:"train"`
	HeldOut []ExpertGoal       `json:"held_out"`
	Audit   LeakageAuditReport `json:"audit"`
}

// ExpertTrajectoryExample records a single proof attempt trajectory used for
// behavior-cloned tactic policy training and proof value model training.
type ExpertTrajectoryExample struct {
	GoalName      string  `json:"goal_name"`
	Domain        string  `json:"domain,omitempty"`
	Statement     string  `json:"statement"`
	StrategyAngle string  `json:"strategy_angle"` // e.g. "omega_linear", "simp_mul_add", "grind_ring", "nat_induction", "decide_finite", "symbolic_synth"
	ProofBody     string  `json:"proof_body"`
	Verified      bool    `json:"verified"`
	Reward        float64 `json:"reward"` // +1.0 proved, 0.0 failed
	Depth         int     `json:"depth"`
	ElapsedMs     int64   `json:"elapsed_ms"`
}

// ScoredTacticAction is a ranked strategy candidate produced by TacticPolicyModel.
type ScoredTacticAction struct {
	StrategyAngle  string  `json:"strategy_angle"`
	TacticTemplate string  `json:"tactic_template"`
	Score          float64 `json:"score"`
	Confidence     float64 `json:"confidence"` // normalized in (0, 1)
}

// TacticPolicyModel is a behavior-cloned feature-weighted tactic policy trained
// on Lean-verified proof trajectories.
type TacticPolicyModel struct {
	Version         int                           `json:"version"`
	TrainedSamples  int                           `json:"trained_samples"`
	ActionCounts    map[string]int                `json:"action_counts"`
	FeatureWeights  map[string]map[string]float64 `json:"feature_weights"`  // action -> feature -> log-likelihood weight
	ActionTemplates map[string]string             `json:"action_templates"` // action -> verified tactic template
}

// ProofValueModel is an online L2-regularized logistic regression value model
// predicting proof attempt success probability in (0, 1).
type ProofValueModel struct {
	Version        int                `json:"version"`
	TrainedSamples int                `json:"trained_samples"`
	Bias           float64            `json:"bias"`
	Weights        map[string]float64 `json:"weights"` // feature -> logistic weight
	LearningRate   float64            `json:"learning_rate"`
}

// ExpertCheckpoint is a tamper-evident SHA-256-sealed snapshot of an expert iteration generation.
type ExpertCheckpoint struct {
	Generation           int                `json:"generation"`
	ParentCheckpointHash string             `json:"parent_checkpoint_hash,omitempty"`
	SplitHash            string             `json:"split_hash"`
	ToolchainID          string             `json:"toolchain_id,omitempty"`
	Policy               *TacticPolicyModel `json:"policy"`
	Value                *ProofValueModel   `json:"value"`
	HeldOutSolved        int                `json:"held_out_solved"`
	HeldOutTotal         int                `json:"held_out_total"`
	HeldOutLeanCalls     int                `json:"held_out_lean_calls"`
	HeldOutProofBytes    int                `json:"held_out_proof_bytes"`
	CreatedAt            string             `json:"created_at"`
	CheckpointHash       string             `json:"checkpoint_hash"` // SHA-256 over canonical payload
}

// PolicyGuidedProposer wraps a fallback LeanProposer with learned TacticPolicyModel + ProofValueModel.
// On attempt 1..K it proposes policy-ranked tactic bodies (rendered cleanly for conj.Statement's binders)
// before falling back to inner, measurably cutting wasted Lean calls on held-out theorems.
type PolicyGuidedProposer struct {
	Policy   *TacticPolicyModel
	Value    *ProofValueModel
	Fallback LeanProposer
}

const (
	eiModelVersion       = 1
	eiAngleOmegaLinear   = "omega_linear"
	eiAngleSimpMulAdd    = "simp_mul_add"
	eiAngleGrindRing     = "grind_ring"
	eiAngleNatInduction  = "nat_induction"
	eiAngleDecideFinite  = "decide_finite"
	eiAngleSymbolicSynth = "symbolic_synth"
)

var eiCanonicalAngles = []string{
	eiAngleOmegaLinear,
	eiAngleSimpMulAdd,
	eiAngleGrindRing,
	eiAngleNatInduction,
	eiAngleDecideFinite,
	eiAngleSymbolicSynth,
}

var eiDefaultTemplates = map[string]string{
	eiAngleOmegaLinear:   "intro <vars>; omega",
	eiAngleSimpMulAdd:    "intro <vars>; simp [Nat.add_mul, Nat.mul_add]; omega",
	eiAngleGrindRing:     "intro <vars>; grind",
	eiAngleNatInduction:  "intro <var0>; induction <var0> with | zero => simp | succ k ih => simp [Nat.succ_eq_add_one, ih]; omega",
	eiAngleDecideFinite:  "decide",
	eiAngleSymbolicSynth: "intros; first | grind | simp_all | omega | decide",
}

var eiReservedWords = map[string]bool{
	"forall": true, "exists": true, "fun": true, "let": true, "rec": true, "in": true,
	"if": true, "then": true, "else": true, "match": true, "with": true, "by": true,
	"have": true, "show": true, "from": true, "do": true, "where": true, "return": true,
	"Nat": true, "Int": true, "Rat": true, "Bool": true, "Prop": true, "Type": true, "Sort": true,
	"List": true, "Array": true, "BitVec": true, "Option": true, "Fin": true, "Char": true, "String": true,
	"True": true, "False": true, "true": true, "false": true,
	"And": true, "Or": true, "Not": true, "Iff": true, "Eq": true, "Ne": true,
	"Mod": true, "Dvd": true, "Prime": true, "Even": true, "Odd": true, "Finset": true,
	"succ": true, "zero": true, "nil": true, "cons": true, "length": true, "append": true, "reverse": true,
	"min": true, "max": true, "gcd": true, "lcm": true, "abs": true, "dvd": true, "mod": true, "div": true,
}

// StatementSkeletonHash normalizes binders and numeric literals to produce a group key
// so near-duplicate theorems cannot leak across train and held-out splits (Model Specializer discipline).
func StatementSkeletonHash(stmt string) string {
	norm := eiNormalizeSkeleton(stmt)
	sum := sha256.Sum256([]byte(norm))
	return hex.EncodeToString(sum[:])
}

// ExtractStatementFeatures extracts deterministic mathematical & structural features from a Lean 4 statement
// (quantifiers, types Nat/Int/Rat/List/BitVec/Bool, operators +, *, ^, %, ∣, ≤, <, =, ∧, ∨, ↔, →, token shapes).
func ExtractStatementFeatures(stmt string) []string {
	tokens := eiTokenizeLean(stmt)
	featSet := make(map[string]struct{}, 32)
	add := func(f string) {
		featSet[f] = struct{}{}
	}

	binders := eiExtractLeadingBinders(stmt)
	switch {
	case len(binders) == 0:
		add("q:binder_count_0")
	case len(binders) == 1:
		add("q:binder_count_1")
	case len(binders) == 2:
		add("q:binder_count_2")
	default:
		add("q:binder_count_3plus")
	}

	var (
		hasForall    bool
		hasExists    bool
		hasNat       bool
		hasInt       bool
		hasRat       bool
		hasList      bool
		hasBitVec    bool
		hasBool      bool
		hasAdd       bool
		hasSub       bool
		hasMul       bool
		hasDiv       bool
		hasPow       bool
		hasMod       bool
		hasDvd       bool
		hasEq        bool
		hasIneq      bool
		hasImp       bool
		hasNum       bool
		hasNonlinMul bool
		hasListOps   bool
		hasLetRec    bool
	)

	for i, tok := range tokens {
		switch tok {
		case "∀", "forall":
			hasForall = true
			add("q:forall")
		case "∃", "exists":
			hasExists = true
			add("q:exists")
		case "Nat":
			hasNat = true
			add("type:Nat")
		case "Int":
			hasInt = true
			add("type:Int")
		case "Rat":
			hasRat = true
			add("type:Rat")
		case "List":
			hasList = true
			add("type:List")
		case "BitVec":
			hasBitVec = true
			add("type:BitVec")
		case "Bool":
			hasBool = true
			add("type:Bool")
		case "Prop":
			add("type:Prop")
		case "Fin":
			add("type:Fin")
		case "Option":
			add("type:Option")
		case "String":
			add("type:String")
		case "+":
			hasAdd = true
			add("op:add")
		case "-":
			hasSub = true
			add("op:sub")
		case "*":
			hasMul = true
			add("op:mul")
			if eiIsNonlinearMulAt(tokens, i) {
				hasNonlinMul = true
			}
		case "/":
			hasDiv = true
			add("op:div")
		case "^":
			hasPow = true
			add("op:pow")
		case "%":
			hasMod = true
			add("op:mod")
		case "∣", "Dvd":
			hasDvd = true
			add("op:dvd")
		case "≤", "<=":
			hasIneq = true
			add("rel:le")
		case "<":
			hasIneq = true
			add("rel:lt")
		case "≥", ">=":
			hasIneq = true
			add("rel:ge")
		case ">":
			hasIneq = true
			add("rel:gt")
		case "=":
			hasEq = true
			add("rel:eq")
		case "≠", "!=":
			add("rel:ne")
		case "∧", `/\`:
			add("logic:and")
		case "∨", `\/`:
			add("logic:or")
		case "↔", "<->":
			add("logic:iff")
		case "→", "->":
			hasImp = true
			add("logic:imp")
		case "¬":
			add("logic:not")
		case "++", "::":
			hasListOps = true
		case "let":
			if i+1 < len(tokens) && tokens[i+1] == "rec" {
				hasLetRec = true
			}
		default:
			if eiIsNumberToken(tok) {
				hasNum = true
				add("shape:has_num")
			} else if strings.HasPrefix(tok, "List.") || tok == "length" || tok == "reverse" || tok == "append" {
				hasListOps = true
			} else if strings.HasPrefix(tok, "Nat.") {
				hasNat = true
				add("type:Nat")
			} else if strings.HasPrefix(tok, "Int.") {
				hasInt = true
				add("type:Int")
			} else if strings.HasPrefix(tok, "BitVec.") {
				hasBitVec = true
				add("type:BitVec")
			}
		}
	}

	if !hasForall && !hasExists {
		add("shape:closed_ground")
	}
	if hasNonlinMul {
		add("shape:nonlinear_mul")
	}
	if hasMul && (hasAdd || hasSub) && hasEq {
		add("shape:distributive_mul_add")
	}
	if hasPow {
		add("shape:has_pow")
	}
	if hasMod {
		add("shape:has_mod")
	}
	if hasDiv {
		add("shape:has_div")
	}
	if hasDvd {
		add("shape:has_dvd")
	}
	if hasListOps {
		add("shape:has_list_ops")
	}
	if hasLetRec {
		add("shape:has_let_rec")
	}
	if hasImp && (hasForall || hasExists) {
		add("shape:has_implication_hyp")
	}

	isLinear := (hasNat || hasInt) && (hasAdd || hasSub || hasIneq || hasEq || hasMod) && !hasNonlinMul && !hasPow && !hasList && !hasListOps && !hasLetRec && !hasRat
	if isLinear {
		add("shape:linear_arith")
	}

	trimmedLen := len(strings.TrimSpace(stmt))
	switch {
	case trimmedLen < 40:
		add("shape:len_short")
	case trimmedLen <= 100:
		add("shape:len_med")
	default:
		add("shape:len_long")
	}

	// Compound interaction features for sharper policy & value discrimination.
	if hasNat && isLinear {
		add("pair:Nat+linear_arith")
	}
	if hasInt && isLinear {
		add("pair:Int+linear_arith")
	}
	if hasNat && hasNonlinMul {
		add("pair:Nat+nonlinear_mul")
	}
	if hasInt && hasNonlinMul {
		add("pair:Int+nonlinear_mul")
	}
	if hasNat && hasPow {
		add("pair:Nat+has_pow")
	}
	if hasNat && hasMod {
		add("pair:Nat+has_mod")
	}
	if hasList || hasListOps {
		add("pair:List+ops")
	}
	if (hasBool || hasBitVec || hasNum) && !hasForall && !hasExists {
		add("pair:ground+decidable")
	}
	if hasRat {
		add("pair:Rat+arith")
	}

	out := make([]string, 0, len(featSet))
	for f := range featSet {
		out = append(out, f)
	}
	sort.Strings(out)
	return out
}

// BuildLeakageResistantDataset validates a (train, heldOut) split for zero exact and zero skeleton overlap.
// Returns an error if any leakage is detected.
func BuildLeakageResistantDataset(train, heldOut []ExpertGoal) (*ExpertDatasetSplit, error) {
	trainCopy := make([]ExpertGoal, len(train))
	copy(trainCopy, train)
	heldOutCopy := make([]ExpertGoal, len(heldOut))
	copy(heldOutCopy, heldOut)

	trainExact := make(map[string]string, len(trainCopy))
	trainSkels := make(map[string]string, len(trainCopy))
	trainFamilies := make(map[string]string, len(trainCopy))
	trainGroupSet := make(map[string]struct{}, len(trainCopy))
	heldOutGroupSet := make(map[string]struct{}, len(heldOutCopy))

	for _, g := range trainCopy {
		normStmt := eiNormalizeWhitespace(g.Statement)
		skel := StatementSkeletonHash(g.Statement)
		fk := strings.TrimSpace(g.FamilyKey)
		if _, exists := trainExact[normStmt]; !exists {
			trainExact[normStmt] = g.Name
		}
		if _, exists := trainSkels[skel]; !exists {
			trainSkels[skel] = g.Name
		}
		if fk != "" {
			if _, exists := trainFamilies[fk]; !exists {
				trainFamilies[fk] = g.Name
			}
			trainGroupSet["fam:"+fk] = struct{}{}
		} else {
			trainGroupSet["skel:"+skel] = struct{}{}
		}
	}

	zeroExact := true
	zeroSkeleton := true
	var leakReasons []string

	for _, g := range heldOutCopy {
		normStmt := eiNormalizeWhitespace(g.Statement)
		skel := StatementSkeletonHash(g.Statement)
		fk := strings.TrimSpace(g.FamilyKey)
		if fk != "" {
			heldOutGroupSet["fam:"+fk] = struct{}{}
		} else {
			heldOutGroupSet["skel:"+skel] = struct{}{}
		}

		if trainName, dup := trainExact[normStmt]; dup {
			zeroExact = false
			leakReasons = append(leakReasons, fmt.Sprintf("exact overlap: held_out=%q matches train=%q", g.Name, trainName))
		}
		if trainName, dup := trainSkels[skel]; dup {
			zeroSkeleton = false
			leakReasons = append(leakReasons, fmt.Sprintf("skeleton overlap: held_out=%q shares skeleton %s with train=%q", g.Name, skel[:12], trainName))
		}
		if fk != "" {
			if trainName, dup := trainFamilies[fk]; dup {
				zeroSkeleton = false
				leakReasons = append(leakReasons, fmt.Sprintf("family_key overlap: held_out=%q shares family_key=%q with train=%q", g.Name, fk, trainName))
			}
		}
	}

	sort.Strings(leakReasons)
	splitHash := eiComputeSplitHash(trainCopy, heldOutCopy)
	passed := zeroExact && zeroSkeleton && len(leakReasons) == 0

	audit := LeakageAuditReport{
		Passed:              passed,
		ZeroExactOverlap:    zeroExact,
		ZeroSkeletonOverlap: zeroSkeleton,
		TrainCount:          len(trainCopy),
		HeldOutCount:        len(heldOutCopy),
		TrainGroups:         len(trainGroupSet),
		HeldOutGroups:       len(heldOutGroupSet),
		SplitHash:           splitHash,
		LeakDetails:         strings.Join(leakReasons, "; "),
	}

	split := &ExpertDatasetSplit{
		Train:   trainCopy,
		HeldOut: heldOutCopy,
		Audit:   audit,
	}
	if !passed {
		return split, fmt.Errorf("expert_iter: leakage audit failed: %s", audit.LeakDetails)
	}
	return split, nil
}

// ClassifyTacticStrategy maps a Lean 4 tactic body to its canonical strategy angle name
// (e.g. "omega_linear", "simp_mul_add", "grind_ring", "nat_induction", "decide_finite", "symbolic_synth").
func ClassifyTacticStrategy(proofBody string) string {
	lower := strings.ToLower(proofBody)
	switch {
	case strings.Contains(lower, "induction"):
		return eiAngleNatInduction
	case strings.Contains(lower, "grind"):
		return eiAngleGrindRing
	case strings.Contains(lower, "simp"):
		return eiAngleSimpMulAdd
	case strings.Contains(lower, "omega"):
		return eiAngleOmegaLinear
	case strings.Contains(lower, "decide"):
		return eiAngleDecideFinite
	default:
		return eiAngleSymbolicSynth
	}
}

// TrainTacticPolicy trains a behavior-cloned feature-weighted tactic policy on verified ExpertTrajectoryExamples.
func TrainTacticPolicy(examples []ExpertTrajectoryExample) *TacticPolicyModel {
	actionCounts := make(map[string]int)
	actionFeatCounts := make(map[string]map[string]int)
	actionTemplates := make(map[string]string)
	vocab := make(map[string]struct{})
	trainedSamples := 0

	for _, ex := range examples {
		if !ex.Verified && ex.Reward <= 0 {
			continue
		}
		angle := strings.TrimSpace(ex.StrategyAngle)
		if angle == "" {
			angle = ClassifyTacticStrategy(ex.ProofBody)
		}
		actionCounts[angle]++
		trainedSamples++

		if actionFeatCounts[angle] == nil {
			actionFeatCounts[angle] = make(map[string]int)
		}
		feats := ExtractStatementFeatures(ex.Statement)
		for _, f := range feats {
			actionFeatCounts[angle][f]++
			vocab[f] = struct{}{}
		}

		// Record canonical template for known angles, or shortest clean verified body for custom angles.
		if tmpl, ok := eiDefaultTemplates[angle]; ok {
			actionTemplates[angle] = tmpl
		} else {
			body := strings.TrimSpace(ex.ProofBody)
			if body != "" && VerifyCandidateProofBody(body) == nil {
				if prev, exists := actionTemplates[angle]; !exists || len(body) < len(prev) {
					actionTemplates[angle] = body
				}
			}
		}
	}

	featureWeights := make(map[string]map[string]float64, len(actionCounts))
	const alpha = 1.0
	for angle, count := range actionCounts {
		fw := make(map[string]float64, len(vocab))
		denom := float64(count) + 2.0*alpha
		fCounts := actionFeatCounts[angle]
		for feat := range vocab {
			p := (float64(fCounts[feat]) + alpha) / denom
			// Log-odds weight: positive when feature is enriched for this action, negative when rare.
			fw[feat] = math.Log(p) - math.Log(1.0-p)
		}
		featureWeights[angle] = fw
	}

	return &TacticPolicyModel{
		Version:         eiModelVersion,
		TrainedSamples:  trainedSamples,
		ActionCounts:    actionCounts,
		FeatureWeights:  featureWeights,
		ActionTemplates: actionTemplates,
	}
}

// RankActions returns policy-ranked tactic actions (highest score first) for an unseen statement.
func (p *TacticPolicyModel) RankActions(stmt string, topK int) []ScoredTacticAction {
	if p == nil || len(p.ActionCounts) == 0 {
		out := make([]ScoredTacticAction, 0, len(eiCanonicalAngles))
		for i, angle := range eiCanonicalAngles {
			score := -float64(i) * 0.1
			out = append(out, ScoredTacticAction{
				StrategyAngle:  angle,
				TacticTemplate: eiDefaultTemplates[angle],
				Score:          score,
			})
		}
		eiNormalizeConfidences(out)
		if topK > 0 && len(out) > topK {
			return out[:topK]
		}
		return out
	}

	feats := ExtractStatementFeatures(stmt)
	angles := make([]string, 0, len(p.ActionCounts))
	totalCount := 0
	for angle, c := range p.ActionCounts {
		if c > 0 {
			angles = append(angles, angle)
			totalCount += c
		}
	}
	sort.Strings(angles)

	numActions := float64(len(angles))
	ranked := make([]ScoredTacticAction, 0, len(angles))
	const alpha = 1.0

	for _, angle := range angles {
		c := p.ActionCounts[angle]
		prior := (float64(c) + 0.5) / (float64(totalCount) + 0.5*numActions)
		score := math.Log(prior)
		fw := p.FeatureWeights[angle]
		unseenP := alpha / (float64(c) + 2.0*alpha)
		unseenW := math.Log(unseenP) - math.Log(1.0-unseenP)

		for _, f := range feats {
			if w, ok := fw[f]; ok {
				score += w
			} else {
				score += unseenW
			}
		}

		tmpl := p.ActionTemplates[angle]
		if tmpl == "" {
			tmpl = eiDefaultTemplates[angle]
		}
		ranked = append(ranked, ScoredTacticAction{
			StrategyAngle:  angle,
			TacticTemplate: tmpl,
			Score:          score,
		})
	}

	sort.Slice(ranked, func(i, j int) bool {
		if ranked[i].Score != ranked[j].Score {
			return ranked[i].Score > ranked[j].Score
		}
		return ranked[i].StrategyAngle < ranked[j].StrategyAngle
	})

	eiNormalizeConfidences(ranked)
	if topK > 0 && len(ranked) > topK {
		ranked = ranked[:topK]
	}
	return ranked
}

// TrainProofValueModel trains an online L2-regularized logistic regression value model on
// verified (+1) vs failed (0) trajectory examples.
func TrainProofValueModel(examples []ExpertTrajectoryExample) *ProofValueModel {
	const (
		baseLR = 0.15
		l2Reg  = 0.01
		epochs = 25
	)

	weights := make(map[string]float64)
	bias := 0.0

	if len(examples) > 0 {
		// Pre-extract features once for deterministic, fast epochs.
		type sample struct {
			feats []string
			y     float64
		}
		samples := make([]sample, len(examples))
		for i, ex := range examples {
			angle := strings.TrimSpace(ex.StrategyAngle)
			if angle == "" {
				angle = ClassifyTacticStrategy(ex.ProofBody)
			}
			y := 0.0
			if ex.Verified || ex.Reward > 0 {
				y = 1.0
			}
			samples[i] = sample{
				feats: eiValueFeatures(ex.Statement, angle, ex.Depth),
				y:     y,
			}
		}

		for epoch := 0; epoch < epochs; epoch++ {
			lr := baseLR / (1.0 + 0.05*float64(epoch))
			for _, s := range samples {
				logit := bias
				for _, f := range s.feats {
					logit += weights[f]
				}
				pred := eiSigmoid(logit)
				errGrad := s.y - pred
				bias += lr * errGrad
				for _, f := range s.feats {
					weights[f] += lr * (errGrad - l2Reg*weights[f])
				}
			}
		}
	}

	return &ProofValueModel{
		Version:        eiModelVersion,
		TrainedSamples: len(examples),
		Bias:           bias,
		Weights:        weights,
		LearningRate:   baseLR,
	}
}

// PredictSuccessProb predicts probability in (0, 1) that (stmt, strategyAngle, depth) succeeds.
func (v *ProofValueModel) PredictSuccessProb(stmt, strategyAngle string, depth int) float64 {
	if v == nil || v.TrainedSamples == 0 {
		return 0.5
	}
	feats := eiValueFeatures(stmt, strategyAngle, depth)
	logit := v.Bias
	for _, f := range feats {
		logit += v.Weights[f]
	}
	p := eiSigmoid(logit)
	const eps = 1e-6
	if p < eps {
		return eps
	}
	if p > 1.0-eps {
		return 1.0 - eps
	}
	return p
}

// NewPolicyGuidedProposer creates a PolicyGuidedProposer combining learned policy and value models
// with an optional fallback LeanProposer.
func NewPolicyGuidedProposer(policy *TacticPolicyModel, value *ProofValueModel, fallback LeanProposer) *PolicyGuidedProposer {
	return &PolicyGuidedProposer{
		Policy:   policy,
		Value:    value,
		Fallback: fallback,
	}
}

// Propose returns policy+value-ranked, binder-aware Lean 4 tactic bodies on attempts 1..K,
// then delegates to Fallback on later attempts.
func (p *PolicyGuidedProposer) Propose(ctx context.Context, conj LeanConjecture, prior []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}
	if attempt < 1 {
		attempt = 1
	}

	ranked := p.Policy.RankActions(conj.Statement, 0)

	type combinedCand struct {
		action        ScoredTacticAction
		combinedScore float64
	}
	scored := make([]combinedCand, 0, len(ranked))
	for _, act := range ranked {
		valProb := 0.5
		if p.Value != nil {
			valProb = p.Value.PredictSuccessProb(conj.Statement, act.StrategyAngle, attempt)
		}
		scored = append(scored, combinedCand{
			action:        act,
			combinedScore: act.Confidence * valProb,
		})
	}

	sort.Slice(scored, func(i, j int) bool {
		if scored[i].combinedScore != scored[j].combinedScore {
			return scored[i].combinedScore > scored[j].combinedScore
		}
		if scored[i].action.Score != scored[j].action.Score {
			return scored[i].action.Score > scored[j].action.Score
		}
		return scored[i].action.StrategyAngle < scored[j].action.StrategyAngle
	})

	binders := eiExtractLeadingBinders(conj.Statement)
	hasHyp := eiHasTopLevelImplication(conj.Statement)

	candidates := make([]string, 0, len(scored))
	seen := make(map[string]bool, len(scored))
	for _, sc := range scored {
		body := eiRenderTacticForStatement(sc.action.StrategyAngle, sc.action.TacticTemplate, conj.Statement, binders, hasHyp)
		body = strings.TrimSpace(body)
		if body == "" || seen[body] {
			continue
		}
		if VerifyCandidateProofBody(body) != nil {
			continue
		}
		seen[body] = true
		candidates = append(candidates, body)
	}

	if attempt <= len(candidates) {
		return candidates[attempt-1], nil
	}

	if p.Fallback != nil {
		fallbackAttempt := attempt - len(candidates)
		if fallbackAttempt < 1 {
			fallbackAttempt = 1
		}
		return p.Fallback.Propose(ctx, conj, prior, fallbackAttempt, prevErr)
	}
	return "", fmt.Errorf("expert_iter: PolicyGuidedProposer exhausted %d policy candidates with no fallback", len(candidates))
}

// SaveExpertCheckpoint computes the canonical SHA-256 hash of cp, sets cp.CheckpointHash,
// persists cp as indented JSON at path, and returns the hex hash.
func SaveExpertCheckpoint(path string, cp *ExpertCheckpoint) (string, error) {
	if cp == nil {
		return "", fmt.Errorf("expert_iter: cannot save nil checkpoint")
	}
	if strings.TrimSpace(cp.CreatedAt) == "" {
		cp.CreatedAt = time.Now().UTC().Format(time.RFC3339)
	}
	hash, err := eiComputeCheckpointHash(cp)
	if err != nil {
		return "", fmt.Errorf("expert_iter: compute checkpoint hash: %w", err)
	}
	cp.CheckpointHash = hash

	data, err := json.MarshalIndent(cp, "", "  ")
	if err != nil {
		return "", fmt.Errorf("expert_iter: marshal checkpoint: %w", err)
	}
	data = append(data, '\n')

	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return "", fmt.Errorf("expert_iter: mkdir checkpoint dir: %w", err)
		}
	}
	if err := os.WriteFile(path, data, 0o644); err != nil {
		return "", fmt.Errorf("expert_iter: write checkpoint %q: %w", path, err)
	}
	return hash, nil
}

// LoadExpertCheckpoint reads an ExpertCheckpoint JSON file from path and verifies its
// SHA-256 CheckpointHash against its canonical payload. Returns an error on any tampering.
func LoadExpertCheckpoint(path string) (*ExpertCheckpoint, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("expert_iter: read checkpoint %q: %w", path, err)
	}
	var cp ExpertCheckpoint
	if err := json.Unmarshal(data, &cp); err != nil {
		return nil, fmt.Errorf("expert_iter: unmarshal checkpoint %q: %w", path, err)
	}
	if strings.TrimSpace(cp.CheckpointHash) == "" {
		return nil, fmt.Errorf("expert_iter: checkpoint %q missing checkpoint_hash", path)
	}
	computed, err := eiComputeCheckpointHash(&cp)
	if err != nil {
		return nil, fmt.Errorf("expert_iter: recompute checkpoint hash: %w", err)
	}
	if computed != cp.CheckpointHash {
		return nil, fmt.Errorf("expert_iter: checkpoint tamper detected in %q: stored=%s computed=%s", path, cp.CheckpointHash, computed)
	}
	return &cp, nil
}

// --- Unexported helpers (all prefixed with ei) ---

type eiCheckpointPayload struct {
	Generation           int                `json:"generation"`
	ParentCheckpointHash string             `json:"parent_checkpoint_hash,omitempty"`
	SplitHash            string             `json:"split_hash"`
	ToolchainID          string             `json:"toolchain_id,omitempty"`
	Policy               *TacticPolicyModel `json:"policy"`
	Value                *ProofValueModel   `json:"value"`
	HeldOutSolved        int                `json:"held_out_solved"`
	HeldOutTotal         int                `json:"held_out_total"`
	HeldOutLeanCalls     int                `json:"held_out_lean_calls"`
	HeldOutProofBytes    int                `json:"held_out_proof_bytes"`
	CreatedAt            string             `json:"created_at"`
}

func eiComputeCheckpointHash(cp *ExpertCheckpoint) (string, error) {
	payload := eiCheckpointPayload{
		Generation:           cp.Generation,
		ParentCheckpointHash: cp.ParentCheckpointHash,
		SplitHash:            cp.SplitHash,
		ToolchainID:          cp.ToolchainID,
		Policy:               cp.Policy,
		Value:                cp.Value,
		HeldOutSolved:        cp.HeldOutSolved,
		HeldOutTotal:         cp.HeldOutTotal,
		HeldOutLeanCalls:     cp.HeldOutLeanCalls,
		HeldOutProofBytes:    cp.HeldOutProofBytes,
		CreatedAt:            cp.CreatedAt,
	}
	raw, err := json.Marshal(payload)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func eiComputeSplitHash(train, heldOut []ExpertGoal) string {
	type goalDigest struct {
		Name      string `json:"name"`
		Domain    string `json:"domain"`
		FamilyKey string `json:"family_key,omitempty"`
		Skeleton  string `json:"skeleton"`
		Statement string `json:"statement"`
	}
	toDigests := func(goals []ExpertGoal) []goalDigest {
		out := make([]goalDigest, len(goals))
		for i, g := range goals {
			out[i] = goalDigest{
				Name:      g.Name,
				Domain:    g.Domain,
				FamilyKey: strings.TrimSpace(g.FamilyKey),
				Skeleton:  StatementSkeletonHash(g.Statement),
				Statement: eiNormalizeWhitespace(g.Statement),
			}
		}
		sort.Slice(out, func(i, j int) bool {
			if out[i].Name != out[j].Name {
				return out[i].Name < out[j].Name
			}
			return out[i].Statement < out[j].Statement
		})
		return out
	}
	payload := struct {
		Train   []goalDigest `json:"train"`
		HeldOut []goalDigest `json:"held_out"`
	}{
		Train:   toDigests(train),
		HeldOut: toDigests(heldOut),
	}
	raw, _ := json.Marshal(payload)
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}

func eiNormalizeWhitespace(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func eiTokenizeLean(stmt string) []string {
	var tokens []string
	runes := []rune(stmt)
	n := len(runes)
	i := 0
	for i < n {
		r := runes[i]
		if unicode.IsSpace(r) {
			i++
			continue
		}
		// Multi-char ASCII operators
		if i+2 < n {
			tri := string(runes[i : i+3])
			if tri == "<->" {
				tokens = append(tokens, tri)
				i += 3
				continue
			}
		}
		if i+1 < n {
			bi := string(runes[i : i+2])
			switch bi {
			case ":=", "->", "=>", "<=", ">=", "!=", `/\`, `\/`, "++", "::":
				tokens = append(tokens, bi)
				i += 2
				continue
			}
		}
		// Numeric literal
		if unicode.IsDigit(r) {
			j := i
			for j < n && unicode.IsDigit(runes[j]) {
				j++
			}
			tokens = append(tokens, string(runes[i:j]))
			i = j
			continue
		}
		// Identifier (preserving dotted identifiers like Nat.add_mul)
		if unicode.IsLetter(r) || r == '_' {
			j := i
			for j < n && (unicode.IsLetter(runes[j]) || unicode.IsDigit(runes[j]) || runes[j] == '_' || runes[j] == '\'' || (runes[j] == '.' && j+1 < n && (unicode.IsLetter(runes[j+1]) || runes[j+1] == '_'))) {
				j++
			}
			tokens = append(tokens, string(runes[i:j]))
			i = j
			continue
		}
		// Single rune symbol/operator
		tokens = append(tokens, string(r))
		i++
	}
	return tokens
}

func eiIsNumberToken(tok string) bool {
	if tok == "" {
		return false
	}
	for _, r := range tok {
		if !unicode.IsDigit(r) {
			return false
		}
	}
	return true
}

func eiIsIdentToken(tok string) bool {
	if tok == "" {
		return false
	}
	for i, r := range tok {
		if i == 0 {
			if !unicode.IsLetter(r) && r != '_' {
				return false
			}
		} else {
			if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\'' {
				return false
			}
		}
	}
	return true
}

func eiNormalizeSkeleton(stmt string) string {
	tokens := eiTokenizeLean(stmt)
	varMap := make(map[string]string)
	nextVar := 0
	bindVar := func(name string) string {
		if v, ok := varMap[name]; ok {
			return v
		}
		v := fmt.Sprintf("v%d", nextVar)
		nextVar++
		varMap[name] = v
		return v
	}

	out := make([]string, 0, len(tokens))
	inBinderHeader := false
	inBinderType := false
	binderParenDepth := 0

	for i := 0; i < len(tokens); i++ {
		tok := tokens[i]
		// Canonicalize ASCII/Unicode synonyms
		switch tok {
		case "forall":
			tok = "∀"
		case "exists":
			tok = "∃"
		case "->":
			tok = "→"
		case "<->":
			tok = "↔"
		case `/\`:
			tok = "∧"
		case `\/`:
			tok = "∨"
		case "<=":
			tok = "≤"
		case ">=":
			tok = "≥"
		case "!=":
			tok = "≠"
		}

		if tok == "∀" || tok == "∃" || tok == "fun" {
			inBinderHeader = true
			inBinderType = false
			binderParenDepth = 0
			out = append(out, tok)
			continue
		}

		if inBinderHeader {
			if tok == "(" || tok == "{" || tok == "[" {
				binderParenDepth++
				continue
			}
			if tok == ")" || tok == "}" || tok == "]" {
				if binderParenDepth > 0 {
					binderParenDepth--
				}
				inBinderType = false
				continue
			}
			if tok == ":" {
				inBinderType = true
				out = append(out, ":")
				continue
			}
			if tok == "," || tok == "=>" {
				inBinderHeader = false
				inBinderType = false
				binderParenDepth = 0
				out = append(out, tok)
				continue
			}
			if !inBinderType && eiIsIdentToken(tok) && !eiReservedWords[tok] && !strings.Contains(tok, ".") {
				out = append(out, bindVar(tok))
				continue
			}
			// Inside binder type annotation
			if eiIsNumberToken(tok) {
				out = append(out, "NUM")
			} else if v, ok := varMap[tok]; ok {
				out = append(out, v)
			} else {
				out = append(out, tok)
			}
			continue
		}

		if tok == "let" {
			out = append(out, tok)
			if i+1 < len(tokens) && tokens[i+1] == "rec" {
				out = append(out, "rec")
				i++
			}
			if i+1 < len(tokens) && eiIsIdentToken(tokens[i+1]) && !eiReservedWords[tokens[i+1]] {
				out = append(out, bindVar(tokens[i+1]))
				i++
			}
			continue
		}

		if eiIsNumberToken(tok) {
			out = append(out, "NUM")
			continue
		}
		if v, ok := varMap[tok]; ok {
			out = append(out, v)
			continue
		}
		out = append(out, tok)
	}

	return strings.Join(out, " ")
}

func eiIsNonlinearMulAt(tokens []string, idx int) bool {
	if idx <= 0 || idx >= len(tokens)-1 {
		return false
	}
	left := tokens[idx-1]
	right := tokens[idx+1]
	leftNum := eiIsNumberToken(left)
	rightNum := eiIsNumberToken(right)
	// Nonlinear if neither side is a plain numeric literal (e.g. a * b, n * n, (a + b) * c).
	return !leftNum && !rightNum
}

func eiExtractLeadingBinders(stmt string) []string {
	tokens := eiTokenizeLean(stmt)
	var binders []string
	i := 0
	for i < len(tokens) {
		if tokens[i] != "∀" && tokens[i] != "forall" {
			break
		}
		i++
		inType := false
		for i < len(tokens) {
			tok := tokens[i]
			if tok == "," {
				i++
				break
			}
			if tok == "(" || tok == "{" || tok == "[" {
				inType = false
				i++
				continue
			}
			if tok == ")" || tok == "}" || tok == "]" {
				inType = false
				i++
				continue
			}
			if tok == ":" {
				inType = true
				i++
				continue
			}
			if !inType && eiIsIdentToken(tok) && !eiReservedWords[tok] && !strings.Contains(tok, ".") {
				binders = append(binders, tok)
			}
			i++
		}
	}
	return binders
}

func eiHasTopLevelImplication(stmt string) bool {
	tokens := eiTokenizeLean(stmt)
	// Strip leading ∀ binder blocks and check if the body contains top-level → or ->.
	i := 0
	for i < len(tokens) {
		if tokens[i] != "∀" && tokens[i] != "forall" {
			break
		}
		i++
		for i < len(tokens) && tokens[i] != "," {
			i++
		}
		if i < len(tokens) && tokens[i] == "," {
			i++
		}
	}
	depth := 0
	for ; i < len(tokens); i++ {
		switch tokens[i] {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			if depth > 0 {
				depth--
			}
		case "→", "->":
			if depth == 0 {
				return true
			}
		}
	}
	return false
}

func eiRenderTacticForStatement(angle, template, stmt string, binders []string, hasHyp bool) string {
	introPrefix := ""
	if hasHyp {
		introPrefix = "intros"
	} else if len(binders) > 0 {
		introPrefix = "intro " + strings.Join(binders, " ")
	}

	switch angle {
	case eiAngleOmegaLinear:
		if introPrefix != "" {
			return introPrefix + "; omega"
		}
		return "omega"

	case eiAngleSimpMulAdd:
		if introPrefix != "" {
			return introPrefix + "; (try simp only [Nat.add_mul]) <;> (try simp only [Nat.mul_add]) <;> omega"
		}
		return "(try simp only [Nat.add_mul]) <;> (try simp only [Nat.mul_add]) <;> omega"

	case eiAngleGrindRing:
		if introPrefix != "" {
			return introPrefix + "; grind"
		}
		return "grind"

	case eiAngleDecideFinite:
		if len(binders) == 0 && !hasHyp {
			return "decide"
		}
		if introPrefix != "" {
			return introPrefix + "; decide"
		}
		return "decide"

	case eiAngleNatInduction:
		if len(binders) > 0 {
			firstVar := binders[0]
			introLine := "intro " + strings.Join(binders, " ")
			if hasHyp {
				introLine = "intros"
			}
			return fmt.Sprintf(
				"%s\ninduction %s with\n| zero => first | simp | omega | decide\n| succ k ih => first | simp [ih] | grind | omega",
				introLine, firstVar,
			)
		}
		return "first | simp | omega | decide"

	case eiAngleSymbolicSynth:
		if hit, ok := SynthesizeSymbolicProof(stmt); ok && strings.TrimSpace(hit.Tactic) != "" {
			return hit.Tactic
		}
		if introPrefix != "" {
			return introPrefix + "; first | grind | simp_all | omega | decide"
		}
		return "first | grind | simp_all | omega | decide"

	default:
		rendered := strings.TrimSpace(template)
		if rendered == "" {
			if introPrefix != "" {
				return introPrefix + "; first | grind | simp_all | omega | decide"
			}
			return "first | grind | simp_all | omega | decide"
		}
		if len(binders) > 0 {
			rendered = strings.ReplaceAll(rendered, "<vars>", strings.Join(binders, " "))
			rendered = strings.ReplaceAll(rendered, "<var0>", binders[0])
		} else {
			rendered = strings.ReplaceAll(rendered, "intro <vars>; ", "")
			rendered = strings.ReplaceAll(rendered, "intro <var0>; ", "")
			rendered = strings.ReplaceAll(rendered, "<vars>", "")
			rendered = strings.ReplaceAll(rendered, "<var0>", "n")
		}
		return strings.TrimSpace(rendered)
	}
}

func eiNormalizeConfidences(actions []ScoredTacticAction) {
	if len(actions) == 0 {
		return
	}
	maxScore := actions[0].Score
	for _, a := range actions[1:] {
		if a.Score > maxScore {
			maxScore = a.Score
		}
	}
	sumExp := 0.0
	exps := make([]float64, len(actions))
	for i, a := range actions {
		exps[i] = math.Exp(a.Score - maxScore)
		sumExp += exps[i]
	}
	const eps = 1e-6
	for i := range actions {
		c := exps[i] / sumExp
		if c < eps {
			c = eps
		}
		if c > 1.0-eps {
			c = 1.0 - eps
		}
		actions[i].Confidence = c
	}
}

func eiValueFeatures(stmt, strategyAngle string, depth int) []string {
	stmtFeats := ExtractStatementFeatures(stmt)
	depthBucket := "depth:3plus"
	switch {
	case depth <= 0:
		depthBucket = "depth:0"
	case depth == 1:
		depthBucket = "depth:1"
	case depth == 2:
		depthBucket = "depth:2"
	}
	angle := strings.TrimSpace(strategyAngle)
	if angle == "" {
		angle = eiAngleSymbolicSynth
	}
	out := make([]string, 0, 2+2*len(stmtFeats))
	out = append(out, "angle:"+angle, depthBucket)
	for _, f := range stmtFeats {
		out = append(out, "stmt:"+f, "x:"+angle+"|"+f)
	}
	return out
}

func eiSigmoid(x float64) float64 {
	if x >= 0 {
		z := math.Exp(-x)
		return 1.0 / (1.0 + z)
	}
	z := math.Exp(x)
	return z / (1.0 + z)
}
