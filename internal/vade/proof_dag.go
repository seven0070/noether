package vade

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

const (
	CompressOpComposeChain        = "compose_chain"
	CompressOpAntiUnify           = "anti_unify"
	CompressOpMinimizeAssumptions = "minimize_assumptions"
)

// ProofDAGNode represents a content-addressed, canonicalized verified proof node
// in a CanonicalProofDAG.
type ProofDAGNode struct {
	NodeHash       string   `json:"node_hash"`
	Name           string   `json:"name"`
	Domain         string   `json:"domain,omitempty"`
	Statement      string   `json:"statement"`
	CanonicalStmt  string   `json:"canonical_stmt"`
	ProofBody      string   `json:"proof_body"`
	CanonicalProof string   `json:"canonical_proof"`
	ProofBytes     int      `json:"proof_bytes"`
	VerifiedByLean bool     `json:"verified_by_lean"`
	Axioms         string   `json:"axioms,omitempty"`
	UsedLemmas     []string `json:"used_lemmas,omitempty"`
	SourceSearchID string   `json:"source_search_id,omitempty"`
}

// ProofDAGEdge connects two ProofDAGNode hashes by a structural or logical relation.
type ProofDAGEdge struct {
	FromHash string `json:"from_hash"`
	ToHash   string `json:"to_hash"`
	Kind     string `json:"kind"` // "uses_lemma" | "and_child" | "implication_chain"
}

// RecurringSubproof records a normalized tactic/proof step appearing across
// multiple locations in a CanonicalProofDAG.
type RecurringSubproof struct {
	PatternHash   string   `json:"pattern_hash"`
	CanonicalStep string   `json:"canonical_step"`
	Occurrences   int      `json:"occurrences"`
	Domains       []string `json:"domains,omitempty"`
	SourceNodes   []string `json:"source_nodes"`
}

// CanonicalProofDAG is a deterministic, content-addressed proof graph built
// from verified TrajectoryEntry records and/or VerifiedLemma entries.
type CanonicalProofDAG struct {
	Nodes           []ProofDAGNode      `json:"nodes"`
	Edges           []ProofDAGEdge      `json:"edges"`
	DAGHash         string              `json:"dag_hash"` // deterministic SHA-256 over sorted nodes + edges
	TotalProofBytes int                 `json:"total_proof_bytes"`
	UniqueSubproofs int                 `json:"unique_subproofs"`
	Recurring       []RecurringSubproof `json:"recurring"`
}

// MinedLemmaCandidate is an untrusted candidate lemma synthesized by a
// proof-DAG compression operator (to be kernel-verified in pure core Lean 4).
type MinedLemmaCandidate struct {
	Name             string   `json:"name"`
	Operator         string   `json:"operator"` // CompressOpComposeChain | CompressOpAntiUnify | CompressOpMinimizeAssumptions
	Domain           string   `json:"domain,omitempty"`
	Statement        string   `json:"statement"`
	ProofBody        string   `json:"proof_body"`
	SourceLemmas     []string `json:"source_lemmas"`
	CrossDomainReuse int      `json:"cross_domain_reuse"`
	Description      string   `json:"description"`
}

type pdRawNode struct {
	nodeHash       string
	name           string
	domain         string
	statement      string
	canonicalStmt  string
	proofBody      string
	canonicalProof string
	verifiedByLean bool
	axioms         string
	usedLemmas     []string
	sourceSearchID string
}

type pdBinder struct {
	Name string
	Type string
}

type pdImplication struct {
	Binders []pdBinder
	Premise string
	Concl   string
}

// BuildCanonicalProofDAG builds a deterministic, content-addressed proof DAG from
// verified TrajectoryEntry records and/or VerifiedLemma entries, deduplicating identical
// canonical (statement, proof) nodes and wiring uses_lemma / and_child / implication_chain edges.
func BuildCanonicalProofDAG(entries []TrajectoryEntry, lemmas []VerifiedLemma) *CanonicalProofDAG {
	rawByHash := make(map[string][]pdRawNode)
	nodeIDToHash := make(map[string]string)
	type pdParentLink struct {
		parentID string
		childID  string
	}
	var parentLinks []pdParentLink

	for _, e := range entries {
		if !e.VerifiedByLean && e.RecordType != TrajRecordLemmaVerified {
			continue
		}
		stmt := strings.TrimSpace(e.Statement)
		proof := strings.TrimSpace(e.ProofBody)
		if stmt == "" || proof == "" {
			continue
		}
		canonStmt := pdCanonicalizeStmt(stmt)
		canonProof := pdCanonicalizeProof(proof)
		if canonStmt == "" || canonProof == "" {
			continue
		}
		nh := pdNodeHash(canonStmt, canonProof)
		name := strings.TrimSpace(e.GoalName)
		if name == "" {
			name = "traj_" + nh[:12]
		}
		rawByHash[nh] = append(rawByHash[nh], pdRawNode{
			nodeHash:       nh,
			name:           name,
			domain:         "",
			statement:      stmt,
			canonicalStmt:  canonStmt,
			proofBody:      proof,
			canonicalProof: canonProof,
			verifiedByLean: e.VerifiedByLean || e.RecordType == TrajRecordLemmaVerified,
			axioms:         strings.TrimSpace(e.Axioms),
			usedLemmas:     append([]string(nil), e.AuxLemmas...),
			sourceSearchID: strings.TrimSpace(e.SearchID),
		})
		if e.NodeID != "" {
			if prev, exists := nodeIDToHash[e.NodeID]; !exists || nh < prev {
				nodeIDToHash[e.NodeID] = nh
			}
			if e.ParentID != "" {
				parentLinks = append(parentLinks, pdParentLink{
					parentID: e.ParentID,
					childID:  e.NodeID,
				})
			}
		}
	}

	for _, l := range lemmas {
		stmt := strings.TrimSpace(l.Statement)
		proof := strings.TrimSpace(l.ProofBody)
		if stmt == "" || proof == "" {
			continue
		}
		canonStmt := pdCanonicalizeStmt(stmt)
		canonProof := pdCanonicalizeProof(proof)
		if canonStmt == "" || canonProof == "" {
			continue
		}
		nh := pdNodeHash(canonStmt, canonProof)
		name := strings.TrimSpace(l.Name)
		if name == "" {
			name = "lemma_" + nh[:12]
		}
		rawByHash[nh] = append(rawByHash[nh], pdRawNode{
			nodeHash:       nh,
			name:           name,
			domain:         strings.TrimSpace(l.Domain),
			statement:      stmt,
			canonicalStmt:  canonStmt,
			proofBody:      proof,
			canonicalProof: canonProof,
			verifiedByLean: true,
			axioms:         strings.TrimSpace(l.Axioms),
		})
	}

	hashes := make([]string, 0, len(rawByHash))
	for h := range rawByHash {
		hashes = append(hashes, h)
	}
	sort.Strings(hashes)

	nodes := make([]ProofDAGNode, 0, len(hashes))
	nameToHashes := make(map[string][]string, len(hashes))

	for _, h := range hashes {
		group := rawByHash[h]
		merged := pdMergeRawNodes(h, group)
		nodes = append(nodes, merged)
		if merged.Name != "" {
			nameToHashes[merged.Name] = append(nameToHashes[merged.Name], merged.NodeHash)
		}
	}

	// Augment UsedLemmas with any DAG node names referenced in CanonicalProof.
	for i := range nodes {
		proofIdents := pdExtractIdents(nodes[i].CanonicalProof)
		usedSet := make(map[string]struct{}, len(nodes[i].UsedLemmas))
		for _, u := range nodes[i].UsedLemmas {
			u = strings.TrimSpace(u)
			if u != "" && u != nodes[i].Name {
				usedSet[u] = struct{}{}
			}
		}
		for ident := range proofIdents {
			if ident == nodes[i].Name {
				continue
			}
			if _, ok := nameToHashes[ident]; ok {
				usedSet[ident] = struct{}{}
			}
		}
		nodes[i].UsedLemmas = pdSortedKeys(usedSet)
	}

	// Build edges deterministically.
	edgeSet := make(map[ProofDAGEdge]struct{})
	addEdge := func(from, to, kind string) {
		if from == "" || to == "" || from == to {
			return
		}
		edgeSet[ProofDAGEdge{FromHash: from, ToHash: to, Kind: kind}] = struct{}{}
	}

	// 1. uses_lemma edges.
	for _, n := range nodes {
		for _, lemmaName := range n.UsedLemmas {
			for _, targetHash := range nameToHashes[lemmaName] {
				addEdge(n.NodeHash, targetHash, "uses_lemma")
			}
		}
	}

	// 2. and_child edges from trajectory parent links.
	for _, link := range parentLinks {
		parentHash := nodeIDToHash[link.parentID]
		childHash := nodeIDToHash[link.childID]
		addEdge(parentHash, childHash, "and_child")
	}

	// 3. implication_chain edges between composable verified implications.
	parsedImpl := make(map[string]*pdImplication, len(nodes))
	for _, n := range nodes {
		if !n.VerifiedByLean {
			continue
		}
		if impl, ok := pdParseImplication(n.Statement); ok {
			parsedImpl[n.NodeHash] = impl
		}
	}
	for _, u := range nodes {
		iu, ok := parsedImpl[u.NodeHash]
		if !ok {
			continue
		}
		for _, v := range nodes {
			if u.NodeHash == v.NodeHash {
				continue
			}
			iv, ok := parsedImpl[v.NodeHash]
			if !ok {
				continue
			}
			if _, _, ok := pdMatchImplicationChain(iu, iv); ok {
				addEdge(u.NodeHash, v.NodeHash, "implication_chain")
			}
		}
	}

	edges := make([]ProofDAGEdge, 0, len(edgeSet))
	for e := range edgeSet {
		edges = append(edges, e)
	}
	sort.Slice(edges, func(i, j int) bool {
		if edges[i].FromHash != edges[j].FromHash {
			return edges[i].FromHash < edges[j].FromHash
		}
		if edges[i].ToHash != edges[j].ToHash {
			return edges[i].ToHash < edges[j].ToHash
		}
		return edges[i].Kind < edges[j].Kind
	})

	totalBytes := 0
	uniqueSteps := make(map[string]struct{})
	for _, n := range nodes {
		totalBytes += n.ProofBytes
		for _, step := range pdExtractProofSteps(n.CanonicalProof) {
			uniqueSteps[step] = struct{}{}
		}
	}

	dag := &CanonicalProofDAG{
		Nodes:           nodes,
		Edges:           edges,
		TotalProofBytes: totalBytes,
		UniqueSubproofs: len(uniqueSteps),
	}
	dag.Recurring = MineRecurringSubproofs(dag, 2)
	if dag.Recurring == nil {
		dag.Recurring = []RecurringSubproof{}
	}
	dag.DAGHash = pdDAGHash(dag.Nodes, dag.Edges)
	return dag
}

// MineRecurringSubproofs extracts recurring normalized tactic/proof steps occurring >= minCount times.
func MineRecurringSubproofs(dag *CanonicalProofDAG, minCount int) []RecurringSubproof {
	if dag == nil || len(dag.Nodes) == 0 {
		return nil
	}
	if minCount <= 0 {
		minCount = 2
	}

	type pdStepAcc struct {
		count   int
		domains map[string]struct{}
		nodes   map[string]struct{}
	}
	accMap := make(map[string]*pdStepAcc)

	for _, n := range dag.Nodes {
		steps := pdExtractProofSteps(n.CanonicalProof)
		nodeLabel := n.Name
		if nodeLabel == "" {
			nodeLabel = n.NodeHash
		}
		for _, step := range steps {
			acc, ok := accMap[step]
			if !ok {
				acc = &pdStepAcc{
					domains: make(map[string]struct{}),
					nodes:   make(map[string]struct{}),
				}
				accMap[step] = acc
			}
			acc.count++
			if n.Domain != "" {
				acc.domains[n.Domain] = struct{}{}
			}
			acc.nodes[nodeLabel] = struct{}{}
		}
	}

	out := make([]RecurringSubproof, 0)
	for step, acc := range accMap {
		if acc.count < minCount {
			continue
		}
		out = append(out, RecurringSubproof{
			PatternHash:   pdStepHash(step),
			CanonicalStep: step,
			Occurrences:   acc.count,
			Domains:       pdSortedKeys(acc.domains),
			SourceNodes:   pdSortedKeys(acc.nodes),
		})
	}

	sort.Slice(out, func(i, j int) bool {
		if out[i].Occurrences != out[j].Occurrences {
			return out[i].Occurrences > out[j].Occurrences
		}
		if len(out[i].Domains) != len(out[j].Domains) {
			return len(out[i].Domains) > len(out[j].Domains)
		}
		return out[i].CanonicalStep < out[j].CanonicalStep
	})
	return out
}

// MineImplicationChains finds composable implication pairs (∀ vars, A → B) and (∀ vars, B → C)
// in the DAG and synthesizes a candidate composed theorem (∀ vars, A → C) with a clean pure-core
// Lean 4 proof calling both source lemmas (or direct proof when self-contained).
func MineImplicationChains(dag *CanonicalProofDAG) []MinedLemmaCandidate {
	if dag == nil || len(dag.Nodes) < 2 {
		return nil
	}

	existingStmts := make(map[string]struct{}, len(dag.Nodes))
	parsed := make(map[string]*pdImplication, len(dag.Nodes))
	for _, n := range dag.Nodes {
		existingStmts[n.CanonicalStmt] = struct{}{}
		if !n.VerifiedByLean {
			continue
		}
		if impl, ok := pdParseImplication(n.Statement); ok {
			parsed[n.NodeHash] = impl
		}
	}

	emittedStmts := make(map[string]struct{})
	emittedNames := make(map[string]struct{})
	var candidates []MinedLemmaCandidate

	for _, u := range dag.Nodes {
		iu, ok := parsed[u.NodeHash]
		if !ok {
			continue
		}
		if ValidateLeanIdent(u.Name) != nil {
			continue
		}
		for _, v := range dag.Nodes {
			if u.NodeHash == v.NodeHash {
				continue
			}
			iv, ok := parsed[v.NodeHash]
			if !ok {
				continue
			}
			if ValidateLeanIdent(v.Name) != nil {
				continue
			}
			premise, concl, matched := pdMatchImplicationChain(iu, iv)
			if !matched {
				continue
			}

			var stmt string
			if len(iu.Binders) > 0 {
				stmt = pdFormatBinders(iu.Binders) + ", " + premise + " → " + concl
			} else {
				stmt = premise + " → " + concl
			}
			if ValidateLeanStatement(stmt) != nil {
				continue
			}
			canonStmt := pdCanonicalizeStmt(stmt)
			if _, exists := existingStmts[canonStmt]; exists {
				continue
			}
			if _, dup := emittedStmts[canonStmt]; dup {
				continue
			}

			proofBody := pdBuildChainProof(iu.Binders, u.Name, v.Name)
			candName := pdUniqueIdent(pdSanitizeIdent("cmp_chain_"+u.Name+"_"+v.Name), emittedNames)
			if ValidateLeanIdent(candName) != nil {
				continue
			}

			domain, reuse := pdCombineDomains(u.Domain, v.Domain)
			emittedStmts[canonStmt] = struct{}{}
			emittedNames[candName] = struct{}{}
			candidates = append(candidates, MinedLemmaCandidate{
				Name:             candName,
				Operator:         CompressOpComposeChain,
				Domain:           domain,
				Statement:        stmt,
				ProofBody:        proofBody,
				SourceLemmas:     []string{u.Name, v.Name},
				CrossDomainReuse: reuse,
				Description:      fmt.Sprintf("Composed implication chain from %s and %s", u.Name, v.Name),
			})
		}
	}

	sort.Slice(candidates, func(i, j int) bool {
		if candidates[i].CrossDomainReuse != candidates[j].CrossDomainReuse {
			return candidates[i].CrossDomainReuse > candidates[j].CrossDomainReuse
		}
		return candidates[i].Name < candidates[j].Name
	})
	return candidates
}

// AntiUnifyStatements computes least-general generalizations (LGG) over pairs of verified
// theorems in the DAG that share the same syntactic skeleton and differ only at aligned
// numeric constant positions, replacing differing constants with a fresh universally-quantified
// Nat variable (e.g., `∀ n : Nat, 2 * (n + 1) = 2 * n + 2` + `∀ n : Nat, 3 * (n + 1) = 3 * n + 3`
// -> `∀ (k n : Nat), k * (n + 1) = k * n + k`).
func AntiUnifyStatements(dag *CanonicalProofDAG) []MinedLemmaCandidate {
	if dag == nil || len(dag.Nodes) < 2 {
		return nil
	}

	existingStmts := make(map[string]struct{}, len(dag.Nodes))
	type pdParsedNode struct {
		node    ProofDAGNode
		binders []pdBinder
		body    string
	}
	var verified []pdParsedNode
	for _, n := range dag.Nodes {
		existingStmts[n.CanonicalStmt] = struct{}{}
		if !n.VerifiedByLean {
			continue
		}
		binders, body := pdParseBinders(n.Statement)
		verified = append(verified, pdParsedNode{
			node:    n,
			binders: binders,
			body:    body,
		})
	}

	type pdCandAcc struct {
		cand    MinedLemmaCandidate
		sources map[string]struct{}
		domains map[string]struct{}
	}
	byCanonStmt := make(map[string]*pdCandAcc)
	emittedNames := make(map[string]struct{})

	for i := 0; i < len(verified); i++ {
		for j := i + 1; j < len(verified); j++ {
			a, b := verified[i], verified[j]
			if !pdBindersCompatible(a.binders, b.binders) {
				continue
			}
			bodyB := pdAlphaRenameBinders(b.body, b.binders, a.binders)
			toksA := pdTokenizeLean(a.body)
			toksB := pdTokenizeLean(bodyB)
			if len(toksA) == 0 || len(toksA) != len(toksB) {
				continue
			}

			genToks, freshVar, ok := pdAntiUnifyTokens(toksA, toksB, a.binders)
			if !ok {
				continue
			}
			genBody := pdFormatTokens(genToks)
			genBinders := make([]pdBinder, 0, len(a.binders)+1)
			genBinders = append(genBinders, pdBinder{Name: freshVar, Type: "Nat"})
			genBinders = append(genBinders, a.binders...)

			genStmt := pdFormatBinders(genBinders) + ", " + genBody
			if ValidateLeanStatement(genStmt) != nil {
				continue
			}
			canonStmt := pdCanonicalizeStmt(genStmt)
			if _, exists := existingStmts[canonStmt]; exists {
				continue
			}

			if acc, dup := byCanonStmt[canonStmt]; dup {
				acc.sources[a.node.Name] = struct{}{}
				acc.sources[b.node.Name] = struct{}{}
				if a.node.Domain != "" {
					acc.domains[a.node.Domain] = struct{}{}
				}
				if b.node.Domain != "" {
					acc.domains[b.node.Domain] = struct{}{}
				}
				continue
			}

			proofBody := pdSynthesizeCandidateProof(genStmt)
			candName := pdUniqueIdent(pdSanitizeIdent("cmp_antiunify_"+a.node.Name+"_"+b.node.Name), emittedNames)
			if ValidateLeanIdent(candName) != nil {
				continue
			}
			emittedNames[candName] = struct{}{}

			domain, _ := pdCombineDomains(a.node.Domain, b.node.Domain)
			sources := map[string]struct{}{
				a.node.Name: {},
				b.node.Name: {},
			}
			domains := make(map[string]struct{})
			if a.node.Domain != "" {
				domains[a.node.Domain] = struct{}{}
			}
			if b.node.Domain != "" {
				domains[b.node.Domain] = struct{}{}
			}
			byCanonStmt[canonStmt] = &pdCandAcc{
				cand: MinedLemmaCandidate{
					Name:        candName,
					Operator:    CompressOpAntiUnify,
					Domain:      domain,
					Statement:   genStmt,
					ProofBody:   proofBody,
					Description: fmt.Sprintf("Anti-unified generalization of %s and %s over fresh Nat parameter %s", a.node.Name, b.node.Name, freshVar),
				},
				sources: sources,
				domains: domains,
			}
		}
	}

	candidates := make([]MinedLemmaCandidate, 0, len(byCanonStmt))
	for _, acc := range byCanonStmt {
		acc.cand.SourceLemmas = pdSortedKeys(acc.sources)
		acc.cand.CrossDomainReuse = len(acc.domains)
		if acc.cand.CrossDomainReuse == 0 && len(acc.cand.SourceLemmas) > 0 {
			acc.cand.CrossDomainReuse = 1
		}
		candidates = append(candidates, acc.cand)
	}

	sort.Slice(candidates, func(i, j int) bool {
		if candidates[i].CrossDomainReuse != candidates[j].CrossDomainReuse {
			return candidates[i].CrossDomainReuse > candidates[j].CrossDomainReuse
		}
		return candidates[i].Name < candidates[j].Name
	})
	return candidates
}

// MinimizeAssumptions inspects verified implication theorems `∀ vars, H_1 → H_2 → ... → H_m → C`
// (m >= 2) and generates candidate strengthened theorems dropping each individual hypothesis H_i,
// pairing each with a clean candidate proof body to be kernel-checked in Lean 4!
func MinimizeAssumptions(dag *CanonicalProofDAG) []MinedLemmaCandidate {
	if dag == nil || len(dag.Nodes) == 0 {
		return nil
	}

	existingStmts := make(map[string]struct{}, len(dag.Nodes))
	for _, n := range dag.Nodes {
		existingStmts[n.CanonicalStmt] = struct{}{}
	}

	emittedStmts := make(map[string]struct{})
	emittedNames := make(map[string]struct{})
	var candidates []MinedLemmaCandidate

	for _, n := range dag.Nodes {
		if !n.VerifiedByLean {
			continue
		}
		binders, body := pdParseBinders(n.Statement)
		parts := pdSplitTopLevelArrows(body)
		if len(parts) < 3 {
			continue
		}
		numHyps := len(parts) - 1
		for dropIdx := 0; dropIdx < numHyps; dropIdx++ {
			remaining := make([]string, 0, len(parts)-1)
			for k, part := range parts {
				if k == dropIdx {
					continue
				}
				remaining = append(remaining, part)
			}
			remBody := strings.Join(remaining, " → ")
			usedIdents := pdExtractIdents(remBody)
			var activeBinders []pdBinder
			for _, b := range binders {
				if _, used := usedIdents[b.Name]; used {
					activeBinders = append(activeBinders, b)
				}
			}

			var candStmt string
			if len(activeBinders) > 0 {
				candStmt = pdFormatBinders(activeBinders) + ", " + remBody
			} else {
				candStmt = remBody
			}
			if ValidateLeanStatement(candStmt) != nil {
				continue
			}
			canonStmt := pdCanonicalizeStmt(candStmt)
			if _, exists := existingStmts[canonStmt]; exists {
				continue
			}
			if _, dup := emittedStmts[canonStmt]; dup {
				continue
			}

			proofBody := pdSynthesizeCandidateProof(candStmt)
			candName := pdUniqueIdent(pdSanitizeIdent(fmt.Sprintf("cmp_min_%s_drop%d", n.Name, dropIdx+1)), emittedNames)
			if ValidateLeanIdent(candName) != nil {
				continue
			}
			emittedStmts[canonStmt] = struct{}{}
			emittedNames[candName] = struct{}{}

			reuse := 0
			if n.Domain != "" {
				reuse = 1
			}
			candidates = append(candidates, MinedLemmaCandidate{
				Name:             candName,
				Operator:         CompressOpMinimizeAssumptions,
				Domain:           n.Domain,
				Statement:        candStmt,
				ProofBody:        proofBody,
				SourceLemmas:     []string{n.Name},
				CrossDomainReuse: reuse,
				Description:      fmt.Sprintf("Strengthened %s by dropping hypothesis #%d (%s)", n.Name, dropIdx+1, parts[dropIdx]),
			})
		}
	}

	sort.Slice(candidates, func(i, j int) bool {
		return candidates[i].Name < candidates[j].Name
	})
	return candidates
}

// --- Unexported helpers (all prefixed with pd) ---

func pdMergeRawNodes(nodeHash string, group []pdRawNode) ProofDAGNode {
	var bestName, bestDomain, bestStmt, bestProof, bestAxioms, bestSearchID string
	verified := false
	usedSet := make(map[string]struct{})

	for _, r := range group {
		if r.verifiedByLean {
			verified = true
		}
		if r.name != "" && (bestName == "" || r.name < bestName) {
			bestName = r.name
		}
		if r.domain != "" && (bestDomain == "" || r.domain < bestDomain) {
			bestDomain = r.domain
		}
		if r.statement != "" && (bestStmt == "" || r.statement < bestStmt) {
			bestStmt = r.statement
		}
		if r.proofBody != "" && (bestProof == "" || r.proofBody < bestProof) {
			bestProof = r.proofBody
		}
		if r.axioms != "" && (bestAxioms == "" || r.axioms < bestAxioms) {
			bestAxioms = r.axioms
		}
		if r.sourceSearchID != "" && (bestSearchID == "" || r.sourceSearchID < bestSearchID) {
			bestSearchID = r.sourceSearchID
		}
		for _, u := range r.usedLemmas {
			u = strings.TrimSpace(u)
			if u != "" {
				usedSet[u] = struct{}{}
			}
		}
	}

	canonStmt := group[0].canonicalStmt
	canonProof := group[0].canonicalProof

	return ProofDAGNode{
		NodeHash:       nodeHash,
		Name:           bestName,
		Domain:         bestDomain,
		Statement:      bestStmt,
		CanonicalStmt:  canonStmt,
		ProofBody:      bestProof,
		CanonicalProof: canonProof,
		ProofBytes:     len(canonProof),
		VerifiedByLean: verified,
		Axioms:         bestAxioms,
		UsedLemmas:     pdSortedKeys(usedSet),
		SourceSearchID: bestSearchID,
	}
}

func pdCanonicalizeStmt(stmt string) string {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	if stripped, err := StripLeanComments(norm); err == nil {
		norm = stripped
	}
	toks := pdTokenizeLean(norm)
	for i, tok := range toks {
		switch tok {
		case "forall":
			toks[i] = "∀"
		case "->":
			toks[i] = "→"
		case "<->":
			toks[i] = "↔"
		case "<=":
			toks[i] = "≤"
		case ">=":
			toks[i] = "≥"
		case "!=":
			toks[i] = "≠"
		}
	}
	return pdFormatTokens(toks)
}

func pdCanonicalizeProof(proof string) string {
	norm := strings.ReplaceAll(proof, "\r\n", "\n")
	if stripped, err := StripLeanComments(norm); err == nil {
		norm = stripped
	}
	lines := strings.Split(norm, "\n")
	cleaned := make([]string, 0, len(lines))
	for _, line := range lines {
		c := pdCollapseSpaces(line)
		if c == "" {
			continue
		}
		if len(cleaned) == 0 {
			if c == "by" {
				continue
			}
			if strings.HasPrefix(c, "by ") {
				c = strings.TrimSpace(strings.TrimPrefix(c, "by "))
				if c == "" {
					continue
				}
			}
		}
		cleaned = append(cleaned, c)
	}
	return strings.Join(cleaned, "\n")
}

func pdCollapseSpaces(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func pdNodeHash(canonStmt, canonProof string) string {
	payload := fmt.Sprintf("v1|stmt:%d:%s|proof:%d:%s", len(canonStmt), canonStmt, len(canonProof), canonProof)
	sum := sha256.Sum256([]byte(payload))
	return hex.EncodeToString(sum[:])
}

func pdStepHash(canonStep string) string {
	sum := sha256.Sum256([]byte("v1|step:" + canonStep))
	return hex.EncodeToString(sum[:])
}

func pdDAGHash(nodes []ProofDAGNode, edges []ProofDAGEdge) string {
	var b strings.Builder
	b.WriteString("v1|dag")
	for _, n := range nodes {
		fmt.Fprintf(&b, "|N:%s:%s:%s:%t", n.NodeHash, n.Name, n.Domain, n.VerifiedByLean)
	}
	for _, e := range edges {
		fmt.Fprintf(&b, "|E:%s:%s:%s", e.FromHash, e.ToHash, e.Kind)
	}
	sum := sha256.Sum256([]byte(b.String()))
	return hex.EncodeToString(sum[:])
}

func pdExtractProofSteps(canonProof string) []string {
	if canonProof == "" {
		return nil
	}
	var steps []string
	for _, line := range strings.Split(canonProof, "\n") {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		// Strip leading Lean tactic bullet markers ("· " or "| ").
		for strings.HasPrefix(line, "·") || strings.HasPrefix(line, "|") {
			if strings.HasPrefix(line, "·") {
				line = strings.TrimSpace(strings.TrimPrefix(line, "·"))
			} else {
				line = strings.TrimSpace(strings.TrimPrefix(line, "|"))
			}
		}
		if line == "" {
			continue
		}
		for _, part := range pdSplitTopLevelSemicolons(line) {
			step := pdCollapseSpaces(part)
			if step == "" || step == "by" || step == "·" {
				continue
			}
			steps = append(steps, step)
		}
	}
	return steps
}

func pdSplitTopLevelSemicolons(s string) []string {
	var parts []string
	depth := 0
	inStr := false
	escaped := false
	start := 0
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if inStr {
			if escaped {
				escaped = false
			} else if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inStr = false
			}
			continue
		}
		switch ch {
		case '"':
			inStr = true
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ';':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, s[start:])
	return parts
}

func pdParseBinders(stmt string) ([]pdBinder, string) {
	rest := strings.TrimSpace(stmt)
	var binders []pdBinder

	for {
		var afterQuant string
		if strings.HasPrefix(rest, "∀") {
			afterQuant = strings.TrimSpace(strings.TrimPrefix(rest, "∀"))
		} else if strings.HasPrefix(rest, "forall") && len(rest) > len("forall") && unicode.IsSpace(rune(rest[len("forall")])) {
			afterQuant = strings.TrimSpace(rest[len("forall"):])
		} else {
			break
		}

		commaIdx := pdIndexTopLevelByte(afterQuant, ',')
		if commaIdx < 0 {
			break
		}
		header := strings.TrimSpace(afterQuant[:commaIdx])
		parsed, ok := pdParseBinderHeader(header)
		if !ok || len(parsed) == 0 {
			break
		}
		binders = append(binders, parsed...)
		rest = strings.TrimSpace(afterQuant[commaIdx+1:])
	}

	return binders, rest
}

func pdParseBinderHeader(header string) ([]pdBinder, bool) {
	header = strings.TrimSpace(header)
	if header == "" {
		return nil, false
	}

	// Case 1: Parenthesized binder groups: `(a b : Nat) (c : Int)` or `{a : Nat}`.
	if header[0] == '(' || header[0] == '{' || header[0] == '[' {
		var out []pdBinder
		i := 0
		for i < len(header) {
			for i < len(header) && unicode.IsSpace(rune(header[i])) {
				i++
			}
			if i >= len(header) {
				break
			}
			open := header[i]
			var closeCh byte
			switch open {
			case '(':
				closeCh = ')'
			case '{':
				closeCh = '}'
			case '[':
				closeCh = ']'
			default:
				return nil, false
			}
			depth := 0
			start := i + 1
			end := -1
			for j := i; j < len(header); j++ {
				if header[j] == open {
					depth++
				} else if header[j] == closeCh {
					depth--
					if depth == 0 {
						end = j
						break
					}
				}
			}
			if end < 0 {
				return nil, false
			}
			group, ok := pdParseSingleBinderGroup(header[start:end])
			if !ok {
				return nil, false
			}
			out = append(out, group...)
			i = end + 1
		}
		return out, len(out) > 0
	}

	// Case 2: Unparenthesized binder group: `a b : Nat`.
	return pdParseSingleBinderGroup(header)
}

func pdParseSingleBinderGroup(group string) ([]pdBinder, bool) {
	colonIdx := pdIndexTopLevelByte(group, ':')
	if colonIdx < 0 {
		return nil, false
	}
	namesPart := strings.TrimSpace(group[:colonIdx])
	typePart := pdCollapseSpaces(group[colonIdx+1:])
	if namesPart == "" || typePart == "" {
		return nil, false
	}
	names := strings.Fields(namesPart)
	out := make([]pdBinder, 0, len(names))
	for _, name := range names {
		if ValidateLeanIdent(name) != nil {
			return nil, false
		}
		out = append(out, pdBinder{Name: name, Type: typePart})
	}
	return out, len(out) > 0
}

func pdFormatBinders(binders []pdBinder) string {
	if len(binders) == 0 {
		return ""
	}
	type pdGroup struct {
		names []string
		typ   string
	}
	var groups []pdGroup
	for _, b := range binders {
		if len(groups) > 0 && groups[len(groups)-1].typ == b.Type {
			groups[len(groups)-1].names = append(groups[len(groups)-1].names, b.Name)
		} else {
			groups = append(groups, pdGroup{names: []string{b.Name}, typ: b.Type})
		}
	}
	if len(groups) == 1 && len(groups[0].names) == 1 {
		return fmt.Sprintf("∀ %s : %s", groups[0].names[0], groups[0].typ)
	}
	parts := make([]string, 0, len(groups))
	for _, g := range groups {
		parts = append(parts, fmt.Sprintf("(%s : %s)", strings.Join(g.names, " "), g.typ))
	}
	return "∀ " + strings.Join(parts, " ")
}

func pdIndexTopLevelByte(s string, target byte) int {
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		default:
			if depth == 0 && s[i] == target {
				return i
			}
		}
	}
	return -1
}

func pdSplitTopLevelArrows(body string) []string {
	var parts []string
	depth := 0
	start := 0
	i := 0
	for i < len(body) {
		ch := body[i]
		switch ch {
		case '(', '[', '{':
			depth++
			i++
			continue
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			i++
			continue
		}
		if depth == 0 {
			// Stop splitting at a nested top-level universal quantifier (binds to the right).
			if strings.HasPrefix(body[i:], "∀") ||
				(strings.HasPrefix(body[i:], "forall") &&
					(i == 0 || !pdIsIdentPart(body[i-1])) &&
					i+len("forall") < len(body) && unicode.IsSpace(rune(body[i+len("forall")]))) {
				break
			}
			if strings.HasPrefix(body[i:], "→") {
				parts = append(parts, strings.TrimSpace(body[start:i]))
				i += len("→")
				start = i
				continue
			}
			if strings.HasPrefix(body[i:], "->") {
				parts = append(parts, strings.TrimSpace(body[start:i]))
				i += 2
				start = i
				continue
			}
		}
		i++
	}
	tail := strings.TrimSpace(body[start:])
	if tail != "" || len(parts) > 0 {
		parts = append(parts, tail)
	}
	return parts
}

func pdParseImplication(stmt string) (*pdImplication, bool) {
	binders, body := pdParseBinders(stmt)
	parts := pdSplitTopLevelArrows(body)
	if len(parts) != 2 {
		return nil, false
	}
	if parts[0] == "" || parts[1] == "" {
		return nil, false
	}
	return &pdImplication{
		Binders: binders,
		Premise: parts[0],
		Concl:   parts[1],
	}, true
}

func pdBindersCompatible(a, b []pdBinder) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if pdCanonicalizeStmt(a[i].Type) != pdCanonicalizeStmt(b[i].Type) {
			return false
		}
	}
	return true
}

func pdAlphaRenameBinders(expr string, fromBinders, toBinders []pdBinder) string {
	if len(fromBinders) != len(toBinders) || len(fromBinders) == 0 {
		return expr
	}
	renameMap := make(map[string]string, len(fromBinders))
	hasDiff := false
	for i := range fromBinders {
		if fromBinders[i].Name != toBinders[i].Name {
			renameMap[fromBinders[i].Name] = toBinders[i].Name
			hasDiff = true
		}
	}
	if !hasDiff {
		return expr
	}
	toks := pdTokenizeLean(expr)
	for i, tok := range toks {
		if repl, ok := renameMap[tok]; ok {
			toks[i] = repl
		}
	}
	return pdFormatTokens(toks)
}

func pdMatchImplicationChain(u, v *pdImplication) (string, string, bool) {
	if !pdBindersCompatible(u.Binders, v.Binders) {
		return "", "", false
	}
	vPremise := pdAlphaRenameBinders(v.Premise, v.Binders, u.Binders)
	vConcl := pdAlphaRenameBinders(v.Concl, v.Binders, u.Binders)
	if pdCanonicalizeStmt(u.Concl) != pdCanonicalizeStmt(vPremise) {
		return "", "", false
	}
	if pdCanonicalizeStmt(u.Premise) == pdCanonicalizeStmt(vConcl) {
		return "", "", false
	}
	return u.Premise, vConcl, true
}

func pdBuildChainProof(binders []pdBinder, l1Name, l2Name string) string {
	used := make(map[string]struct{}, len(binders))
	varNames := make([]string, 0, len(binders))
	for _, b := range binders {
		used[b.Name] = struct{}{}
		varNames = append(varNames, b.Name)
	}
	hName := "h"
	if _, clash := used[hName]; clash {
		for idx := 0; ; idx++ {
			cand := fmt.Sprintf("h%d", idx)
			if _, ok := used[cand]; !ok {
				hName = cand
				break
			}
		}
	}
	if len(varNames) == 0 {
		return fmt.Sprintf("intro %s\nexact %s (%s %s)", hName, l2Name, l1Name, hName)
	}
	vars := strings.Join(varNames, " ")
	return fmt.Sprintf("intro %s %s\nexact %s %s (%s %s %s)", vars, hName, l2Name, vars, l1Name, vars, hName)
}

func pdAntiUnifyTokens(toksA, toksB []string, binders []pdBinder) ([]string, string, bool) {
	var diffIdx []int
	for i := range toksA {
		if toksA[i] != toksB[i] {
			diffIdx = append(diffIdx, i)
		}
	}
	if len(diffIdx) == 0 {
		return nil, "", false
	}

	valsA := make([]int64, len(diffIdx))
	valsB := make([]int64, len(diffIdx))
	for k, idx := range diffIdx {
		if !pdIsNatLiteral(toksA[idx]) || !pdIsNatLiteral(toksB[idx]) {
			return nil, "", false
		}
		va, errA := strconv.ParseInt(toksA[idx], 10, 64)
		vb, errB := strconv.ParseInt(toksB[idx], 10, 64)
		if errA != nil || errB != nil || va == vb {
			return nil, "", false
		}
		valsA[k] = va
		valsB[k] = vb
	}

	baseA, baseB := valsA[0], valsB[0]
	used := make(map[string]struct{}, len(binders)+len(toksA))
	for _, b := range binders {
		used[b.Name] = struct{}{}
	}
	for _, tok := range toksA {
		if pdIsIdent(tok) {
			used[tok] = struct{}{}
		}
	}
	freshVar := pdFreshVar(used)

	// Build replacement token sequences for each differing position.
	replacements := make(map[int][]string, len(diffIdx))
	for k, idx := range diffIdx {
		va, vb := valsA[k], valsB[k]
		switch {
		case va == baseA && vb == baseB:
			replacements[idx] = []string{freshVar}
		case baseA > 0 && baseB > 0 && va%baseA == 0 && vb == (va/baseA)*baseB && va/baseA >= 2:
			mult := strconv.FormatInt(va/baseA, 10)
			replacements[idx] = []string{"(", mult, "*", freshVar, ")"}
		case baseA > 0 && baseB > 0 && va == baseA*baseA && vb == baseB*baseB:
			replacements[idx] = []string{"(", freshVar, "*", freshVar, ")"}
		case va > baseA && va-baseA == vb-baseB:
			off := strconv.FormatInt(va-baseA, 10)
			replacements[idx] = []string{"(", freshVar, "+", off, ")"}
		default:
			return nil, "", false
		}
	}

	out := make([]string, 0, len(toksA)+len(diffIdx)*4)
	for i, tok := range toksA {
		if rep, ok := replacements[i]; ok {
			out = append(out, rep...)
		} else {
			out = append(out, tok)
		}
	}
	return out, freshVar, true
}

func pdFreshVar(used map[string]struct{}) string {
	candidates := []string{"k", "c", "m", "a", "b", "d", "p", "q", "r", "s"}
	for _, cand := range candidates {
		if _, ok := used[cand]; !ok {
			return cand
		}
	}
	for i := 0; ; i++ {
		cand := fmt.Sprintf("k%d", i)
		if _, ok := used[cand]; !ok {
			return cand
		}
	}
}

func pdSynthesizeCandidateProof(stmt string) string {
	if hit, ok := SynthesizeSymbolicProof(stmt); ok && strings.TrimSpace(hit.Tactic) != "" {
		return strings.TrimSpace(hit.Tactic)
	}
	return "grind"
}

func pdTokenizeLean(s string) []string {
	var toks []string
	i := 0
	n := len(s)
	multiOps := []string{"<->", "->", "<-", "<=", ">=", "!=", ":=", "::", "++", "&&", "||"}

	for i < n {
		if unicode.IsSpace(rune(s[i])) {
			i++
			continue
		}
		// Multi-char ASCII operators.
		matchedOp := false
		for _, op := range multiOps {
			if strings.HasPrefix(s[i:], op) {
				toks = append(toks, op)
				i += len(op)
				matchedOp = true
				break
			}
		}
		if matchedOp {
			continue
		}
		// UTF-8 multi-byte symbols (∀, →, ↔, ≤, ≥, ≠, ∧, ∨, ¬, ∃, etc.).
		if s[i] >= 0x80 {
			r := []rune(s[i:])[0]
			rl := len(string(r))
			toks = append(toks, s[i:i+rl])
			i += rl
			continue
		}
		// Integer literal.
		if s[i] >= '0' && s[i] <= '9' {
			start := i
			for i < n && s[i] >= '0' && s[i] <= '9' {
				i++
			}
			toks = append(toks, s[start:i])
			continue
		}
		// Identifier (including dotted identifiers like Nat.add).
		if (s[i] >= 'A' && s[i] <= 'Z') || (s[i] >= 'a' && s[i] <= 'z') || s[i] == '_' {
			start := i
			i++
			for i < n && (pdIsIdentPart(s[i]) || s[i] == '\'') {
				i++
			}
			toks = append(toks, s[start:i])
			continue
		}
		// Single ASCII punctuation / operator.
		toks = append(toks, s[i:i+1])
		i++
	}
	return toks
}

func pdFormatTokens(toks []string) string {
	if len(toks) == 0 {
		return ""
	}
	var b strings.Builder
	for i, tok := range toks {
		if i > 0 {
			prev := toks[i-1]
			noSpace := prev == "(" || prev == "[" || prev == "{" || prev == "." || prev == "¬" ||
				tok == ")" || tok == "]" || tok == "}" || tok == "," || tok == ";" || tok == "."
			if !noSpace {
				b.WriteByte(' ')
			}
		}
		b.WriteString(tok)
	}
	return b.String()
}

func pdIsNatLiteral(tok string) bool {
	if tok == "" {
		return false
	}
	for i := 0; i < len(tok); i++ {
		if tok[i] < '0' || tok[i] > '9' {
			return false
		}
	}
	return true
}

func pdIsIdent(tok string) bool {
	if tok == "" {
		return false
	}
	c0 := tok[0]
	if !((c0 >= 'A' && c0 <= 'Z') || (c0 >= 'a' && c0 <= 'z') || c0 == '_') {
		return false
	}
	for i := 1; i < len(tok); i++ {
		if !pdIsIdentPart(tok[i]) && tok[i] != '\'' {
			return false
		}
	}
	return true
}

func pdIsIdentPart(b byte) bool {
	return (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z') || (b >= '0' && b <= '9') || b == '_'
}

func pdExtractIdents(s string) map[string]struct{} {
	out := make(map[string]struct{})
	for _, tok := range pdTokenizeLean(s) {
		if pdIsIdent(tok) {
			out[tok] = struct{}{}
		}
	}
	return out
}

func pdSanitizeIdent(raw string) string {
	var b strings.Builder
	for i := 0; i < len(raw); i++ {
		ch := raw[i]
		if pdIsIdentPart(ch) {
			b.WriteByte(ch)
		} else {
			b.WriteByte('_')
		}
	}
	s := b.String()
	if s == "" || (s[0] >= '0' && s[0] <= '9') {
		s = "cmp_" + s
	}
	if len(s) > 64 {
		sum := sha256.Sum256([]byte(raw))
		s = s[:55] + "_" + hex.EncodeToString(sum[:4])
	}
	return s
}

func pdUniqueIdent(base string, used map[string]struct{}) string {
	if _, ok := used[base]; !ok {
		return base
	}
	for i := 2; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if _, ok := used[cand]; !ok {
			return cand
		}
	}
}

func pdCombineDomains(d1, d2 string) (string, int) {
	d1 = strings.TrimSpace(d1)
	d2 = strings.TrimSpace(d2)
	switch {
	case d1 == "" && d2 == "":
		return "", 0
	case d1 != "" && d2 == "":
		return d1, 1
	case d1 == "" && d2 != "":
		return d2, 1
	case d1 == d2:
		return d1, 1
	default:
		if d1 < d2 {
			return d1, 2
		}
		return d2, 2
	}
}

func pdSortedKeys(m map[string]struct{}) []string {
	if len(m) == 0 {
		return nil
	}
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}
