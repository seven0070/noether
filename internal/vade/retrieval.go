package vade

import (
	"sort"
	"strings"
)

var retrievalStopTokens = map[string]bool{
	"forall": true,
	"nat":    true,
	"prop":   true,
	"true":   true,
	"false":  true,
	"by":     true,
	"have":   true,
	"intro":  true,
	"exact":  true,
	"the":    true,
	"and":    true,
	"for":    true,
}

func extractRetrievalTokens(name, stmt, domain string) map[string]bool {
	tokens := make(map[string]bool)
	addText := func(s string) {
		low := strings.ToLower(s)
		for _, tok := range reWordToken.FindAllString(low, -1) {
			// Split snake_case identifiers into sub-tokens too for better matching.
			if !retrievalStopTokens[tok] {
				tokens[tok] = true
			}
			for _, part := range strings.Split(tok, "_") {
				if len(part) >= 2 && !retrievalStopTokens[part] {
					tokens[part] = true
				}
			}
		}
		// Capture structural math operators.
		for _, op := range []struct {
			needle string
			tag    string
		}{
			{"%", "op_mod"},
			{"^", "op_pow"},
			{"*", "op_mul"},
			{"+", "op_add"},
			{"-", "op_sub"},
			{"/", "op_div"},
			{"∧", "op_and"},
			{`/\`, "op_and"},
			{"∨", "op_or"},
			{`\/`, "op_or"},
			{"→", "op_imp"},
			{"->", "op_imp"},
			{"↔", "op_iff"},
			{"<->", "op_iff"},
			{"≤", "op_le"},
			{"<=", "op_le"},
			{"≥", "op_ge"},
			{">=", "op_ge"},
			{"length", "op_length"},
			{"list", "op_list"},
		} {
			if strings.Contains(low, op.needle) {
				tokens[op.tag] = true
			}
		}
	}
	addText(name)
	addText(stmt)
	if domain != "" {
		tokens["dom_"+strings.ToLower(strings.TrimSpace(domain))] = true
	}
	return tokens
}

// SelectRelevantLemmas ranks prior verified lemmas against conj, selects up to topK
// highest-scoring entries, expands their transitive proof dependencies from earlier
// lemmas in all (so emitted Lean preambles always type-check), and returns the
// dependency-closed slice in original insertion order.
// When topK <= 0 or len(all) <= topK, a copy of all is returned.
func SelectRelevantLemmas(conj LeanConjecture, all []VerifiedLemma, topK int) []VerifiedLemma {
	if len(all) == 0 {
		return nil
	}
	if topK <= 0 || len(all) <= topK {
		out := make([]VerifiedLemma, len(all))
		copy(out, all)
		return out
	}

	targetTokens := extractRetrievalTokens(conj.Name, conj.Statement, conj.Domain)
	targetDomain := strings.ToLower(strings.TrimSpace(conj.Domain))
	targetNorm := normalizeStatementKey(conj.Statement)
	helperPrefix := conj.Name + "_"

	type scoredLemma struct {
		idx   int
		score float64
	}
	scored := make([]scoredLemma, len(all))
	indexByName := make(map[string]int, len(all))
	for i, l := range all {
		indexByName[l.Name] = i
		lToks := extractRetrievalTokens(l.Name, l.Statement, l.Domain)
		score := 0.0
		if normalizeStatementKey(l.Statement) == targetNorm {
			score += 100.0
		}
		for tok := range targetTokens {
			if lToks[tok] {
				if strings.HasPrefix(tok, "dom_") {
					score += 4.0
				} else if strings.HasPrefix(tok, "op_") {
					score += 1.5
				} else {
					score += 2.0
				}
			}
		}
		if targetDomain != "" && strings.ToLower(strings.TrimSpace(l.Domain)) == targetDomain {
			score += 3.0
		}
		// Helper sub-lemmas generated for this exact conjecture get strong priority.
		if strings.HasPrefix(l.Name, helperPrefix) {
			score += 20.0
		}
		// Mild recency tie-breaker.
		score += float64(i) * 0.01
		scored[i] = scoredLemma{idx: i, score: score}
	}

	sort.Slice(scored, func(i, j int) bool {
		if scored[i].score != scored[j].score {
			return scored[i].score > scored[j].score
		}
		return scored[i].idx > scored[j].idx
	})

	selected := make(map[int]bool, topK)
	queue := make([]int, 0, topK)
	for i := 0; i < topK && i < len(scored); i++ {
		idx := scored[i].idx
		selected[idx] = true
		queue = append(queue, idx)
	}

	// Expand transitive dependencies backwards to earlier lemmas referenced in ProofBody.
	for head := 0; head < len(queue); head++ {
		curIdx := queue[head]
		body := strings.ReplaceAll(all[curIdx].ProofBody, "\r\n", "\n")
		stripped, err := StripLeanComments(body)
		if err != nil {
			continue
		}
		for _, tok := range reWordToken.FindAllString(stripped, -1) {
			depIdx, ok := indexByName[tok]
			if !ok || depIdx >= curIdx || selected[depIdx] {
				continue
			}
			selected[depIdx] = true
			queue = append(queue, depIdx)
		}
	}

	out := make([]VerifiedLemma, 0, len(selected))
	for i, l := range all {
		if selected[i] {
			out = append(out, l)
		}
	}
	return out
}

// PreambleFor renders the selected verified lemmas in order as Lean 4 source.
func PreambleFor(lemmas []VerifiedLemma) string {
	var sb strings.Builder
	for _, l := range lemmas {
		sb.WriteString(renderLeanTheorem(l.Name, l.Statement, l.ProofBody))
		sb.WriteByte('\n')
	}
	return EnsureCoreDefs(sb.String())
}
