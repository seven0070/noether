package vade

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"unicode"
)

const (
	bm25MethodName = "bm25_fields"
	bm25K1         = 1.2
	bm25B          = 0.75
	bm25MaxQuery   = 200
)

var pmDeclHeaderRe = regexp.MustCompile(`^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)`)

// PremiseHit matches the OpenAPI 3.0.3 /api/v1/premise result schema while adding
// explicit local/external provenance (`PINNED_SUBSTRATE`, `VERIFIED_LIBRARY`, or
// `EXTERNAL_REMOTE_HINT`).
type PremiseHit struct {
	File      string  `json:"file"`
	Kind      string  `json:"kind"`
	Line      int     `json:"line"`
	Name      string  `json:"name"`
	Namespace string  `json:"namespace"`
	Score     float64 `json:"score"`
	Signature string  `json:"signature"`
	Source    string  `json:"source,omitempty"`
}

// PremiseSearchResult is the structured output of LocalPremiseIndex.Search.
type PremiseSearchResult struct {
	Method      string       `json:"method"`
	OK          bool         `json:"ok"`
	Query       string       `json:"query"`
	IndexedDocs int          `json:"indexed_docs"`
	Results     []PremiseHit `json:"results"`
}

type pmDoc struct {
	hit        PremiseHit
	nameTokens []string
	sigTokens  []string
	nsTokens   []string
	kindTokens []string
}

// LocalPremiseIndex is a zero-dependency field-weighted BM25 index over
// pinned substrate/ declarations and promoted $NOETHER_HOME/library/ modules.
type LocalPremiseIndex struct {
	docs        []pmDoc
	df          map[string]int
	avgNameLen  float64
	avgSigLen   float64
	avgNSLen    float64
	avgKindLen  float64
}

// BuildLocalPremiseIndex scans pinned substrate/ (NoetherSubstrate/*.lean) and
// the active promoted runtime library ($NOETHER_HOME/library/current/NoetherLib/*.lean)
// into a deterministic BM25-fields search index.
func BuildLocalPremiseIndex(home, lakeDir string) (*LocalPremiseIndex, error) {
	docs := make([]pmDoc, 0, 256)

	if trimmed := strings.TrimSpace(lakeDir); trimmed != "" {
		subDir := filepath.Join(trimmed, "NoetherSubstrate")
		if entries, err := os.ReadDir(subDir); err == nil {
			sort.Slice(entries, func(i, j int) bool { return entries[i].Name() < entries[j].Name() })
			for _, e := range entries {
				if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
					continue
				}
				full := filepath.Join(subDir, e.Name())
				rel := filepath.ToSlash(filepath.Join("NoetherSubstrate", e.Name()))
				modNS := "NoetherSubstrate." + strings.TrimSuffix(e.Name(), ".lean")
				parsed, pErr := pmParseLeanFile(full, rel, modNS, "PINNED_SUBSTRATE")
				if pErr == nil {
					docs = append(docs, parsed...)
				}
			}
		}
	}

	if strings.TrimSpace(home) != "" {
		resolved := ResolveNoetherHome(home)
		if st := InspectVerifiedLibrary(resolved); st != nil && st.Initialized && st.ActiveLibraryHash != "" {
			libDir := filepath.Join(VerifiedLibraryRoot(resolved), "versions", st.ActiveLibraryHash, "NoetherLib")
			if entries, err := os.ReadDir(libDir); err == nil {
				sort.Slice(entries, func(i, j int) bool { return entries[i].Name() < entries[j].Name() })
				for _, e := range entries {
					if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
						continue
					}
					full := filepath.Join(libDir, e.Name())
					rel := filepath.ToSlash(filepath.Join("NoetherLib", e.Name()))
					modNS := "NoetherLib." + strings.TrimSuffix(e.Name(), ".lean")
					parsed, pErr := pmParseLeanFile(full, rel, modNS, "VERIFIED_LIBRARY")
					if pErr == nil {
						docs = append(docs, parsed...)
					}
				}
			}
		}
	}

	idx := &LocalPremiseIndex{
		docs: docs,
		df:   make(map[string]int),
	}
	var sumName, sumSig, sumNS, sumKind float64
	for _, d := range docs {
		sumName += float64(len(d.nameTokens))
		sumSig += float64(len(d.sigTokens))
		sumNS += float64(len(d.nsTokens))
		sumKind += float64(len(d.kindTokens))
		seen := make(map[string]bool)
		for _, tok := range d.nameTokens {
			seen[tok] = true
		}
		for _, tok := range d.sigTokens {
			seen[tok] = true
		}
		for _, tok := range d.nsTokens {
			seen[tok] = true
		}
		for _, tok := range d.kindTokens {
			seen[tok] = true
		}
		for tok := range seen {
			idx.df[tok]++
		}
	}
	if n := float64(len(docs)); n > 0 {
		idx.avgNameLen = math.Max(1.0, sumName/n)
		idx.avgSigLen = math.Max(1.0, sumSig/n)
		idx.avgNSLen = math.Max(1.0, sumNS/n)
		idx.avgKindLen = math.Max(1.0, sumKind/n)
	}
	return idx, nil
}

// Count returns the total number of indexed declarations.
func (idx *LocalPremiseIndex) Count() int {
	if idx == nil {
		return 0
	}
	return len(idx.docs)
}

// DumpJSONL writes all indexed declarations deterministically sorted by
// (Source, File, Line, Name) as compact JSONL and returns (count, sha256Hex, err).
func (idx *LocalPremiseIndex) DumpJSONL(outPath string) (int, string, error) {
	if idx == nil {
		return 0, "", errors.New("vade: premise index is nil")
	}
	outPath = strings.TrimSpace(outPath)
	if outPath == "" {
		return 0, "", errors.New("vade: premise dump output path is required")
	}
	hits := make([]PremiseHit, len(idx.docs))
	for i, d := range idx.docs {
		hits[i] = d.hit
	}
	sort.Slice(hits, func(i, j int) bool {
		if hits[i].Source != hits[j].Source {
			return hits[i].Source < hits[j].Source
		}
		if hits[i].File != hits[j].File {
			return hits[i].File < hits[j].File
		}
		if hits[i].Line != hits[j].Line {
			return hits[i].Line < hits[j].Line
		}
		return hits[i].Name < hits[j].Name
	})
	var buf bytes.Buffer
	for _, h := range hits {
		raw, err := json.Marshal(h)
		if err != nil {
			return 0, "", err
		}
		buf.Write(raw)
		buf.WriteByte('\n')
	}
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return 0, "", err
	}
	data := buf.Bytes()
	if err := grWriteFileAtomic(outPath, data); err != nil {
		return 0, "", err
	}
	sum := sha256.Sum256(data)
	return len(hits), hex.EncodeToString(sum[:]), nil
}

// Search scores all indexed declarations against query using field-weighted BM25
// (name: 3.0x, signature: 1.5x, namespace: 1.0x, kind: 0.5x).
func (idx *LocalPremiseIndex) Search(query string, limit int) PremiseSearchResult {
	q := strings.TrimSpace(query)
	if len(q) > bm25MaxQuery {
		q = q[:bm25MaxQuery]
	}
	if limit <= 0 {
		limit = 10
	}
	if limit > 100 {
		limit = 100
	}
	res := PremiseSearchResult{
		Method:      bm25MethodName,
		OK:          true,
		Query:       q,
		IndexedDocs: idx.Count(),
		Results:     []PremiseHit{},
	}
	if idx == nil || len(idx.docs) == 0 || q == "" {
		return res
	}
	qTokens := pmTokenize(q)
	if len(qTokens) == 0 {
		return res
	}

	N := float64(len(idx.docs))
	scored := make([]PremiseHit, 0, len(idx.docs))
	for _, d := range idx.docs {
		score := 0.0
		nameTF := pmFreqMap(d.nameTokens)
		sigTF := pmFreqMap(d.sigTokens)
		nsTF := pmFreqMap(d.nsTokens)
		kindTF := pmFreqMap(d.kindTokens)

		for _, tok := range qTokens {
			df := float64(idx.df[tok])
			if df == 0 {
				continue
			}
			idf := math.Log(1.0 + (N-df+0.5)/(df+0.5))
			score += 3.0 * idf * pmBM25Term(float64(nameTF[tok]), float64(len(d.nameTokens)), idx.avgNameLen)
			score += 1.5 * idf * pmBM25Term(float64(sigTF[tok]), float64(len(d.sigTokens)), idx.avgSigLen)
			score += 1.0 * idf * pmBM25Term(float64(nsTF[tok]), float64(len(d.nsTokens)), idx.avgNSLen)
			score += 0.5 * idf * pmBM25Term(float64(kindTF[tok]), float64(len(d.kindTokens)), idx.avgKindLen)
		}
		if score > 0 {
			hit := d.hit
			hit.Score = math.Round(score*1e4) / 1e4
			scored = append(scored, hit)
		}
	}
	sort.Slice(scored, func(i, j int) bool {
		if scored[i].Score != scored[j].Score {
			return scored[i].Score > scored[j].Score
		}
		if scored[i].Name != scored[j].Name {
			return scored[i].Name < scored[j].Name
		}
		return scored[i].File < scored[j].File
	})
	if len(scored) > limit {
		scored = scored[:limit]
	}
	res.Results = scored
	return res
}

func pmBM25Term(tf, dl, avgdl float64) float64 {
	if tf <= 0 || avgdl <= 0 {
		return 0
	}
	denom := tf + bm25K1*(1.0-bm25B+bm25B*(dl/avgdl))
	return (tf * (bm25K1 + 1.0)) / denom
}

func pmFreqMap(tokens []string) map[string]int {
	m := make(map[string]int, len(tokens))
	for _, t := range tokens {
		m[t]++
	}
	return m
}

// pmTokenize splits Lean identifiers and queries on punctuation, underscores,
// dots, and camelCase boundaries, lowercasing every token.
func pmTokenize(text string) []string {
	var rawParts []string
	var cur strings.Builder
	flush := func() {
		if cur.Len() > 0 {
			rawParts = append(rawParts, cur.String())
			cur.Reset()
		}
	}
	runes := []rune(text)
	for i, r := range runes {
		if unicode.IsLetter(r) || unicode.IsDigit(r) {
			if i > 0 && unicode.IsUpper(r) && unicode.IsLower(runes[i-1]) {
				flush()
			}
			cur.WriteRune(unicode.ToLower(r))
		} else {
			flush()
		}
	}
	flush()
	out := make([]string, 0, len(rawParts))
	for _, p := range rawParts {
		if len(p) >= 2 || (len(p) == 1 && (p[0] >= '0' && p[0] <= '9')) {
			out = append(out, p)
		}
	}
	return out
}

func pmParseLeanFile(fullPath, relPath, defaultNS, source string) ([]pmDoc, error) {
	f, err := os.Open(fullPath)
	if err != nil {
		return nil, err
	}
	defer f.Close()

	var lines []string
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 2*1024*1024)
	for sc.Scan() {
		lines = append(lines, sc.Text())
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}

	nsStack := []string{}
	out := make([]pmDoc, 0)
	for i := 0; i < len(lines); i++ {
		trimmed := strings.TrimSpace(lines[i])
		if m := vlNamespaceRe.FindStringSubmatch(trimmed); m != nil {
			nsStack = append(nsStack, m[1])
			continue
		}
		if m := vlEndNamespaceRe.FindStringSubmatch(trimmed); m != nil {
			if len(nsStack) > 0 {
				nsStack = nsStack[:len(nsStack)-1]
			}
			continue
		}
		m := pmDeclHeaderRe.FindStringSubmatch(trimmed)
		if m == nil {
			continue
		}
		kind := m[1]
		name := m[2]
		ns := defaultNS
		if len(nsStack) > 0 {
			ns = strings.Join(nsStack, ".")
		}

		// Collect declaration signature up to ":=" or "where" (max 4 lines).
		var sigBuf strings.Builder
		for j := i; j < len(lines) && j < i+4; j++ {
			part := strings.TrimSpace(lines[j])
			if idx := strings.Index(part, ":="); idx >= 0 {
				part = strings.TrimSpace(part[:idx])
				if part != "" {
					if sigBuf.Len() > 0 {
						sigBuf.WriteByte(' ')
					}
					sigBuf.WriteString(part)
				}
				break
			}
			if part != "" {
				if sigBuf.Len() > 0 {
					sigBuf.WriteByte(' ')
				}
				sigBuf.WriteString(part)
			}
		}
		sig := strings.TrimSpace(sigBuf.String())
		if len(sig) > 240 {
			sig = sig[:240]
		}
		hit := PremiseHit{
			File:      relPath,
			Kind:      kind,
			Line:      i + 1,
			Name:      name,
			Namespace: ns,
			Signature: sig,
			Source:    source,
		}
		out = append(out, pmDoc{
			hit:        hit,
			nameTokens: pmTokenize(name),
			sigTokens:  pmTokenize(sig),
			nsTokens:   pmTokenize(ns),
			kindTokens: pmTokenize(kind),
		})
	}
	return out, nil
}
