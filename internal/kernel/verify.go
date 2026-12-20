package kernel

import (
	"bytes"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
	"time"

	"noether/internal/diag"
	"noether/internal/num"
	"noether/internal/sat/rup"
)

const (
	// SchemaV1 is the canonical v1 proof certificate schema identifier.
	SchemaV1 = "cert/v1"
	// SchemaV2 is the canonical v2 proof certificate schema identifier.
	SchemaV2 = "cert/v2"
	// LangNoether is the canonical language identifier inside cert/v1 and cert/v2.
	LangNoether = "noether"

	errCertInvalid            = "E_CERT_INVALID"
	errCertTampered           = "E_CERT_TAMPERED"
	errCertUnknownRule        = "E_CERT_UNKNOWN_RULE"
	errCertPromotionForbidden = "E_CERT_PROMOTION_FORBIDDEN"

	defaultIntervalPrec   uint  = 128
	minIntervalPrec       uint  = 53
	maxIntervalPrec       uint  = 4096
	maxIntervalBoxes            = 10_000
	maxBoundedForallLimit int64 = 1_000_000
	maxCollatzRangeLimit  int64 = 1_000_000
	maxCheckedSimTol            = 1.0
	maxProofDepth               = 128
)

func certErr(code, id, msg string) *diag.Diagnostic {
	if id != "" {
		msg = fmt.Sprintf("[%s] %s", id, msg)
	}
	return &diag.Diagnostic{
		Code:     code,
		Severity: "error",
		Message:  msg,
	}
}

// MustMarshalEvidence encodes an evidence struct as compact JSON.
// Panics only if v is not JSON-serializable.
func MustMarshalEvidence(v any) json.RawMessage {
	data, err := json.Marshal(v)
	if err != nil {
		panic(fmt.Sprintf("kernel: marshal evidence: %v", err))
	}
	return data
}

// NewObligation constructs an Obligation with JSON-encoded evidence.
func NewObligation(id string, span diag.Span, status Status, rule Rule, goal string, evidence any, subProofs ...Obligation) (Obligation, error) {
	var raw json.RawMessage
	if evidence != nil {
		b, err := json.Marshal(evidence)
		if err != nil {
			return Obligation{}, fmt.Errorf("marshal evidence for %s: %w", rule, err)
		}
		raw = b
	}
	return Obligation{
		ID:        id,
		Span:      span,
		Status:    status,
		Rule:      rule,
		Goal:      goal,
		Evidence:  raw,
		SubProofs: subProofs,
	}, nil
}

// canonicalJSON re-encodes any JSON value with sorted object keys and no extra
// whitespace so ComputeDigest is invariant to pretty-printing while rejecting
// any structural or value mutation, duplicate keys, or trailing garbage.
func canonicalJSON(raw json.RawMessage) (string, error) {
	if len(bytes.TrimSpace(raw)) == 0 {
		return "", nil
	}
	if err := checkStrictJSON(raw, true); err != nil {
		return "", err
	}
	var v any
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	if err := dec.Decode(&v); err != nil {
		return "", err
	}
	var buf bytes.Buffer
	writeCanonicalValue(&buf, v)
	return buf.String(), nil
}

func writeCanonicalValue(buf *bytes.Buffer, v any) {
	switch x := v.(type) {
	case nil:
		buf.WriteString("null")
	case bool:
		if x {
			buf.WriteString("true")
		} else {
			buf.WriteString("false")
		}
	case json.Number:
		buf.WriteString(x.String())
	case string:
		b, _ := json.Marshal(x)
		buf.Write(b)
	case []any:
		buf.WriteByte('[')
		for i, item := range x {
			if i > 0 {
				buf.WriteByte(',')
			}
			writeCanonicalValue(buf, item)
		}
		buf.WriteByte(']')
	case map[string]any:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		buf.WriteByte('{')
		for i, k := range keys {
			if i > 0 {
				buf.WriteByte(',')
			}
			kb, _ := json.Marshal(k)
			buf.Write(kb)
			buf.WriteByte(':')
			writeCanonicalValue(buf, x[k])
		}
		buf.WriteByte('}')
	default:
		b, _ := json.Marshal(x)
		buf.Write(b)
	}
}

type digestObligation struct {
	ID        string             `json:"id"`
	Span      diag.Span          `json:"span"`
	Status    Status             `json:"status"`
	Rule      Rule               `json:"rule"`
	Goal      string             `json:"goal"`
	Evidence  json.RawMessage    `json:"evidence,omitempty"`
	SubProofs []digestObligation `json:"sub_proofs,omitempty"`
}

func toDigestObligations(obs []Obligation) []digestObligation {
	out := make([]digestObligation, len(obs))
	for i, o := range obs {
		var ev json.RawMessage
		if canon, err := canonicalJSON(o.Evidence); err == nil && canon != "" {
			ev = json.RawMessage(canon)
		} else if len(bytes.TrimSpace(o.Evidence)) > 0 {
			ev = json.RawMessage(bytes.TrimSpace(o.Evidence))
		}
		var subs []digestObligation
		if len(o.SubProofs) > 0 {
			subs = toDigestObligations(o.SubProofs)
		}
		out[i] = digestObligation{
			ID:        o.ID,
			Span:      o.Span,
			Status:    o.Status,
			Rule:      o.Rule,
			Goal:      o.Goal,
			Evidence:  ev,
			SubProofs: subs,
		}
	}
	return out
}

// ComputeDigest computes the canonical SHA-256 hex digest over
// schema, lang, source_sha256, overall_status, and obligations.
// It intentionally excludes generated_at and kernel_digest_sha256.
func ComputeDigest(c *Cert) string {
	if c == nil {
		return ""
	}
	payload := struct {
		Schema        string             `json:"schema"`
		Lang          string             `json:"lang"`
		SourceSHA256  string             `json:"source_sha256"`
		OverallStatus Status             `json:"overall_status"`
		Obligations   []digestObligation `json:"obligations"`
	}{
		Schema:        c.Schema,
		Lang:          c.Lang,
		SourceSHA256:  c.SourceSHA256,
		OverallStatus: c.OverallStatus,
		Obligations:   toDigestObligations(c.Obligations),
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(payload)
	sum := sha256.Sum256(bytes.TrimSuffix(buf.Bytes(), []byte("\n")))
	return hex.EncodeToString(sum[:])
}

// FinalizeCert wraps verified obligations into a canonical, digested cert/v1 Cert.
func FinalizeCert(sourceSHA256 string, obs []Obligation) *Cert {
	return finalizeCertWithSchema(SchemaV1, sourceSHA256, obs)
}

// FinalizeCertV2 wraps verified obligations into a canonical, digested cert/v2 Cert.
func FinalizeCertV2(sourceSHA256 string, obs []Obligation) *Cert {
	return finalizeCertWithSchema(SchemaV2, sourceSHA256, obs)
}

func finalizeCertWithSchema(schema, sourceSHA256 string, obs []Obligation) *Cert {
	if obs == nil {
		obs = []Obligation{}
	}
	c := &Cert{
		Schema:        schema,
		Lang:          LangNoether,
		SourceSHA256:  sourceSHA256,
		GeneratedAt:   time.Now().UTC().Format(time.RFC3339),
		OverallStatus: computeOverallStatus(obs),
		Obligations:   obs,
	}
	c.KernelDigestSHA256 = ComputeDigest(c)
	return c
}

func rejectV2RulesRecursive(o *Obligation, depth int) error {
	if depth > maxProofDepth {
		return certErr(errCertInvalid, "", fmt.Sprintf("proof nesting depth exceeds limit %d", maxProofDepth))
	}
	if o == nil {
		return certErr(errCertInvalid, "", "obligation is nil")
	}
	if IsV2Rule(o.Rule) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("v2 rule %q is not allowed in %s certificate", o.Rule, SchemaV1))
	}
	for i := range o.SubProofs {
		if err := rejectV2RulesRecursive(&o.SubProofs[i], depth+1); err != nil {
			return err
		}
	}
	return nil
}

func isLowerHex64(s string) bool {
	if len(s) != 64 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

// Verify independently verifies a complete cert/v1 or cert/v2 certificate:
// schema, language, canonical SHA-256 digest, honest overall_status, and every proof obligation.
// Any cert/v2 rule appearing inside a cert/v1 certificate is rejected with E_CERT_INVALID.
func Verify(c *Cert) error {
	if c == nil {
		return certErr(errCertInvalid, "", "certificate is nil")
	}
	if c.Schema != SchemaV1 && c.Schema != SchemaV2 {
		return certErr(errCertInvalid, "", fmt.Sprintf("unsupported schema %q (expected %q or %q)", c.Schema, SchemaV1, SchemaV2))
	}
	if c.Lang != LangNoether {
		return certErr(errCertInvalid, "", fmt.Sprintf("unsupported lang %q (expected %q)", c.Lang, LangNoether))
	}
	if !ValidStatus(c.OverallStatus) {
		return certErr(errCertInvalid, "", fmt.Sprintf("invalid overall_status %q", c.OverallStatus))
	}
	if c.SourceSHA256 != "" && !isLowerHex64(c.SourceSHA256) {
		return certErr(errCertInvalid, "", fmt.Sprintf("invalid source_sha256 %q (expected empty or 64 lowercase hex chars)", c.SourceSHA256))
	}
	if c.KernelDigestSHA256 == "" {
		return certErr(errCertTampered, "", "missing kernel_digest_sha256")
	}
	want := ComputeDigest(c)
	if subtle.ConstantTimeCompare([]byte(want), []byte(c.KernelDigestSHA256)) != 1 {
		return certErr(errCertTampered, "", fmt.Sprintf("digest mismatch: expected %s, got %s", want, c.KernelDigestSHA256))
	}
	if c.Schema == SchemaV1 {
		for i := range c.Obligations {
			if err := rejectV2RulesRecursive(&c.Obligations[i], 0); err != nil {
				return err
			}
		}
	}
	seenIDs := make(map[string]bool, len(c.Obligations))
	for i := range c.Obligations {
		if id := c.Obligations[i].ID; id != "" {
			if seenIDs[id] {
				return certErr(errCertInvalid, id, fmt.Sprintf("duplicate obligation id %q", id))
			}
			seenIDs[id] = true
		}
		if err := VerifyObligation(&c.Obligations[i]); err != nil {
			return err
		}
	}
	expectedOverall := computeOverallStatus(c.Obligations)
	if c.OverallStatus != expectedOverall {
		return certErr(errCertPromotionForbidden, "", fmt.Sprintf("overall_status %q does not match honest combined status %q", c.OverallStatus, expectedOverall))
	}
	return nil
}

func decodeEvidence(o *Obligation, dst any) error {
	trimmed := bytes.TrimSpace(o.Evidence)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("rule %s requires non-null evidence", o.Rule))
	}
	if err := decodeStrictJSON(o.Evidence, dst); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("invalid %s evidence: %v", o.Rule, err))
	}
	return nil
}

// VerifyObligation independently checks a single proof obligation against its rule.
func VerifyObligation(o *Obligation) error {
	return verifyObligationDepth(o, 0)
}

func verifyObligationDepth(o *Obligation, depth int) error {
	if depth > maxProofDepth {
		return certErr(errCertInvalid, "", fmt.Sprintf("proof nesting depth exceeds limit %d", maxProofDepth))
	}
	if o == nil {
		return certErr(errCertInvalid, "", "obligation is nil")
	}
	if !ValidStatus(o.Status) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("invalid status %q", o.Status))
	}
	if !ValidRule(o.Rule) {
		return certErr(errCertUnknownRule, o.ID, fmt.Sprintf("unknown proof rule %q", o.Rule))
	}
	if len(bytes.TrimSpace(o.Evidence)) > 0 {
		if err := checkStrictJSON(o.Evidence, true); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("invalid %s evidence JSON: %v", o.Rule, err))
		}
	}
	switch o.Rule {
	case RuleRefl:
		return verifyRefl(o)
	case RuleSym:
		return verifySym(o, depth)
	case RuleTrans:
		return verifyTrans(o, depth)
	case RuleCong:
		return verifyCong(o, depth)
	case RulePolyEq:
		return verifyPolyEq(o, false)
	case RuleLinArith:
		return verifyLinArith(o)
	case RuleIntervalBound:
		return verifyIntervalBound(o)
	case RuleSatUnsatRup:
		return verifySatUnsatRup(o)
	case RuleSatModel:
		return verifySatModel(o)
	case RuleBoundedForall:
		return verifyBoundedForall(o)
	case RuleInduction1D:
		return verifyInduction1D(o, depth)
	case RulePrimeCert:
		return verifyPrimeCert(o)
	case RuleSOS:
		return verifySOS(o)
	case RuleBuckinghamPi:
		return verifyBuckinghamPi(o)
	case RuleCheckedSim:
		return verifyCheckedSim(o)
	case RuleRuntimeCheck:
		return verifyRuntimeCheck(o)
	case RuleCollatzSieve:
		return verifyCollatzSieve(o)
	case RuleCollatzRange:
		return verifyCollatzRange(o)
	case RuleGrobnerIdeal:
		return verifyGrobnerIdeal(o)
	case RuleNullstellensatz:
		return verifyNullstellensatz(o)
	case RuleSmtUnsat:
		return verifySmtUnsat(o)
	case RuleSmtModel:
		return verifySmtModel(o)
	case RuleMatCert:
		return verifyMatCert(o)
	case RuleOdeEnclosure:
		return verifyOdeEnclosure(o)
	case RuleQuantumCert:
		return verifyQuantumCert(o)
	case RulePdeMonitor:
		return verifyPdeMonitor(o)
	case RuleBmcCert:
		return verifyBmcCert(o, depth)
	case RuleSynthCert:
		return verifySynthCert(o, depth)
	case RuleLoopInvariant:
		return verifyLoopInvariant(o, depth)
	default:
		return certErr(errCertUnknownRule, o.ID, fmt.Sprintf("unknown proof rule %q", o.Rule))
	}
}

func stripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		wraps := true
		for i := 0; i < len(s); i++ {
			if s[i] == '(' {
				depth++
			} else if s[i] == ')' {
				depth--
				if depth == 0 && i < len(s)-1 {
					wraps = false
					break
				}
			}
		}
		if !wraps || depth != 0 {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func stripTheoremPrefix(s string) string {
	t := strings.TrimSpace(s)
	if strings.HasPrefix(t, "theorem ") {
		if idx := strings.IndexByte(t, ':'); idx > len("theorem ") {
			return strings.TrimSpace(t[idx+1:])
		}
	}
	return t
}

func normNoSpace(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c != ' ' && c != '\t' && c != '\n' && c != '\r' {
			b.WriteByte(c)
		}
	}
	return b.String()
}

func kExprEqual(a, b *kExpr) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.kind != b.kind || a.op != b.op || a.name != b.name || a.bval != b.bval {
		return false
	}
	if a.kind == keNum {
		return a.num.Cmp(b.num) == 0
	}
	if !kExprEqual(a.lhs, b.lhs) || !kExprEqual(a.rhs, b.rhs) {
		return false
	}
	if len(a.args) != len(b.args) {
		return false
	}
	for i := range a.args {
		if !kExprEqual(a.args[i], b.args[i]) {
			return false
		}
	}
	return true
}

func kNormRatLit(e *kExpr) *kExpr {
	if e == nil {
		return nil
	}
	lhs := kNormRatLit(e.lhs)
	rhs := kNormRatLit(e.rhs)
	var args []*kExpr
	if len(e.args) > 0 {
		args = make([]*kExpr, len(e.args))
		for i, a := range e.args {
			args[i] = kNormRatLit(a)
		}
	}
	if e.kind == keBin && e.op == "/" && lhs != nil && rhs != nil && lhs.kind == keNum && rhs.kind == keNum && rhs.num.Sign() != 0 {
		return &kExpr{kind: keNum, num: new(big.Rat).Quo(lhs.num, rhs.num)}
	}
	cp := *e
	cp.lhs = lhs
	cp.rhs = rhs
	cp.args = args
	return &cp
}

func splitEquality(s string) (lhs, rhs string, ok bool) {
	s = stripOuterParens(s)
	depth := 0
	for i := 0; i+1 < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '=':
			if depth == 0 && s[i+1] == '=' && (i == 0 || (s[i-1] != '!' && s[i-1] != '<' && s[i-1] != '>')) {
				return strings.TrimSpace(s[:i]), strings.TrimSpace(s[i+2:]), true
			}
		}
	}
	return "", "", false
}

func verifyRefl(o *Obligation) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Refl requires status PROVED, got %s", o.Status))
	}
	var ev ReflEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	expr := strings.TrimSpace(ev.Expr)
	if expr == "" {
		return certErr(errCertInvalid, o.ID, "Refl evidence requires non-empty expr")
	}
	l, r, ok := splitEquality(o.Goal)
	if !ok {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Refl goal %q must be an equality lhs == rhs", o.Goal))
	}
	if l != r || l != expr {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Refl goal %q does not match expr %q == %q", o.Goal, expr, expr))
	}
	return nil
}

func verifySym(o *Obligation, depth int) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Sym requires status PROVED, got %s", o.Status))
	}
	if len(o.Evidence) > 0 && len(bytes.TrimSpace(o.Evidence)) > 0 {
		var ev SymEvidence
		if err := decodeEvidence(o, &ev); err != nil {
			return err
		}
	}
	if len(o.SubProofs) != 1 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Sym requires exactly 1 sub-proof, got %d", len(o.SubProofs)))
	}
	sub := &o.SubProofs[0]
	if sub.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Sym premise must be PROVED, got %s", sub.Status))
	}
	if err := verifyObligationDepth(sub, depth+1); err != nil {
		return err
	}
	sl, sr, sok := splitEquality(sub.Goal)
	if !sok || sl == "" || sr == "" {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Sym premise goal %q must be an equality a == b", sub.Goal))
	}
	gl, gr, gok := splitEquality(o.Goal)
	if !gok || gl == "" || gr == "" {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Sym goal %q must be an equality b == a", o.Goal))
	}
	if gl != sr || gr != sl {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Sym goal %q is not the reverse of premise %q", o.Goal, sub.Goal))
	}
	return nil
}

func verifyTrans(o *Obligation, depth int) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Trans requires status PROVED, got %s", o.Status))
	}
	if len(o.Evidence) > 0 && len(bytes.TrimSpace(o.Evidence)) > 0 {
		var ev TransEvidence
		if err := decodeEvidence(o, &ev); err != nil {
			return err
		}
	}
	if len(o.SubProofs) != 2 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Trans requires exactly 2 sub-proofs, got %d", len(o.SubProofs)))
	}
	for i := range o.SubProofs {
		if o.SubProofs[i].Status != StatusProved {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Trans premise %d must be PROVED, got %s", i, o.SubProofs[i].Status))
		}
		if err := verifyObligationDepth(&o.SubProofs[i], depth+1); err != nil {
			return err
		}
	}
	l1, r1, ok1 := splitEquality(o.SubProofs[0].Goal)
	l2, r2, ok2 := splitEquality(o.SubProofs[1].Goal)
	if !ok1 || !ok2 || l1 == "" || r1 == "" || l2 == "" || r2 == "" {
		return certErr(errCertInvalid, o.ID, "Trans premises must both have equality goals a == b and b == c")
	}
	if r1 != l2 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Trans chain mismatch: %q != %q", r1, l2))
	}
	gl, gr, gok := splitEquality(o.Goal)
	if !gok || gl != l1 || gr != r2 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Trans conclusion %q does not match %s == %s", o.Goal, l1, r2))
	}
	return nil
}

func verifyCong(o *Obligation, depth int) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Cong requires status PROVED, got %s", o.Status))
	}
	var ev CongEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	op := strings.TrimSpace(ev.Op)
	if op == "" {
		return certErr(errCertInvalid, o.ID, "Cong evidence requires non-empty op")
	}
	if len(o.SubProofs) == 0 {
		return certErr(errCertInvalid, o.ID, "Cong requires at least 1 sub-proof")
	}
	for i := range o.SubProofs {
		if o.SubProofs[i].Status != StatusProved {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Cong premise %d must be PROVED, got %s", i, o.SubProofs[i].Status))
		}
		if err := verifyObligationDepth(&o.SubProofs[i], depth+1); err != nil {
			return err
		}
	}
	gl, gr, gok := splitEquality(o.Goal)
	if !gok {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong goal %q must be an equality %s(...) == %s(...)", o.Goal, op, op))
	}
	glExpr, err := parseKExpr(gl)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong goal LHS %q invalid: %v", gl, err))
	}
	grExpr, err := parseKExpr(gr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong goal RHS %q invalid: %v", gr, err))
	}
	var lArgs, rArgs []*kExpr
	if glExpr.kind == keCall && grExpr.kind == keCall && glExpr.name == op && grExpr.name == op {
		lArgs, rArgs = glExpr.args, grExpr.args
	} else if glExpr.kind == keBin && grExpr.kind == keBin && glExpr.op == op && grExpr.op == op {
		lArgs = []*kExpr{glExpr.lhs, glExpr.rhs}
		rArgs = []*kExpr{grExpr.lhs, grExpr.rhs}
	} else {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong goal %q does not apply operator %q on both sides", o.Goal, op))
	}
	if len(lArgs) != len(o.SubProofs) || len(rArgs) != len(o.SubProofs) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong arity mismatch: op %q has %d/%d args, got %d sub-proofs", op, len(lArgs), len(rArgs), len(o.SubProofs)))
	}
	for i := range o.SubProofs {
		sl, sr, sok := splitEquality(o.SubProofs[i].Goal)
		if !sok {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong sub-proof %d goal %q must be an equality", i, o.SubProofs[i].Goal))
		}
		slExpr, err1 := parseKExpr(sl)
		srExpr, err2 := parseKExpr(sr)
		if err1 != nil || err2 != nil || !kExprEqual(slExpr, lArgs[i]) || !kExprEqual(srExpr, rArgs[i]) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("Cong sub-proof %d goal %q does not match argument %d", i, o.SubProofs[i].Goal, i))
		}
	}
	return nil
}

func splitDisequality(s string) (lhs, rhs string, ok bool) {
	s = stripOuterParens(s)
	depth := 0
	for i := 0; i+1 < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '!':
			if depth == 0 && s[i+1] == '=' {
				return strings.TrimSpace(s[:i]), strings.TrimSpace(s[i+2:]), true
			}
		}
	}
	return "", "", false
}

func verifyPolyEq(o *Obligation, allowIndGoal bool) error {
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("PolyEq status must be PROVED or REFUTED, got %s", o.Status))
	}
	var ev PolyEqEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	lhsExpr, err := parseKExpr(ev.LHS)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq invalid LHS: %v", err))
	}
	rhsExpr, err := parseKExpr(ev.RHS)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq invalid RHS: %v", err))
	}
	// If Goal is non-empty, require it to parse as an equality (or disequality) matching LHS/RHS.
	// Predicate goals (e.g., P(0), P(k)=>P(k+1)) are permitted only as direct Induction1D sub-proofs
	// where verifyInduction1D binds them to the parent forall goal via matchInductionGoals.
	if strings.TrimSpace(o.Goal) != "" {
		g := stripTheoremPrefix(o.Goal)
		if gl, gr, gok := splitEquality(g); gok {
			glExpr, err1 := parseKExpr(gl)
			grExpr, err2 := parseKExpr(gr)
			if err1 != nil || err2 != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq goal %q does not match evidence (%s == %s)", o.Goal, ev.LHS, ev.RHS))
			}
			if !kExprEqual(kNormRatLit(glExpr), kNormRatLit(lhsExpr)) || !kExprEqual(kNormRatLit(grExpr), kNormRatLit(rhsExpr)) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq goal %q does not match evidence (%s == %s)", o.Goal, ev.LHS, ev.RHS))
			}
		} else if gl, gr, dok := splitDisequality(g); dok {
			glExpr, err1 := parseKExpr(gl)
			grExpr, err2 := parseKExpr(gr)
			if err1 != nil || err2 != nil || !kExprEqual(kNormRatLit(glExpr), kNormRatLit(lhsExpr)) || !kExprEqual(kNormRatLit(grExpr), kNormRatLit(rhsExpr)) {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq goal %q does not match evidence (%s != %s)", o.Goal, ev.LHS, ev.RHS))
			}
		} else if !allowIndGoal {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq goal %q must be an equality lhs == rhs", o.Goal))
		}
	}
	lrf, lerr := exprToRatFunc(lhsExpr)
	rrf, rerr := exprToRatFunc(rhsExpr)

	if o.Status == StatusProved {
		if lerr != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq LHS not rational/polynomial: %v", lerr))
		}
		if rerr != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq RHS not rational/polynomial: %v", rerr))
		}
		if lrf.den.isZero() || rrf.den.isZero() {
			return certErr(errCertInvalid, o.ID, "PolyEq zero denominator")
		}
		t1, err := lrf.num.mul(rrf.den)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq expansion failed: %v", err))
		}
		t2, err := rrf.num.mul(lrf.den)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq expansion failed: %v", err))
		}
		diff := t1.sub(t2)
		if !diff.isZero() {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq identity failed: %s != %s", ev.LHS, ev.RHS))
		}
		return nil
	}

	// StatusRefuted: verify concrete witness OR nonzero constant residual.
	if len(ev.Witness) > 0 {
		env := make(map[string]*big.Rat, len(ev.Witness))
		for k, v := range ev.Witness {
			r, err := parseRat(v)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq witness %s: %v", k, err))
			}
			env[k] = r
		}
		lv, err := evalRatExpr(lhsExpr, env)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq witness LHS eval: %v", err))
		}
		rv, err := evalRatExpr(rhsExpr, env)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq witness RHS eval: %v", err))
		}
		if lv.Cmp(rv) == 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PolyEq counterexample invalid: %s == %s == %s", ev.LHS, ev.RHS, lv.RatString()))
		}
		return nil
	}
	if lerr == nil && rerr == nil {
		t1, err1 := lrf.num.mul(rrf.den)
		t2, err2 := rrf.num.mul(lrf.den)
		if err1 == nil && err2 == nil {
			diff := t1.sub(t2)
			if c, ok := diff.isConst(); ok && c.Sign() != 0 {
				return nil
			}
		}
	}
	return certErr(errCertInvalid, o.ID, "PolyEq REFUTED requires a valid counterexample witness or nonzero constant residual")
}

func validateLinArithProvedGoal(goal string) error {
	g := strings.TrimSpace(goal)
	if g == "" {
		return nil
	}
	low := strings.ToLower(g)
	if strings.Contains(low, "unsat") || strings.Contains(low, "infeasible") ||
		strings.Contains(low, "contradiction") || strings.Contains(low, "=> false") ||
		strings.Contains(low, "=>false") {
		return nil
	}
	// Strip optional leading label ("decreases non-neg: ...") and trailing parenthetical annotation.
	cand := stripTheoremPrefix(g)
	if idx := strings.IndexByte(cand, ':'); idx >= 0 {
		cand = strings.TrimSpace(cand[idx+1:])
	}
	if p := strings.IndexByte(cand, '('); p > 0 && strings.HasSuffix(cand, ")") {
		prefix := strings.TrimSpace(cand[:p])
		if hasRelOp(prefix) {
			cand = prefix
		}
	}
	if !hasRelOp(cand) {
		return fmt.Errorf("LinArith PROVED goal %q must be an arithmetic relation or UNSAT claim", goal)
	}
	if e, err := parseKExpr(cand); err == nil {
		vars := map[string]bool{}
		collectVars(e, vars)
		if len(vars) == 0 {
			if ok, berr := evalBoolExpr(e, nil); berr == nil && !ok {
				return fmt.Errorf("LinArith PROVED goal %q is a false closed claim", goal)
			}
		}
	}
	return nil
}

func hasRelOp(s string) bool {
	return strings.Contains(s, "<=") || strings.Contains(s, ">=") ||
		strings.Contains(s, "==") || strings.Contains(s, "!=") ||
		strings.Contains(s, "<") || strings.Contains(s, ">")
}

func verifyLinArith(o *Obligation) error {
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("LinArith status must be PROVED or REFUTED, got %s", o.Status))
	}
	if o.Status == StatusProved {
		if err := validateLinArithProvedGoal(o.Goal); err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
	}
	var ev LinArithEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	m := len(ev.A)
	if m == 0 || len(ev.B) != m {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith dimension mismatch: len(A)=%d, len(B)=%d", m, len(ev.B)))
	}
	if len(ev.Strict) > 0 && len(ev.Strict) != m {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith strict length mismatch: len(Strict)=%d, len(B)=%d", len(ev.Strict), m))
	}
	cols := len(ev.A[0])
	A := make([][]*big.Rat, m)
	B := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		if len(ev.A[i]) != cols {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith row %d width mismatch: got %d, want %d", i, len(ev.A[i]), cols))
		}
		A[i] = make([]*big.Rat, cols)
		for j := 0; j < cols; j++ {
			r, err := parseRat(ev.A[i][j])
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith A[%d][%d]: %v", i, j, err))
			}
			A[i][j] = r
		}
		r, err := parseRat(ev.B[i])
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith B[%d]: %v", i, err))
		}
		B[i] = r
	}
	isStrict := func(i int) bool {
		return i < len(ev.Strict) && ev.Strict[i]
	}

	if o.Status == StatusProved {
		if len(ev.FarkasY) != m {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith FarkasY length %d != %d", len(ev.FarkasY), m))
		}
		y := make([]*big.Rat, m)
		hasStrictPos := false
		for i := 0; i < m; i++ {
			r, err := parseRat(ev.FarkasY[i])
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith FarkasY[%d]: %v", i, err))
			}
			if r.Sign() < 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith negative Farkas weight y[%d]=%s", i, r.RatString()))
			}
			y[i] = r
			if isStrict(i) && r.Sign() > 0 {
				hasStrictPos = true
			}
		}
		// Check y^T A == 0.
		for j := 0; j < cols; j++ {
			acc := new(big.Rat)
			for i := 0; i < m; i++ {
				if y[i].Sign() != 0 && A[i][j].Sign() != 0 {
					acc.Add(acc, new(big.Rat).Mul(y[i], A[i][j]))
				}
			}
			if acc.Sign() != 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith y^T A[%d] = %s != 0", j, acc.RatString()))
			}
		}
		// Check y^T b < 0, or y^T b == 0 with some strict row having y_i > 0.
		yb := new(big.Rat)
		for i := 0; i < m; i++ {
			if y[i].Sign() != 0 && B[i].Sign() != 0 {
				yb.Add(yb, new(big.Rat).Mul(y[i], B[i]))
			}
		}
		if yb.Sign() > 0 || (yb.Sign() == 0 && !hasStrictPos) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith Farkas contradiction failed: y^T b = %s (strictPos=%v)", yb.RatString(), hasStrictPos))
		}
		return nil
	}

	// StatusRefuted: verify feasible witness A*x* <= b (strict < where Strict[i]).
	if len(ev.Witness) != cols {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith witness length %d != %d", len(ev.Witness), cols))
	}
	x := make([]*big.Rat, cols)
	for j := 0; j < cols; j++ {
		r, err := parseRat(ev.Witness[j])
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith witness[%d]: %v", j, err))
		}
		x[j] = r
	}
	for i := 0; i < m; i++ {
		acc := new(big.Rat)
		for j := 0; j < cols; j++ {
			if A[i][j].Sign() != 0 && x[j].Sign() != 0 {
				acc.Add(acc, new(big.Rat).Mul(A[i][j], x[j]))
			}
		}
		cmp := acc.Cmp(B[i])
		if isStrict(i) {
			if cmp >= 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith witness violates strict row %d: %s >= %s", i, acc.RatString(), B[i].RatString()))
			}
		} else {
			if cmp > 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("LinArith witness violates row %d: %s > %s", i, acc.RatString(), B[i].RatString()))
			}
		}
	}
	return nil
}

func checkIntervalOp(iv kIv, op string) bool {
	switch op {
	case ">=":
		return iv.lo.Sign() >= 0
	case ">":
		return iv.lo.Sign() > 0
	case "<=":
		return iv.hi.Sign() <= 0
	case "<":
		return iv.hi.Sign() < 0
	case "==":
		return iv.lo.Sign() == 0 && iv.hi.Sign() == 0
	case "!=":
		return iv.lo.Sign() > 0 || iv.hi.Sign() < 0
	default:
		return false
	}
}

func negateOp(op string) string {
	switch op {
	case ">=":
		return "<"
	case ">":
		return "<="
	case "<=":
		return ">"
	case "<":
		return ">="
	case "==":
		return "!="
	case "!=":
		return "=="
	default:
		return ""
	}
}

func fmtIvBound(x *big.Float) string {
	if x == nil {
		return "<nil>"
	}
	if x.IsInf() {
		return x.Text('g', 16)
	}
	exp := x.MantExp(nil)
	if exp < -100_000 || exp > 100_000 {
		return x.Text('p', 0)
	}
	return x.Text('g', 16)
}

func parseGoalInterval1D(goal string) (lo, hi *big.Rat, ok bool) {
	idx := strings.Index(goal, " on [")
	if idx < 0 {
		return nil, nil, false
	}
	rest := goal[idx+len(" on ["):]
	end := strings.IndexByte(rest, ']')
	if end < 0 {
		return nil, nil, false
	}
	parts := strings.Split(rest[:end], ",")
	if len(parts) != 2 {
		return nil, nil, false
	}
	loR, err1 := parseRat(parts[0])
	hiR, err2 := parseRat(parts[1])
	if err1 != nil || err2 != nil || loR.Cmp(hiR) > 0 {
		return nil, nil, false
	}
	return loR, hiR, true
}

func verifyIntervalBound(o *Obligation) error {
	if o.Status != StatusCertified && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("IntervalBound status must be CERTIFIED or REFUTED, got %s", o.Status))
	}
	var ev IntervalBoundEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	prec := ev.Prec
	if prec == 0 {
		prec = defaultIntervalPrec
	}
	if prec < minIntervalPrec {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound prec=%d < %d", prec, minIntervalPrec))
	}
	if prec > maxIntervalPrec {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound prec=%d exceeds limit %d", prec, maxIntervalPrec))
	}
	expr, err := parseKExpr(ev.Expr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound invalid expr: %v", err))
	}
	op := strings.TrimSpace(ev.Op)
	if op == "" && expr.kind == keBin {
		switch expr.op {
		case ">=", ">", "<=", "<", "==", "!=":
			op = expr.op
			expr = &kExpr{kind: keBin, op: "-", lhs: expr.lhs, rhs: expr.rhs}
		}
	}
	if negateOp(op) == "" {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound invalid op %q", ev.Op))
	}

	if o.Status == StatusRefuted {
		witnessRats := make(map[string]*big.Rat, len(ev.Witness))
		env := make(map[string]kIv, len(ev.Witness))
		for k, v := range ev.Witness {
			r, err := parseRat(v)
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound witness %s: %v", k, err))
			}
			witnessRats[k] = r
			env[k] = kIvFromRat(r, prec)
		}
		if len(ev.Boxes) > 0 {
			if len(ev.Boxes) > maxIntervalBoxes {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box count %d exceeds limit %d", len(ev.Boxes), maxIntervalBoxes))
			}
			inAnyBox := false
			for bi, box := range ev.Boxes {
				inBox := true
				for _, vname := range ev.Vars {
					pair, ok := box.Bounds[vname]
					if !ok {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d missing bound for var %q", bi, vname))
					}
					loR, err := parseRat(pair[0])
					if err != nil {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q lo: %v", bi, vname, err))
					}
					hiR, err := parseRat(pair[1])
					if err != nil {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q hi: %v", bi, vname, err))
					}
					if loR.Cmp(hiR) > 0 {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q has lo > hi", bi, vname))
					}
					wr, ok := witnessRats[vname]
					if !ok {
						return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound REFUTED witness missing var %q", vname))
					}
					if wr.Cmp(loR) < 0 || wr.Cmp(hiR) > 0 {
						inBox = false
					}
				}
				if inBox {
					inAnyBox = true
				}
			}
			if !inAnyBox {
				return certErr(errCertInvalid, o.ID, "IntervalBound REFUTED witness lies outside domain boxes")
			}
		}
		if gLo, gHi, ok := parseGoalInterval1D(o.Goal); ok {
			var targetVar string
			exprVars := map[string]bool{}
			collectVars(expr, exprVars)
			if len(exprVars) == 1 {
				for v := range exprVars {
					targetVar = v
				}
			} else if len(ev.Vars) > 0 {
				targetVar = ev.Vars[0]
			}
			if targetVar != "" {
				wr, ok := witnessRats[targetVar]
				if !ok {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound REFUTED witness missing var %q", targetVar))
				}
				if wr.Cmp(gLo) < 0 || wr.Cmp(gHi) > 0 {
					return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound REFUTED witness %s=%s lies outside goal domain [%s, %s]", targetVar, wr.RatString(), gLo.RatString(), gHi.RatString()))
				}
			}
		}
		iv, err := evalIvExpr(expr, env, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound witness eval: %v", err))
		}
		if !checkIntervalOp(iv, negateOp(op)) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound witness does not refute %s 0 (interval [%s, %s])", op, fmtIvBound(iv.lo), fmtIvBound(iv.hi)))
		}
		return nil
	}

	// StatusCertified: verify gap-free cover + outward-rounded eval on every box.
	if len(ev.Boxes) == 0 {
		return certErr(errCertInvalid, o.ID, "IntervalBound CERTIFIED requires at least one box")
	}
	if len(ev.Boxes) > maxIntervalBoxes {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box count %d exceeds limit %d", len(ev.Boxes), maxIntervalBoxes))
	}
	rboxes := make([]ratBox, len(ev.Boxes))
	for bi, box := range ev.Boxes {
		los := make([]*big.Rat, len(ev.Vars))
		his := make([]*big.Rat, len(ev.Vars))
		env := make(map[string]kIv, len(ev.Vars))
		for vi, vname := range ev.Vars {
			pair, ok := box.Bounds[vname]
			if !ok {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d missing bound for var %q", bi, vname))
			}
			loR, err := parseRat(pair[0])
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q lo: %v", bi, vname, err))
			}
			hiR, err := parseRat(pair[1])
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q hi: %v", bi, vname, err))
			}
			if loR.Cmp(hiR) > 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d var %q has lo > hi", bi, vname))
			}
			los[vi] = loR
			his[vi] = hiR
			env[vname] = kIvHull(loR, hiR, prec)
		}
		rboxes[bi] = ratBox{lo: los, hi: his}
		iv, err := evalIvExpr(expr, env, prec)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d eval: %v", bi, err))
		}
		if !checkIntervalOp(iv, op) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound box %d failed %s 0 (interval [%s, %s])", bi, op, fmtIvBound(iv.lo), fmtIvBound(iv.hi)))
		}
	}
	if err := verifyGapFreeCover(rboxes); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound: %v", err))
	}
	// If Goal explicitly states a 1D domain "on [a, b]", ensure boxes cover [a, b].
	if len(ev.Vars) == 1 {
		if gLo, gHi, ok := parseGoalInterval1D(o.Goal); ok {
			hullLo := new(big.Rat).Set(rboxes[0].lo[0])
			hullHi := new(big.Rat).Set(rboxes[0].hi[0])
			for _, b := range rboxes[1:] {
				if b.lo[0].Cmp(hullLo) < 0 {
					hullLo.Set(b.lo[0])
				}
				if b.hi[0].Cmp(hullHi) > 0 {
					hullHi.Set(b.hi[0])
				}
			}
			if hullLo.Cmp(gLo) > 0 || hullHi.Cmp(gHi) < 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("IntervalBound boxes [%s, %s] do not cover goal domain [%s, %s]", hullLo.RatString(), hullHi.RatString(), gLo.RatString(), gHi.RatString()))
			}
		}
	}
	return nil
}

func verifySatUnsatRup(o *Obligation) error {
	// REFUTED is canonical for `solve sat` UNSAT; PROVED is canonical when
	// proving a theorem by refuting its negation via RUP.
	if o.Status != StatusRefuted && o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SatUnsatRup status must be REFUTED or PROVED, got %s", o.Status))
	}
	upperGoal := strings.ToUpper(strings.TrimSpace(o.Goal))
	if o.Status == StatusProved && (upperGoal == "SAT" || strings.HasPrefix(upperGoal, "SAT:") || strings.HasPrefix(upperGoal, "SAT ")) {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SatUnsatRup PROVED conflicts with SAT goal %q", o.Goal))
	}
	var ev SatUnsatRupEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if err := rup.VerifyUNSAT(ev.NumVars, ev.Clauses, ev.Trace); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("RUP verification failed: %v", err))
	}
	return nil
}

func verifySatModel(o *Obligation) error {
	// PROVED is canonical for `solve sat` SAT; REFUTED is canonical when
	// refuting a theorem via a SAT counterexample to its negation.
	if o.Status != StatusProved && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SatModel status must be PROVED or REFUTED, got %s", o.Status))
	}
	var ev SatModelEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if err := rup.VerifyModel(ev.NumVars, ev.Clauses, ev.Model); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SAT model verification failed: %v", err))
	}
	return nil
}

func verifyBoundedForall(o *Obligation) error {
	if o.Status != StatusBounded && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BoundedForall MUST have status BOUNDED or REFUTED (never %s)", o.Status))
	}
	var ev BoundedForallEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Var) == "" {
		return certErr(errCertInvalid, o.ID, "BoundedForall requires non-empty var")
	}
	lo, err := parseBigInt(ev.Lo)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall lo: %v", err))
	}
	hi, err := parseBigInt(ev.Hi)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall hi: %v", err))
	}
	if hi.Cmp(lo) < 0 {
		return certErr(errCertInvalid, o.ID, "BoundedForall requires hi >= lo")
	}
	if ev.Limit <= 0 || ev.Limit > maxBoundedForallLimit {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall limit %d out of range [1, %d]", ev.Limit, maxBoundedForallLimit))
	}
	span := new(big.Int).Sub(hi, lo)
	span.Add(span, big.NewInt(1))
	if !span.IsInt64() || span.Int64() > ev.Limit {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall range count %s exceeds limit %d", span.String(), ev.Limit))
	}
	expr, err := parseKExpr(ev.Expr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall invalid expr: %v", err))
	}

	if o.Status == StatusRefuted {
		ce, err := parseBigInt(ev.Counterexample)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall counterexample: %v", err))
		}
		if ce.Cmp(lo) < 0 || ce.Cmp(hi) > 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall counterexample %s outside [%s, %s]", ce.String(), lo.String(), hi.String()))
		}
		ok, err := evalBoolExpr(expr, map[string]*big.Rat{ev.Var: new(big.Rat).SetInt(ce)})
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall counterexample eval: %v", err))
		}
		if ok {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall counterexample %s actually satisfies %s", ce.String(), ev.Expr))
		}
		return nil
	}

	// StatusBounded: exhaustively verify every integer in [lo, hi].
	one := big.NewInt(1)
	cur := new(big.Int).Set(lo)
	env := map[string]*big.Rat{}
	for cur.Cmp(hi) <= 0 {
		env[ev.Var] = new(big.Rat).SetInt(cur)
		ok, err := evalBoolExpr(expr, env)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall eval at %s=%s: %v", ev.Var, cur.String(), err))
		}
		if !ok {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BoundedForall falsified at %s=%s", ev.Var, cur.String()))
		}
		cur.Add(cur, one)
	}
	return nil
}

func isIdentChar(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'
}

func substIdentText(src, name, repl string) string {
	var b strings.Builder
	b.Grow(len(src))
	i := 0
	for i < len(src) {
		if isIdentChar(src[i]) {
			start := i
			for i < len(src) && isIdentChar(src[i]) {
				i++
			}
			tok := src[start:i]
			if tok == name {
				b.WriteString(repl)
			} else {
				b.WriteString(tok)
			}
			continue
		}
		b.WriteByte(src[i])
		i++
	}
	return b.String()
}

func splitTopImplies(s string) (hyp, concl string, ok bool) {
	depth := 0
	for i := 0; i+1 < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '=':
			if depth == 0 && s[i+1] == '>' {
				return strings.TrimSpace(s[:i]), strings.TrimSpace(s[i+2:]), true
			}
		}
	}
	return "", "", false
}

func inferInductionStepVar(body, indVar, hyp string) string {
	nb := normNoSpace(body)
	nh := normNoSpace(hyp)
	// Locate first standalone occurrence of indVar in nb.
	i := 0
	for i < len(nb) {
		if isIdentChar(nb[i]) {
			start := i
			for i < len(nb) && isIdentChar(nb[i]) {
				i++
			}
			if nb[start:i] == indVar {
				if start <= len(nh) && nb[:start] == nh[:start] {
					j := start
					for j < len(nh) && isIdentChar(nh[j]) {
						j++
					}
					if j > start {
						return nh[start:j]
					}
				}
				return indVar
			}
			continue
		}
		i++
	}
	return indVar
}

func matchInductionGoals(goal, baseGoal, stepGoal string) error {
	g := strings.TrimSpace(goal)
	if !strings.HasPrefix(strings.ToLower(g), "forall ") {
		return fmt.Errorf("Induction1D goal %q must start with 'forall <var>:'", goal)
	}
	colon := strings.IndexByte(g, ':')
	if colon < 0 {
		return fmt.Errorf("Induction1D goal %q missing ':'", goal)
	}
	header := strings.TrimSpace(g[len("forall "):colon])
	body := strings.TrimSpace(g[colon+1:])
	if header == "" || body == "" {
		return fmt.Errorf("Induction1D goal %q has empty quantifier or body", goal)
	}
	j := 0
	for j < len(header) && isIdentChar(header[j]) {
		j++
	}
	indVar := header[:j]
	if indVar == "" {
		return fmt.Errorf("Induction1D goal %q missing induction variable", goal)
	}
	baseVal := "0"
	restHdr := strings.TrimSpace(header[j:])
	if strings.HasPrefix(restHdr, ">=") {
		v := strings.TrimSpace(restHdr[2:])
		if _, err := parseBigInt(v); err != nil {
			return fmt.Errorf("Induction1D goal %q has non-integer base bound %q", goal, v)
		}
		baseVal = v
	}
	wantBase := normNoSpace(substIdentText(body, indVar, baseVal))
	if normNoSpace(baseGoal) != wantBase {
		return fmt.Errorf("Induction1D base_goal %q does not match %s[%s:=%s]", baseGoal, body, indVar, baseVal)
	}
	hyp, concl, ok := splitTopImplies(stepGoal)
	if !ok || hyp == "" || concl == "" {
		return fmt.Errorf("Induction1D step_goal %q must be of the form P(k) => P(k+1)", stepGoal)
	}
	stepVar := inferInductionStepVar(body, indVar, hyp)
	if normNoSpace(hyp) != normNoSpace(substIdentText(body, indVar, stepVar)) {
		return fmt.Errorf("Induction1D step_goal hypothesis %q does not match %s[%s:=%s]", hyp, body, indVar, stepVar)
	}
	wantConcl1 := normNoSpace(substIdentText(body, indVar, stepVar+"+1"))
	wantConcl2 := normNoSpace(substIdentText(body, indVar, "("+stepVar+"+1)"))
	nc := normNoSpace(concl)
	if nc != wantConcl1 && nc != wantConcl2 {
		return fmt.Errorf("Induction1D step_goal conclusion %q does not match %s[%s:=%s+1]", concl, body, indVar, stepVar)
	}
	return nil
}

func verifyInduction1D(o *Obligation, depth int) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Induction1D requires status PROVED, got %s", o.Status))
	}
	var ev Induction1DEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	baseGoal := strings.TrimSpace(ev.BaseGoal)
	stepGoal := strings.TrimSpace(ev.StepGoal)
	if baseGoal == "" || stepGoal == "" {
		return certErr(errCertInvalid, o.ID, "Induction1D requires non-empty base_goal and step_goal")
	}
	if len(o.SubProofs) != 2 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Induction1D requires exactly 2 sub-proofs (base and step), got %d", len(o.SubProofs)))
	}
	base, step := &o.SubProofs[0], &o.SubProofs[1]
	if base.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Induction1D base case must be PROVED, got %s", base.Status))
	}
	if step.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("Induction1D step case must be PROVED, got %s", step.Status))
	}
	if strings.TrimSpace(base.Goal) == "" || strings.TrimSpace(base.Goal) != baseGoal {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Induction1D base sub-proof goal %q != %q", base.Goal, ev.BaseGoal))
	}
	if strings.TrimSpace(step.Goal) == "" || strings.TrimSpace(step.Goal) != stepGoal {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("Induction1D step sub-proof goal %q != %q", step.Goal, ev.StepGoal))
	}
	if err := matchInductionGoals(o.Goal, baseGoal, stepGoal); err != nil {
		return certErr(errCertInvalid, o.ID, err.Error())
	}
	verifySub := func(sp *Obligation) error {
		if sp.Rule == RulePolyEq {
			if depth+1 > maxProofDepth {
				return certErr(errCertInvalid, sp.ID, fmt.Sprintf("proof nesting depth exceeds limit %d", maxProofDepth))
			}
			if !ValidStatus(sp.Status) {
				return certErr(errCertInvalid, sp.ID, fmt.Sprintf("invalid status %q", sp.Status))
			}
			if len(bytes.TrimSpace(sp.Evidence)) > 0 {
				if err := checkStrictJSON(sp.Evidence, true); err != nil {
					return certErr(errCertInvalid, sp.ID, fmt.Sprintf("invalid %s evidence JSON: %v", sp.Rule, err))
				}
			}
			return verifyPolyEq(sp, true)
		}
		return verifyObligationDepth(sp, depth+1)
	}
	if err := verifySub(base); err != nil {
		return err
	}
	if err := verifySub(step); err != nil {
		return err
	}
	return nil
}

func verifyPrimeCert(o *Obligation) error {
	var ev PrimeCertEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	n, err := parseBigInt(ev.N)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert n: %v", err))
	}
	kind := strings.ToLower(strings.TrimSpace(ev.Kind))
	ps := num.PrimeStatus(strings.TrimSpace(ev.Status))

	// Probabilistic primality must NEVER be promoted to PROVED or CERTIFIED.
	if kind == "bpsw" || ps == num.ProbabilisticPrime {
		if o.Status == StatusProved || o.Status == StatusCertified {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("probabilistic primality (%s/%s) cannot be promoted to %s", ev.Kind, ev.Status, o.Status))
		}
		if o.Status != StatusUnknown && o.Status != StatusChecked {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("probabilistic primality must be UNKNOWN or CHECKED, got %s", o.Status))
		}
		if res, _ := num.IsPrime(num.NewIntFromBig(n)); res == num.Composite {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert BPSW rejected composite n=%s", n.String()))
		}
		return nil
	}

	if kind == "composite" || ps == num.Composite {
		if o.Status != StatusRefuted {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("composite PrimeCert requires status REFUTED, got %s", o.Status))
		}
		var cc CompositeCert
		if err := decodeStrictJSON(ev.Cert, &cc); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert composite witness: %v", err))
		}
		f, err := parseBigInt(cc.Factor)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert composite factor: %v", err))
		}
		if f.Cmp(big.NewInt(1)) <= 0 || f.Cmp(n) >= 0 || new(big.Int).Rem(n, f).Sign() != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert %s is not a non-trivial factor of %s", f.String(), n.String()))
		}
		return nil
	}

	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("PrimeCert %s requires status PROVED, got %s", ev.Kind, o.Status))
	}
	if ps != num.ProvedPrime {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("PrimeCert status field must be PROVED_PRIME, got %q", ev.Status))
	}

	switch kind {
	case "det_mr":
		if n.Cmp(detMRBound) >= 0 {
			return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("det_mr is only deterministic below %s (got %s)", detMRBound.String(), n.String()))
		}
		if !isPrimeDetMR(n) {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("det_mr rejected composite n=%s", n.String()))
		}
		return nil
	case "pratt":
		var pc PrattCert
		if len(bytes.TrimSpace(ev.Cert)) == 0 {
			return certErr(errCertInvalid, o.ID, "Pratt PrimeCert requires cert payload")
		}
		if err := decodeStrictJSON(ev.Cert, &pc); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("invalid Pratt cert: %v", err))
		}
		cn, err := parseBigInt(pc.N)
		if err != nil || cn.Cmp(n) != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("Pratt cert n=%q does not match obligation n=%q", pc.N, ev.N))
		}
		if err := verifyPratt(&pc, 0); err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		return nil
	case "pocklington":
		var pc PocklingtonCert
		if len(bytes.TrimSpace(ev.Cert)) == 0 {
			return certErr(errCertInvalid, o.ID, "Pocklington PrimeCert requires cert payload")
		}
		if err := decodeStrictJSON(ev.Cert, &pc); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("invalid Pocklington cert: %v", err))
		}
		cn, err := parseBigInt(pc.N)
		if err != nil || cn.Cmp(n) != 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("Pocklington cert n=%q does not match obligation n=%q", pc.N, ev.N))
		}
		if err := verifyPocklington(&pc, 0); err != nil {
			return certErr(errCertInvalid, o.ID, err.Error())
		}
		return nil
	default:
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("unknown PrimeCert kind %q", ev.Kind))
	}
}

func verifySOS(o *Obligation) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("SOS requires status PROVED, got %s", o.Status))
	}
	var ev SOSEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	pExpr, err := parseKExpr(ev.Poly)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS invalid poly: %v", err))
	}
	p, err := exprToPoly(pExpr)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS poly is not polynomial: %v", err))
	}
	lb, err := parseRat(ev.LowerBound)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS lower_bound: %v", err))
	}
	allowed := map[string]bool{}
	for _, v := range ev.Vars {
		allowed[v] = true
	}
	checkVars := func(e *kExpr) error {
		if len(allowed) == 0 {
			return nil
		}
		used := map[string]bool{}
		collectVars(e, used)
		for v := range used {
			if !allowed[v] {
				return fmt.Errorf("undeclared variable %q", v)
			}
		}
		return nil
	}
	if err := checkVars(pExpr); err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS poly: %v", err))
	}

	sosSum := newKPolyZero()
	for i, term := range ev.Terms {
		c, err := parseRat(term.Coeff)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d coeff: %v", i, err))
		}
		if c.Sign() < 0 {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d has negative coefficient %s", i, c.RatString()))
		}
		qExpr, err := parseKExpr(term.Poly)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d poly: %v", i, err))
		}
		if err := checkVars(qExpr); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d: %v", i, err))
		}
		q, err := exprToPoly(qExpr)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d not polynomial: %v", i, err))
		}
		q2, err := q.mul(q)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d expansion failed: %v", i, err))
		}
		scaled, err := newKPolyConst(c).mul(q2)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("SOS term %d scaling failed: %v", i, err))
		}
		sosSum = sosSum.add(scaled)
	}
	residual := p.sub(newKPolyConst(lb)).sub(sosSum)
	if !residual.isZero() {
		return certErr(errCertInvalid, o.ID, "SOS identity failed: poly - lower_bound - sum(c_i * q_i^2) != 0")
	}
	return nil
}

func verifyBuckinghamPi(o *Obligation) error {
	if o.Status != StatusProved {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("BuckinghamPi requires status PROVED, got %s", o.Status))
	}
	var ev BuckinghamPiEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	n := len(ev.Names)
	if n == 0 || len(ev.Dims) != n {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi names/dims mismatch: len(names)=%d, len(dims)=%d", n, len(ev.Dims)))
	}
	if len(ev.Vectors) == 0 {
		return certErr(errCertInvalid, o.ID, "BuckinghamPi requires at least one nullspace vector")
	}
	seenNames := make(map[string]bool, n)
	dimVecs := make([]map[string]*big.Rat, n)
	allDimKeys := map[string]bool{}
	var refIsTuple bool
	var refTupleLen int
	for j := 0; j < n; j++ {
		name := strings.TrimSpace(ev.Names[j])
		if name == "" {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi empty variable name at index %d", j))
		}
		if seenNames[name] {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi duplicate variable name %q", name))
		}
		seenNames[name] = true
		dv, isTuple, tupleLen, err := parseDimVec(ev.Dims[j])
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi dim[%d] (%s): %v", j, ev.Names[j], err))
		}
		if j == 0 {
			refIsTuple = isTuple
			refTupleLen = tupleLen
		} else {
			if isTuple != refIsTuple {
				return certErr(errCertInvalid, o.ID, "BuckinghamPi cannot mix named dimension expressions and exponent tuples")
			}
			if isTuple && tupleLen != refTupleLen {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi tuple length mismatch at %s: got %d, want %d", ev.Names[j], tupleLen, refTupleLen))
			}
		}
		dimVecs[j] = dv
		for k := range dv {
			allDimKeys[k] = true
		}
	}
	for g, vec := range ev.Vectors {
		if len(vec) != n {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi vector %d length %d != %d", g, len(vec), n))
		}
		exps := make([]*big.Rat, n)
		allZero := true
		for j := 0; j < n; j++ {
			r, err := parseRat(vec[j])
			if err != nil {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi vector[%d][%d]: %v", g, j, err))
			}
			exps[j] = r
			if r.Sign() != 0 {
				allZero = false
			}
		}
		if allZero {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi vector %d is identically zero", g))
		}
		for dk := range allDimKeys {
			acc := new(big.Rat)
			for j := 0; j < n; j++ {
				if dj, ok := dimVecs[j][dk]; ok && exps[j].Sign() != 0 {
					acc.Add(acc, new(big.Rat).Mul(dj, exps[j]))
				}
			}
			if acc.Sign() != 0 {
				return certErr(errCertInvalid, o.ID, fmt.Sprintf("BuckinghamPi vector %d is not dimensionless on %s (residual=%s)", g, dk, acc.RatString()))
			}
		}
	}
	return nil
}

func verifyCheckedSim(o *Obligation) error {
	if o.Status != StatusChecked && o.Status != StatusUnknown {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("CheckedSim MUST have status CHECKED or UNKNOWN (never %s)", o.Status))
	}
	var ev CheckedSimEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Method) == "" {
		return certErr(errCertInvalid, o.ID, "CheckedSim requires non-empty method")
	}
	if ev.Steps <= 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CheckedSim steps must be > 0, got %d", ev.Steps))
	}
	if math.IsNaN(ev.MaxDH) || math.IsInf(ev.MaxDH, 0) || ev.MaxDH < 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CheckedSim invalid max_dh %v", ev.MaxDH))
	}
	if math.IsNaN(ev.Tol) || math.IsInf(ev.Tol, 0) || ev.Tol <= 0 || ev.Tol > maxCheckedSimTol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CheckedSim invalid tol %v (must be in (0, %g])", ev.Tol, maxCheckedSimTol))
	}
	if o.Status == StatusChecked && ev.MaxDH > ev.Tol {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CheckedSim max_dh %g exceeds tolerance %g", ev.MaxDH, ev.Tol))
	}
	return nil
}

func verifyRuntimeCheck(o *Obligation) error {
	if o.Status != StatusChecked && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("RuntimeCheck MUST have status CHECKED or REFUTED (never %s)", o.Status))
	}
	var ev RuntimeCheckEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if strings.TrimSpace(ev.Contract) == "" {
		return certErr(errCertInvalid, o.ID, "RuntimeCheck requires non-empty contract")
	}
	if ev.Passed && o.Status != StatusChecked {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("passed RuntimeCheck must be CHECKED, got %s", o.Status))
	}
	if !ev.Passed && o.Status != StatusRefuted {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("failed RuntimeCheck must be REFUTED, got %s", o.Status))
	}
	return nil
}

func verifyCollatzSieve(o *Obligation) error {
	if o.Status != StatusBounded {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("CollatzSieve MUST have status BOUNDED (never %s)", o.Status))
	}
	var ev CollatzSieveEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	if ev.K < 1 || ev.K > 20 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve k=%d out of range [1, 20]", ev.K))
	}
	wantTotal := int64(1) << uint(ev.K)
	if ev.Total != wantTotal {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve total=%d != 2^%d (%d)", ev.Total, ev.K, wantTotal))
	}
	if len(ev.Rules) == 0 {
		return certErr(errCertInvalid, o.ID, "CollatzSieve requires at least one verified contracting rule")
	}
	seen := make(map[string]bool, len(ev.Rules))
	for i, r := range ev.Rules {
		res, err := parseBigInt(r.Residue)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve rule %d residue: %v", i, err))
		}
		a, err := parseBigInt(r.A)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve rule %d a: %v", i, err))
		}
		b, err := parseBigInt(r.B)
		if err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve rule %d b: %v", i, err))
		}
		key := res.String()
		if seen[key] {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve duplicate residue %s", key))
		}
		seen[key] = true
		if err := num.VerifyCollatzRule(num.CollatzRule{
			K:       ev.K,
			Residue: num.NewIntFromBig(res),
			Steps:   r.Steps,
			A:       num.NewIntFromBig(a),
			B:       num.NewIntFromBig(b),
		}); err != nil {
			return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzSieve rule %d invalid: %v", i, err))
		}
	}
	return nil
}

func verifyCollatzRange(o *Obligation) error {
	if o.Status != StatusBounded {
		return certErr(errCertPromotionForbidden, o.ID, fmt.Sprintf("CollatzRange MUST have status BOUNDED (never %s)", o.Status))
	}
	var ev CollatzRangeEvidence
	if err := decodeEvidence(o, &ev); err != nil {
		return err
	}
	lo, err := parseBigInt(ev.Lo)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange lo: %v", err))
	}
	hi, err := parseBigInt(ev.Hi)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange hi: %v", err))
	}
	if lo.Sign() <= 0 || hi.Cmp(lo) < 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange requires 1 <= lo <= hi (got [%s, %s])", lo.String(), hi.String()))
	}
	if ev.Limit <= 0 || ev.Limit > maxCollatzRangeLimit {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange limit %d out of range [1, %d]", ev.Limit, maxCollatzRangeLimit))
	}
	count := new(big.Int).Sub(hi, lo)
	count.Add(count, big.NewInt(1))
	if !count.IsInt64() || count.Int64() > ev.Limit {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange count %s exceeds limit %d", count.String(), ev.Limit))
	}
	maxStepN, err := parseBigInt(ev.MaxStepN)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange max_step_n: %v", err))
	}
	maxPeak, err := parseBigInt(ev.MaxPeak)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange max_peak: %v", err))
	}
	maxPeakN, err := parseBigInt(ev.MaxPeakN)
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange max_peak_n: %v", err))
	}
	res, err := num.CollatzRange(num.NewIntFromBig(lo), num.NewIntFromBig(hi))
	if err != nil {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf("CollatzRange re-execution failed: %v", err))
	}
	if res.MaxSteps != ev.MaxSteps ||
		res.MaxStepN.ToBigInt().Cmp(maxStepN) != 0 ||
		res.MaxPeak.ToBigInt().Cmp(maxPeak) != 0 ||
		res.MaxPeakN.ToBigInt().Cmp(maxPeakN) != 0 {
		return certErr(errCertInvalid, o.ID, fmt.Sprintf(
			"CollatzRange mismatch: claimed (max_steps=%d@%s, max_peak=%s@%s), verified (max_steps=%d@%s, max_peak=%s@%s)",
			ev.MaxSteps, maxStepN.String(), maxPeak.String(), maxPeakN.String(),
			res.MaxSteps, res.MaxStepN.String(), res.MaxPeak.String(), res.MaxPeakN.String(),
		))
	}
	return nil
}
