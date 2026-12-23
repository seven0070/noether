#!/usr/bin/env python3
"""noether_verify.py -- a second, fully independent Noether verifier (Python 3, stdlib only).

It re-implements, from the published formats and rules (not by calling or translating
the Go code at runtime), the checks performed by Noether's Go trusted core:

  --dimacs F.cnf --drat F.drat   DIMACS CNF parser + DRAT checker (RUP + RAT + deletions)
  --cert  F.cert.json            cert/v1 and cert/v2: strict JSON, canonical SHA-256 digest,
                                 status-lattice monotonicity, per-rule obligation checks
  --pkg   F.pkg.json             noether.pkg/v1 Proof-Carrying Package

Exit codes:  0 = VALID, 1 = INVALID (definitively rejected), 2 = usage error, 4 = internal error,
             3 = UNSUPPORTED (some obligation uses a rule this verifier does not implement and
                 nothing else was found wrong; this verifier abstains and NEVER reports VALID).
Rules implemented independently here (semantic check, exact rationals via fractions.Fraction):
  cert/v1: Refl Sym Trans Cong PolyEq LinArith IntervalBound(rational+abs+sqrt fragment) SatUnsatRup SatModel
           BoundedForall Induction1D PrimeCert SOS BuckinghamPi CheckedSim RuntimeCheck CollatzSieve CollatzRange
  cert/v2: GrobnerIdeal Nullstellensatz SmtModel(bool/LRA/LIA/eq-without-EUF subset) MatCert(all ops incl.
           Krawczyk, exact intervals) QuantumCert(ComplexRat, ComplexIV) PdeMonitor BmcCert(mode=refuted)
           SynthCert(mode=bounded)
           SmtUnsat(Farkas/EUF/BB-split/CG-cut/BV-blast + RUP) OdeEnclosure(exact interval Taylor jet + Picard-Lindelof)
           LoopInvariant(sub-proof recursion + status lattice + role binding)
Abstains (exit 3, never VALID) on: IntervalBound with sin/cos/tan/exp/ln
or non-integer powers, SmtModel with EUF, QuantumCert float64/ComplexFloat, BmcCert bounded/k_induction,
SynthCert smt.  The reason for each abstention is printed in --json output ("unsupported_reasons").
"""
import hashlib
import json
import math
import re
import sys
from fractions import Fraction

MAX_JSON_DEPTH = 128
MAX_PROOF_DEPTH = 128
MAX_EXPR_DEPTH = 128
MAX_POLY_TERMS = 10_000
MAX_POLY_DEGREE = 10_000
MAX_BOUNDED_FORALL_LIMIT = 1_000_000
MAX_CHECKED_SIM_TOL = 1.0
DEF_V, DEF_C, DEF_S = 1_000_000, 10_000_000, 10_000_000

STATUSES = ("PROVED", "REFUTED", "CERTIFIED", "BOUNDED", "CHECKED", "UNKNOWN")
STATUS_RANK = {"UNKNOWN": 0, "REFUTED": 1, "CHECKED": 2, "BOUNDED": 3, "CERTIFIED": 4, "PROVED": 5}
V1_RULES = ("Refl Sym Trans Cong PolyEq LinArith IntervalBound SatUnsatRup SatModel BoundedForall "
            "Induction1D PrimeCert SOS BuckinghamPi CheckedSim RuntimeCheck CollatzSieve CollatzRange").split()
V2_RULES = ("GrobnerIdeal Nullstellensatz SmtUnsat SmtModel MatCert OdeEnclosure QuantumCert "
            "PdeMonitor BmcCert SynthCert LoopInvariant").split()
IMPLEMENTED = set("Refl Sym Trans Cong PolyEq LinArith SatUnsatRup SatModel BoundedForall CheckedSim RuntimeCheck".split())

# Go's unicode.IsSpace set (str.strip() would also strip \x1c-\x1f, which Go does not).
GO_WS = "\t\n\v\f\r \u0085\u00a0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000"


class Invalid(Exception):
    """Definitive rejection."""


class Unsupported(Exception):
    """This verifier does not implement the check (abstain; never a pass)."""


# ---------------------------------------------------------------------------------------
# JSON layer: lossless numbers, ordered pairs, Go-compatible string/canonical encoding
# ---------------------------------------------------------------------------------------
class JNum(str):
    """A JSON number kept as its literal text (so digests never go through float)."""


class JObj:
    __slots__ = ("pairs",)

    def __init__(self, pairs):
        self.pairs = pairs


def _no_const(name):
    raise ValueError("non-JSON constant " + name)


_LONE_SURR = re.compile("[\ud800-\udfff]")


def _gostr(s):
    # Go replaces lone surrogate escapes / invalid UTF-8 with U+FFFD.
    return _LONE_SURR.sub("\ufffd", s) if _LONE_SURR.search(s) else s


def _norm_tree(v):
    if isinstance(v, JNum):
        return v
    if isinstance(v, str):
        return _gostr(v)
    if isinstance(v, JObj):
        return JObj([(_gostr(k), _norm_tree(x)) for k, x in v.pairs])
    if isinstance(v, list):
        return [_norm_tree(x) for x in v]
    return v


def parse_json(data):
    """Parse bytes/str to a tree: JObj / list / str / JNum / True / False / None."""
    if isinstance(data, bytes):
        data = data.decode("utf-8", errors="replace")
    try:
        v = json.loads(data, object_pairs_hook=JObj, parse_float=JNum, parse_int=JNum,
                       parse_constant=_no_const)
    except RecursionError:
        raise Invalid("JSON nesting too deep")
    except (ValueError, TypeError) as e:
        raise Invalid("invalid JSON: %s" % e)
    return _norm_tree(v)


def check_strict_tree(v, depth=0):
    """Go checkStrictJSON: depth cap and case-insensitive duplicate-key rejection."""
    if depth > MAX_JSON_DEPTH:
        raise Invalid("JSON nesting depth exceeds limit %d" % MAX_JSON_DEPTH)
    if isinstance(v, JObj):
        seen = set()
        for k, x in v.pairs:
            lk = k.lower()
            if lk in seen:
                raise Invalid("duplicate JSON object key %r" % k)
            seen.add(lk)
            check_strict_tree(x, depth + 1)
    elif isinstance(v, list):
        for x in v:
            check_strict_tree(x, depth + 1)


_ESC = {'"': '\\"', "\\": "\\\\", "\b": "\\b", "\f": "\\f", "\n": "\\n", "\r": "\\r", "\t": "\\t"}


def go_json_string(s, escape_html):
    out = ['"']
    for ch in s:
        if ch in _ESC:
            out.append(_ESC[ch])
        elif ch < " ":
            out.append("\\u%04x" % ord(ch))
        elif escape_html and ch in "<>&":
            out.append("\\u%04x" % ord(ch))
        elif ch in "\u2028\u2029":
            out.append("\\u%04x" % ord(ch))
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def canonical_json(v):
    """Sorted keys, no whitespace, numbers verbatim, strings as Go json.Marshal (HTML-escaped)."""
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, JNum):
        return str(v)
    if isinstance(v, str):
        return go_json_string(v, True)
    if isinstance(v, list):
        return "[" + ",".join(canonical_json(x) for x in v) + "]"
    if isinstance(v, JObj):
        d = {}
        for k, x in v.pairs:  # duplicates are rejected before canonicalisation
            d[k] = x
        return "{" + ",".join(go_json_string(k, True) + ":" + canonical_json(d[k])
                              for k in sorted(d, key=lambda z: z.encode("utf-8"))) + "}"
    raise Invalid("unencodable JSON value")


# ---------------------------------------------------------------------------------------
# Typed (Go-struct-like) decoding of evidence payloads
# ---------------------------------------------------------------------------------------
INT_RE = re.compile(r"^-?[0-9]+$")


def _t_str(v, path):
    if v is None:
        return ""
    if isinstance(v, str):
        return v
    raise Invalid("%s: expected string" % path)


def _t_int(bits):
    lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1

    def f(v, path):
        if v is None:
            return 0
        if isinstance(v, JNum) and INT_RE.match(v):
            n = int(v)
            if lo <= n <= hi:
                return n
        raise Invalid("%s: expected int%d" % (path, bits))
    return f


def _t_float(v, path):
    if v is None:
        return 0.0
    if isinstance(v, JNum):
        try:
            x = float(v)
        except (ValueError, OverflowError):
            raise Invalid("%s: bad float" % path)
        if math.isinf(x):
            raise Invalid("%s: float out of range" % path)
        return x
    raise Invalid("%s: expected number" % path)


def _t_bool(v, path):
    if v is None:
        return False
    if v is True or v is False:
        return v
    raise Invalid("%s: expected bool" % path)


def _t_list(elem):
    def f(v, path):
        if v is None:
            return []
        if not isinstance(v, list):
            raise Invalid("%s: expected array" % path)
        return [elem(x, "%s[%d]" % (path, i)) for i, x in enumerate(v)]
    return f


def _t_map(elem):
    def f(v, path):
        if v is None:
            return {}
        if not isinstance(v, JObj):
            raise Invalid("%s: expected object" % path)
        return {k: elem(x, path + "." + k) for k, x in v.pairs}
    return f


def _t_struct(fields):
    """Strict struct decode: exact-case known keys only, then typed values."""
    def f(v, path):
        if v is None:
            return {k: None for k in fields}
        if not isinstance(v, JObj):
            raise Invalid("%s: expected object" % path)
        out = {}
        for k, x in v.pairs:
            if k not in fields:
                raise Invalid("%s: unknown or wrong-case JSON field %r" % (path, k))
            out[k] = fields[k](x, path + "." + k)
        for k in fields:
            out.setdefault(k, None)
        return out
    return f


def _t_raw(v, path):
    return v


CLAUSES = _t_list(_t_list(_t_int(32)))
EVIDENCE_SCHEMAS = {
    "Refl": _t_struct({"expr": _t_str}),
    "Sym": _t_struct({}),
    "Trans": _t_struct({}),
    "Cong": _t_struct({"op": _t_str}),
    "PolyEq": _t_struct({"lhs": _t_str, "rhs": _t_str, "witness": _t_map(_t_str)}),
    "LinArith": _t_struct({"a": _t_list(_t_list(_t_str)), "b": _t_list(_t_str), "strict": _t_list(_t_bool),
                           "farkas_y": _t_list(_t_str), "witness": _t_list(_t_str)}),
    "SatUnsatRup": _t_struct({"num_vars": _t_int(64), "clauses": CLAUSES, "trace": CLAUSES}),
    "SatModel": _t_struct({"num_vars": _t_int(64), "clauses": CLAUSES, "model": _t_list(_t_bool)}),
    "BoundedForall": _t_struct({"var": _t_str, "lo": _t_str, "hi": _t_str, "expr": _t_str,
                                "limit": _t_int(64), "counterexample": _t_str}),
    "CheckedSim": _t_struct({"method": _t_str, "steps": _t_int(64), "max_dh": _t_float, "tol": _t_float}),
    "RuntimeCheck": _t_struct({"contract": _t_str, "passed": _t_bool}),
}


# ---------------------------------------------------------------------------------------
# Certificate structure extraction (strict for --cert, Go-lenient for embedded pkg certs)
# ---------------------------------------------------------------------------------------
class Obl:
    __slots__ = ("id", "span", "status", "rule", "goal", "has_evidence", "evidence", "subs")


class CertData:
    __slots__ = ("schema", "lang", "source_sha256", "generated_at", "overall_status", "obligations", "digest")


CERT_KEYS = {"schema", "lang", "source_sha256", "generated_at", "overall_status", "obligations",
             "kernel_digest_sha256"}
OBL_KEYS = {"id", "span", "status", "rule", "goal", "evidence", "sub_proofs"}
SPAN_KEYS = {"file", "line", "col", "end_col"}


def _fields(v, keys, strict, path):
    """Return {key: value} for a struct-typed JSON object."""
    if v is None:
        return {}
    if not isinstance(v, JObj):
        raise Invalid("%s: expected object" % path)
    out = {}
    seen = {}
    for k, x in v.pairs:
        if strict:
            if k not in keys:
                raise Invalid("%s: unknown or wrong-case JSON field %r" % (path, k))
            out[k] = x
        else:
            hit = None
            if k in keys:
                hit = k
            else:
                for kk in keys:
                    if kk.lower() == k.lower():
                        hit = kk
                        break
            if hit is not None:
                if hit in seen:
                    raise Unsupported("duplicate JSON keys in lenient (package) parse at %s" % path)
                seen[hit] = True
                out[hit] = x
    return out


def extract_cert(v, strict, path="cert"):
    f = _fields(v, CERT_KEYS, strict, path)
    c = CertData()
    c.schema = _t_str(f.get("schema"), path + ".schema")
    c.lang = _t_str(f.get("lang"), path + ".lang")
    c.source_sha256 = _t_str(f.get("source_sha256"), path + ".source_sha256")
    c.generated_at = _t_str(f.get("generated_at"), path + ".generated_at")
    c.overall_status = _t_str(f.get("overall_status"), path + ".overall_status")
    c.digest = _t_str(f.get("kernel_digest_sha256"), path + ".kernel_digest_sha256")
    obs = f.get("obligations")
    if obs is None:
        obs = []
    if not isinstance(obs, list):
        raise Invalid("%s.obligations: expected array" % path)
    c.obligations = [extract_obl(o, strict, "%s.obligations[%d]" % (path, i), 0) for i, o in enumerate(obs)]
    return c


def extract_obl(v, strict, path, depth):
    if depth > MAX_JSON_DEPTH + 2:
        raise Invalid("proof nesting too deep")
    f = _fields(v, OBL_KEYS, strict, path)
    o = Obl()
    o.id = _t_str(f.get("id"), path + ".id")
    sp = _fields(f.get("span"), SPAN_KEYS, strict, path + ".span")
    o.span = (_t_str(sp.get("file"), path + ".span.file"),
              _t_int(64)(sp.get("line"), path + ".span.line"),
              _t_int(64)(sp.get("col"), path + ".span.col"),
              _t_int(64)(sp.get("end_col"), path + ".span.end_col"))
    o.status = _t_str(f.get("status"), path + ".status")
    o.rule = _t_str(f.get("rule"), path + ".rule")
    o.goal = _t_str(f.get("goal"), path + ".goal")
    o.has_evidence = "evidence" in f
    o.evidence = f.get("evidence")
    subs = f.get("sub_proofs")
    if subs is None:
        subs = []
    if not isinstance(subs, list):
        raise Invalid("%s.sub_proofs: expected array" % path)
    o.subs = [extract_obl(s, strict, "%s.sub_proofs[%d]" % (path, i), depth + 1) for i, s in enumerate(subs)]
    return o


def _evidence_canonical(o):
    if not o.has_evidence:
        return None
    check_strict_tree(o.evidence)
    return canonical_json(o.evidence)


def _digest_obl(o):
    parts = ['"id":' + go_json_string(o.id, False),
             '"span":{"file":%s,"line":%d,"col":%d,"end_col":%d}' % (go_json_string(o.span[0], False), o.span[1], o.span[2], o.span[3]),
             '"status":' + go_json_string(o.status, False),
             '"rule":' + go_json_string(o.rule, False),
             '"goal":' + go_json_string(o.goal, False)]
    ev = _evidence_canonical(o)
    if ev is not None:
        parts.append('"evidence":' + ev)
    if o.subs:
        parts.append('"sub_proofs":[' + ",".join(_digest_obl(s) for s in o.subs) + "]")
    return "{" + ",".join(parts) + "}"


def compute_digest(c):
    payload = ('{"schema":%s,"lang":%s,"source_sha256":%s,"overall_status":%s,"obligations":[%s]}' % (
        go_json_string(c.schema, False), go_json_string(c.lang, False),
        go_json_string(c.source_sha256, False), go_json_string(c.overall_status, False),
        ",".join(_digest_obl(o) for o in c.obligations)))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def combine_status(a, b):
    ra, rb = STATUS_RANK.get(a, -1), STATUS_RANK.get(b, -1)
    if ra < 0 or rb < 0:
        return "UNKNOWN"
    return a if ra <= rb else b


def overall_status(obs):
    if not obs:
        return "UNKNOWN"
    cur = obs[0].status
    if cur not in STATUS_RANK:
        return "UNKNOWN"
    for o in obs[1:]:
        cur = combine_status(cur, o.status)
    return cur


# ---------------------------------------------------------------------------------------
# Expression language (independent Pratt parser) + exact arithmetic over Q
# ---------------------------------------------------------------------------------------
_DEC_RE = re.compile(r"^[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?$")
_FRAC_RE = re.compile(r"^[+-]?[1-9][0-9]*/[1-9][0-9]*$|^[+-]?0/[1-9][0-9]*$")


def parse_rat(s):
    s = s.strip(GO_WS)
    if s == "":
        raise Invalid("empty rational literal")
    clean = s.replace("_", "")
    low = clean.lower()
    if low in ("nan", "inf", "+inf", "-inf", "infinity"):
        raise Invalid("non-finite rational")
    if low.lstrip("+-").startswith(("0x", "0b")):
        try:
            return Fraction(int(clean, 0))
        except ValueError:
            raise Invalid("invalid rational %r" % s)
    if "e" in low:
        exp = clean[low.index("e") + 1:]
        if "e" in exp.lower():
            raise Invalid("invalid rational exponent")
        try:
            ev = int(exp, 10) if re.match(r"^[+-]?[0-9]+$", exp) else None
        except ValueError:
            ev = None
        if ev is None or abs(ev) > 100_000:
            raise Invalid("rational exponent out of range")
    if _DEC_RE.match(clean):
        m = re.match(r"^([+-]?)([0-9]*)(?:\.([0-9]*))?(?:[eE]([+-]?[0-9]+))?$", clean)
        sign, ip, fp, ex = m.group(1), m.group(2), m.group(3) or "", m.group(4)
        if ip == "" and fp == "":
            raise Invalid("invalid rational %r" % s)
        val = Fraction(int((ip or "0") + fp), 10 ** len(fp))
        if ex:
            val *= Fraction(10) ** int(ex)
        return -val if sign == "-" else val
    if _FRAC_RE.match(clean):
        a, b = clean.split("/")
        return Fraction(int(a), int(b))
    if "/" in clean or low.lstrip("+-").startswith("0"):
        raise Unsupported("exotic rational literal %r (octal/hex-float forms)" % s)
    raise Invalid("invalid rational %r" % s)


def parse_bigint(s):
    s = s.strip(GO_WS)
    if s == "":
        raise Invalid("empty integer literal")
    clean = s.replace("_", "")
    digits = clean[1:] if clean[:1] in "+-" and clean else clean
    if digits == "":
        raise Invalid("invalid integer")
    if len(digits) > 1 and digits[0] == "0":
        raise Invalid("invalid integer (leading zero)")
    if not re.match(r"^[+-]?[0-9]+$", clean):
        raise Invalid("invalid integer")
    return int(clean)


_TOK_NUM_START = re.compile(r"[0-9]")
_TOK_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_TOK_DEC = re.compile(r"[0-9_]*(?:\.[0-9][0-9_]*)?")


def tokenize(src):
    toks, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c in " \t\n\v\f\r":
            i += 1
        elif c == "(":
            toks.append(("(", "(")); i += 1
        elif c == ")":
            toks.append((")", ")")); i += 1
        elif c == ",":
            toks.append((",", ",")); i += 1
        elif "0" <= c <= "9" or (c == "." and i + 1 < n and "0" <= src[i + 1] <= "9"):
            start = i
            if c == "0" and i + 1 < n and src[i + 1] in "xXbB":
                i += 2
                while i < n and (src[i].isascii() and (src[i].isalnum() or src[i] == "_")):
                    i += 1
            else:
                while i < n and ("0" <= src[i] <= "9" or src[i] == "_"):
                    i += 1
                if i < n and src[i] == "." and i + 1 < n and "0" <= src[i + 1] <= "9":
                    i += 1
                    while i < n and ("0" <= src[i] <= "9" or src[i] == "_"):
                        i += 1
                if i < n and src[i] in "eE":
                    save = i
                    i += 1
                    if i < n and src[i] in "+-":
                        i += 1
                    es = i
                    while i < n and "0" <= src[i] <= "9":
                        i += 1
                    if i == es:
                        i = save
            toks.append(("num", src[start:i]))
        elif c.isascii() and (c.isalpha() or c == "_"):
            m = _TOK_IDENT.match(src, i)
            toks.append(("id", m.group(0)))
            i = m.end()
        elif src.startswith("<=>", i):
            toks.append(("op", "<=>")); i += 3
        elif src[i:i + 2] in ("=>", "||", "&&", "==", "!=", "<=", ">="):
            toks.append(("op", src[i:i + 2])); i += 2
        elif c in "+-*/%^!<>":
            toks.append(("op", c)); i += 1
        else:
            raise Invalid("unexpected character %r in expression" % c)
    toks.append(("eof", ""))
    return toks


_BP = {"=>": (2, 1), "<=>": (2, 1), "||": (4, 5), "&&": (6, 7),
       "==": (8, 9), "!=": (8, 9), "<": (8, 9), "<=": (8, 9), ">": (8, 9), ">=": (8, 9),
       "+": (14, 15), "-": (14, 15), "*": (16, 17), "/": (16, 17), "%": (16, 17), "^": (20, 18)}


class _Parser:
    def __init__(self, toks):
        self.toks, self.pos, self.depth = toks, 0, 0

    def peek(self):
        return self.toks[self.pos]

    def next(self):
        t = self.toks[self.pos]
        if self.pos < len(self.toks) - 1:
            self.pos += 1
        return t

    def bp(self, min_bp):
        self.depth += 1
        if self.depth > MAX_EXPR_DEPTH:
            raise Invalid("expression nesting depth exceeds limit")
        try:
            lhs = self.prefix()
            while True:
                k, t = self.peek()
                if k != "op" or t not in _BP:
                    break
                lbp, rbp = _BP[t]
                if lbp < min_bp:
                    break
                self.next()
                rhs = self.bp(rbp)
                lhs = ("bin", t, lhs, rhs)
            return lhs
        finally:
            self.depth -= 1

    def prefix(self):
        k, t = self.next()
        if k == "num":
            return ("num", parse_rat(t))
        if k == "id":
            if t == "true":
                return ("bool", True)
            if t == "false":
                return ("bool", False)
            if self.peek()[0] == "(":
                self.next()
                args = []
                if self.peek()[0] != ")":
                    while True:
                        args.append(self.bp(0))
                        if self.peek()[0] == ",":
                            self.next()
                            continue
                        break
                if self.peek()[0] != ")":
                    raise Invalid("expected ')' after arguments")
                self.next()
                return ("call", t, tuple(args))
            return ("var", t)
        if k == "op":
            if t == "-":
                return ("neg", self.bp(18))
            if t == "+":
                return self.bp(18)
            if t == "!":
                return ("not", self.bp(18))
            raise Invalid("unexpected prefix operator %r" % t)
        if k == "(":
            inner = self.bp(0)
            if self.peek()[0] != ")":
                raise Invalid("expected ')'")
            self.next()
            return inner
        raise Invalid("unexpected token %r" % t)


def parse_expr(src):
    if src.strip(GO_WS) == "":
        raise Invalid("empty expression")
    p = _Parser(tokenize(src))
    e = p.bp(0)
    if p.peek()[0] != "eof":
        raise Invalid("unexpected token %r" % p.peek()[1])
    return e


def norm_rat_lit(e):
    """Fold 'numeric / numeric' (non-zero divisor) bottom-up, as the kernel normalises goals."""
    t = e[0]
    if t in ("num", "bool", "var"):
        return e
    if t in ("neg", "not"):
        return (t, norm_rat_lit(e[1]))
    if t == "bin":
        l, r = norm_rat_lit(e[2]), norm_rat_lit(e[3])
        if e[1] == "/" and l[0] == "num" and r[0] == "num" and r[1] != 0:
            return ("num", l[1] / r[1])
        return ("bin", e[1], l, r)
    return ("call", e[1], tuple(norm_rat_lit(a) for a in e[2]))


# ---- sparse multivariate polynomials over Q: {monomial: Fraction}, monomial = sorted ((var, exp), ...)
def p_const(c):
    return {(): Fraction(c)} if c != 0 else {}


def p_add(p, q):
    r = dict(p)
    for k, c in q.items():
        s = r.get(k, 0) + c
        if s == 0:
            r.pop(k, None)
        else:
            r[k] = s
    return r


def p_neg(p):
    return {k: -c for k, c in p.items()}


def p_mul(p, q):
    if not p or not q:
        return {}
    r = {}
    for k1, c1 in p.items():
        for k2, c2 in q.items():
            m = dict(k1)
            for v, e in k2:
                m[v] = m.get(v, 0) + e
            if sum(m.values()) > MAX_POLY_DEGREE:
                raise Invalid("polynomial degree exceeds kernel limit")
            key = tuple(sorted(m.items()))
            s = r.get(key, 0) + c1 * c2
            if s == 0:
                r.pop(key, None)
            else:
                r[key] = s
            if len(r) > MAX_POLY_TERMS:
                raise Invalid("polynomial term count exceeds kernel limit")
    return r


def p_pow(p, n):
    if n < 0 or n > MAX_POLY_DEGREE:
        raise Invalid("polynomial exponent out of range")
    res, base = p_const(1), p
    while n > 0:
        if n & 1:
            res = p_mul(res, base)
        n >>= 1
        if n > 0:
            base = p_mul(base, base)
    return res


def p_is_const(p):
    if not p:
        return Fraction(0)
    if len(p) == 1 and () in p:
        return p[()]
    return None


def to_ratfunc(e):
    one = p_const(1)
    t = e[0]
    if t == "num":
        return (p_const(e[1]), one)
    if t == "var":
        return ({((e[1], 1),): Fraction(1)}, one)
    if t == "neg":
        a = to_ratfunc(e[1])
        return (p_neg(a[0]), a[1])
    if t == "bin":
        op = e[1]
        a, b = to_ratfunc(e[2]), to_ratfunc(e[3])
        if op in "+-" and len(op) == 1:
            t1, t2 = p_mul(a[0], b[1]), p_mul(b[0], a[1])
            return (p_add(t1, t2) if op == "+" else p_add(t1, p_neg(t2)), p_mul(a[1], b[1]))
        if op == "*":
            return (p_mul(a[0], b[0]), p_mul(a[1], b[1]))
        if op == "/":
            if not b[0]:
                raise Invalid("division by zero polynomial")
            return (p_mul(a[0], b[1]), p_mul(a[1], b[0]))
        if op == "^":
            ec = p_is_const(b[0])
            if ec is None:
                raise Invalid("non-constant exponent")
            dc = p_is_const(b[1])
            if dc is None or dc == 0:
                raise Invalid("non-constant exponent denominator")
            ex = ec / dc
            if ex.denominator != 1 or not (-(1 << 63) <= ex.numerator < (1 << 63)):
                raise Invalid("exponent is not a machine integer")
            ev = ex.numerator
            if ev == 0:
                return (one, one)
            if ev == -(1 << 63):
                raise Invalid("exponent exceeds kernel limit")
            if ev > 0:
                return (p_pow(a[0], ev), p_pow(a[1], ev))
            if not a[0]:
                raise Invalid("zero raised to negative exponent")
            return (p_pow(a[1], -ev), p_pow(a[0], -ev))
        raise Invalid("unsupported operator %r in polynomial expression" % op)
    if t == "call" and e[1] == "pow" and len(e[2]) == 2:
        return to_ratfunc(("bin", "^", e[2][0], e[2][1]))
    raise Invalid("unsupported node in polynomial expression")


def rat_pow_int(base, exp):
    if exp == 0:
        return Fraction(1)
    if exp < -1_000_000 or exp > 1_000_000:
        raise Invalid("exponent exceeds kernel limit")
    if exp < 0:
        if base == 0:
            raise Invalid("zero raised to negative power")
        return Fraction(1) / (base ** (-exp))
    return base ** exp


def _int64(x):
    return x.denominator == 1 and -(1 << 63) <= x.numerator < (1 << 63)


def eval_rat(e, env):
    t = e[0]
    if t == "num":
        return e[1]
    if t == "var":
        if e[1] not in env:
            raise Invalid("unbound variable %r" % e[1])
        return env[e[1]]
    if t == "neg":
        return -eval_rat(e[1], env)
    if t == "bin":
        a, b, op = eval_rat(e[2], env), eval_rat(e[3], env), e[1]
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        if op == "/":
            if b == 0:
                raise Invalid("division by zero")
            return a / b
        if op == "%":
            if a.denominator != 1 or b.denominator != 1 or b == 0:
                raise Invalid("% requires nonzero integer operands")
            x, y = a.numerator, b.numerator
            return Fraction(int(math.fmod(0, 1)) + (abs(x) % abs(y)) * (1 if x >= 0 else -1))  # truncated remainder
        if op == "^":
            if not _int64(b):
                raise Invalid("exponent is not an int64")
            return rat_pow_int(a, b.numerator)
        raise Invalid("expected numeric operator, got %r" % op)
    if t == "call":
        name, args = e[1], e[2]
        if name == "abs":
            if len(args) != 1:
                raise Invalid("abs expects 1 argument")
            return abs(eval_rat(args[0], env))
        if name in ("min", "max"):
            if len(args) != 2:
                raise Invalid("%s expects 2 arguments" % name)
            a, b = eval_rat(args[0], env), eval_rat(args[1], env)
            if (name == "min" and a <= b) or (name == "max" and a >= b):
                return a
            return b
        if name in ("idiv", "floor_div"):
            if len(args) != 2:
                raise Invalid("%s expects 2 arguments" % name)
            a, b = eval_rat(args[0], env), eval_rat(args[1], env)
            if a.denominator != 1 or b.denominator != 1 or b == 0:
                raise Invalid("%s requires nonzero integers" % name)
            x, y = a.numerator, b.numerator
            if name == "idiv":  # truncated toward zero
                q = abs(x) // abs(y)
                return Fraction(q if (x >= 0) == (y > 0) else -q)
            # Euclidean division: remainder is always >= 0
            q = x // y
            if x - q * y < 0:
                q += 1
            return Fraction(q)
        if name == "pow":
            if len(args) != 2:
                raise Invalid("pow expects 2 arguments")
            a, b = eval_rat(args[0], env), eval_rat(args[1], env)
            if not _int64(b):
                raise Invalid("pow exponent must be int64")
            return rat_pow_int(a, b.numerator)
        raise Invalid("unsupported exact function %r" % name)
    raise Invalid("expected numeric expression")


def eval_bool(e, env):
    t = e[0]
    if t == "bool":
        return e[1]
    if t == "not":
        return not eval_bool(e[1], env)
    if t == "bin":
        op = e[1]
        if op == "&&":
            return eval_bool(e[2], env) and eval_bool(e[3], env)
        if op == "||":
            return eval_bool(e[2], env) or eval_bool(e[3], env)
        if op == "=>":
            return (not eval_bool(e[2], env)) or eval_bool(e[3], env)
        if op == "<=>":
            return eval_bool(e[2], env) == eval_bool(e[3], env)
        if op in ("==", "!=", "<", "<=", ">", ">="):
            a, b = eval_rat(e[2], env), eval_rat(e[3], env)
            return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]
    raise Invalid("expected boolean expression")


# ---- goal string helpers (byte-for-byte analogues of the kernel's text-level rules)
def strip_outer_parens(s):
    s = s.strip(GO_WS)
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth, wraps = 0, True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps = False
                    break
        if not wraps or depth != 0:
            break
        s = s[1:-1].strip(GO_WS)
    return s


def strip_theorem_prefix(s):
    t = s.strip(GO_WS)
    if t.startswith("theorem "):
        idx = t.find(":")
        if idx > len("theorem "):
            return t[idx + 1:].strip(GO_WS)
    return t


def split_equality(s):
    s = strip_outer_parens(s)
    depth = 0
    for i in range(len(s) - 1):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "=":
            if depth == 0 and s[i + 1] == "=" and (i == 0 or s[i - 1] not in "!<>"):
                return s[:i].strip(GO_WS), s[i + 2:].strip(GO_WS)
    return None


def split_disequality(s):
    s = strip_outer_parens(s)
    depth = 0
    for i in range(len(s) - 1):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "!":
            if depth == 0 and s[i + 1] == "=":
                return s[:i].strip(GO_WS), s[i + 2:].strip(GO_WS)
    return None


# ---------------------------------------------------------------------------------------
# SAT: DIMACS / DRAT / RUP engine (two-watched-literal, incremental, reason-tracking)
# Literal encoding: lit = 2*var + neg  (var is 0-based)
# ---------------------------------------------------------------------------------------
_INT_TOK = re.compile(r"^[+-]?[0-9]+$")


def _parse_lit_token(tok, nv):
    if not _INT_TOK.match(tok):
        raise Invalid("bad lit %r" % tok)
    v = int(tok)
    if v == -(1 << 63) or v > (1 << 63) - 1 or v < -(1 << 63) or v > nv or v < -nv:
        raise Invalid("bad lit %r" % tok)
    return v


def _enc(v):
    return (v - 1) << 1 if v > 0 else ((-v - 1) << 1) | 1


def parse_stream(text, is_drat, nv=0):
    """Return (numVars, clauses, steps). clauses: list[list[int]] (encoded); steps: list[(del, clause)]."""
    if len(text) > (256 << 20):
        raise Invalid("input too large")
    hdr = is_drat
    if is_drat and (nv < 0 or nv > DEF_V):
        raise Invalid("bad numVars")
    in_cl = False
    deleting = False
    cur = []
    clauses, steps = [], []
    for raw in text.split("\n"):
        s = raw.strip(GO_WS)
        if s == "" or s[0] == "c":
            continue
        f = s.split()
        # Go's strings.Fields splits on unicode whitespace; str.split() agrees for text input
        if not is_drat and f[0] == "p":
            if len(f) != 4 or hdr or in_cl or f[1] != "cnf":
                raise Invalid("bad header %r" % s)
            if not (_INT_TOK.match(f[2]) and _INT_TOK.match(f[3])):
                raise Invalid("bad header %r" % s)
            v, c = int(f[2]), int(f[3])
            if v < 0 or c < 0 or v > DEF_V or c > DEF_C:
                raise Invalid("bad header %r" % s)
            nv, hdr = v, True
            continue
        if not hdr:
            raise Invalid("missing header")
        for tok in f:
            if not is_drat and tok == "%" and not in_cl:
                return nv, clauses, steps
            if (not is_drat and tok == "%") or (is_drat and in_cl and tok == "d"):
                raise Invalid("bad token %r" % tok)
            if is_drat and tok == "d":
                deleting, in_cl = True, True
                continue
            v = _parse_lit_token(tok, nv)
            if v == 0:
                if (not is_drat and len(clauses) >= DEF_C) or (is_drat and len(steps) >= DEF_S):
                    raise Invalid("limit exceeded")
                if is_drat:
                    steps.append((deleting, cur))
                else:
                    clauses.append(cur)
                cur, deleting, in_cl = [], False, False
                continue
            in_cl = True
            l = _enc(v)
            if l not in cur:
                cur.append(l)
    if not hdr or in_cl:
        raise Invalid("malformed input")
    return nv, clauses, steps


class Checker:
    """Incremental clause database with unit propagation; supports RUP, RAT and deletion."""

    def __init__(self, num_vars, allow_dangling=False):
        self.n = num_vars
        self.val = [0] * (2 * num_vars)         # per literal: 1 true, -1 false, 0 unassigned
        self.watches = [[] for _ in range(2 * num_vars)]
        self.occ = [[] for _ in range(2 * num_vars)]
        self.clauses = []                       # id -> list of lits or None
        self.trail = []
        self.qhead = 0
        self.reason = {}                        # var -> clause id that forced it
        self.units = []                         # ids of active unit clauses
        self.counts = {}                        # sorted-tuple -> multiplicity
        self.ids = {}                           # sorted-tuple -> clause id (for len >= 1)
        self.n_empty = 0
        self.dead = False
        self.dirty = False
        self.allow_dangling = allow_dangling
        self.rup_steps = self.rat_steps = self.del_steps = 0

    # -- assignment primitives
    def _assign(self, lit, reason):
        self.val[lit] = 1
        self.val[lit ^ 1] = -1
        self.trail.append(lit)
        if reason is not None:
            self.reason[lit >> 1] = reason

    def _undo(self, mark):
        val, trail = self.val, self.trail
        for l in trail[mark:]:
            val[l] = 0
            val[l ^ 1] = 0
            self.reason.pop(l >> 1, None)
        del trail[mark:]
        self.qhead = mark

    def _propagate(self):
        """Return True on conflict."""
        val, watches, clauses, trail = self.val, self.watches, self.clauses, self.trail
        while self.qhead < len(trail):
            p = trail[self.qhead]
            self.qhead += 1
            fl = p ^ 1                          # literal that just became false
            ws = watches[fl]
            j = 0
            i = 0
            n = len(ws)
            while i < n:
                cid = ws[i]
                i += 1
                c = clauses[cid]
                if c is None:
                    continue
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                if val[c[0]] == 1:
                    ws[j] = cid
                    j += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    if val[c[k]] >= 0:
                        c[1], c[k] = c[k], c[1]
                        watches[c[1]].append(cid)
                        found = True
                        break
                if found:
                    continue
                ws[j] = cid
                j += 1
                if val[c[0]] == -1:
                    # conflict: keep remaining watches
                    while i < n:
                        ws[j] = ws[i]
                        j += 1
                        i += 1
                    del ws[j:]
                    return True
                self._assign(c[0], cid)
            del ws[j:]
        return False

    def _assume_negation(self, clause, skip=None):
        """Assign the negation of every literal of clause (except skip). True on conflict."""
        val = self.val
        for l in clause:
            if l == skip:
                continue
            if val[l] == 1:
                return True                      # literal already true -> clause satisfied/conflict
            if val[l] == 0:
                self._assign(l ^ 1, None)
        return self._propagate()

    # -- database maintenance
    def _rebuild(self):
        self._undo(0)
        self.dead = self.counts.get((), 0) > 0
        self.dirty = False
        keep = []
        for cid in self.units:
            c = self.clauses[cid]
            if c is None:
                continue
            keep.append(cid)
            if self.dead:
                continue
            l = c[0]
            if self.val[l] == -1:
                self.dead = True
            elif self.val[l] == 0:
                self._assign(l, cid)
        self.units = keep
        if not self.dead:
            self.dead = self._propagate()

    def _store(self, norm, key):
        cid = len(self.clauses)
        self.clauses.append(norm)
        self.ids[key] = cid
        for l in norm:
            self.occ[l].append(cid)
        if len(norm) == 1:
            self.units.append(cid)
            if not self.dead:
                l = norm[0]
                if self.val[l] == -1:
                    self.dead = True
                elif self.val[l] == 0:
                    self._assign(l, cid)
                    self.dead = self._propagate()
        else:
            if not self.dead and self.trail:
                norm.sort(key=lambda l: -self.val[l])    # true first, then unassigned, then false
            self.watches[norm[0]].append(cid)
            self.watches[norm[1]].append(cid)
            if not self.dead:
                a, b = self.val[norm[0]], self.val[norm[1]]
                if a == -1:
                    self.dead = True                     # every literal false
                elif a == 0 and b == -1:
                    self._assign(norm[0], cid)
                    self.dead = self._propagate()
        return cid

    @staticmethod
    def _normalise(clause):
        norm, seen = [], set()
        for l in clause:
            if (l ^ 1) in seen:
                return None                              # tautology
            if l not in seen:
                seen.add(l)
                norm.append(l)
        return norm

    def add_original(self, clause):
        norm = self._normalise(clause)
        if norm is None:
            return
        key = tuple(sorted(norm))
        self.counts[key] = self.counts.get(key, 0) + 1
        if self.counts[key] > 1:
            return
        if not norm:
            self.dead = True          # DB is trivially refutable; a terminal empty *lemma* is still required
            return
        self._store(norm, key)

    def add_lemma(self, clause, step_no, rat=True):
        norm = self._normalise(clause)
        if norm is None:
            return
        if self.dirty:
            self._rebuild()
        if self.dead:
            self.rup_steps += 1
        else:
            mark = len(self.trail)
            conflict = self._assume_negation(norm)
            if conflict:
                self.rup_steps += 1
            elif not norm:
                raise Invalid("empty clause not RUP at %d" % step_no)
            elif not rat:
                raise Invalid("trace clause %d is not RUP" % step_no)
            else:
                piv_neg = norm[0] ^ 1
                nset = set(norm)
                for did in list(self.occ[piv_neg]):
                    cl = self.clauses[did]
                    if cl is None:
                        continue
                    if any(q != piv_neg and (q ^ 1) in nset for q in cl):
                        continue                          # tautological resolvent
                    m2 = len(self.trail)
                    ok = self._assume_negation(cl, skip=piv_neg)
                    self._undo(m2)
                    if not ok:
                        self._undo(mark)
                        raise Invalid("step %d not RUP/RAT" % step_no)
                self.rat_steps += 1
            self._undo(mark)
        key = tuple(sorted(norm))
        self.counts[key] = self.counts.get(key, 0) + 1
        if not norm:
            self.n_empty += 1         # derived empty clauses only
            self.dead = True
            self.dirty = True
            return
        if self.counts[key] > 1:
            return
        self._store(norm, key)

    def delete(self, clause, step_no):
        norm = self._normalise(clause)
        if norm is None:
            return
        key = tuple(sorted(norm))
        cnt = self.counts.get(key, 0)
        if cnt == 0:
            if not self.allow_dangling:
                raise Invalid("dangling delete at %d" % step_no)
            return
        self.counts[key] = cnt - 1
        if not norm:
            if self.n_empty > 0:
                self.n_empty -= 1
            self.dirty = True
        elif cnt == 1:
            cid = self.ids.pop(key)
            c = self.clauses[cid]
            need = len(c) <= 1 or self.dead
            if not need:
                for l in c:
                    if self.val[l] == 1 and self.reason.get(l >> 1) == cid:
                        need = True
                        break
            self.clauses[cid] = None
            if need:
                self.dirty = True
        self.del_steps += 1

    def finish(self):
        return self.n_empty > 0


def verify_drat(cnf_text, drat_text, allow_dangling=False):
    nv, clauses, _ = parse_stream(cnf_text, False)
    _, _, steps = parse_stream(drat_text, True, nv)
    if len(clauses) > DEF_C or len(steps) > DEF_S:
        raise Invalid("bounds exceeded")
    ck = Checker(nv, allow_dangling)
    for c in clauses:
        ck.add_original(c)
    for i, (is_del, c) in enumerate(steps):
        if is_del:
            ck.delete(c, i)
        else:
            ck.add_lemma(c, i)
    if not ck.finish():
        raise Invalid("missing terminal empty clause")
    return {"num_vars": nv, "num_clauses": len(clauses), "steps": len(steps), "rup_steps": ck.rup_steps,
            "rat_steps": ck.rat_steps, "del_steps": ck.del_steps}


def _check_clause_bounds(nv, cs, label):
    for i, c in enumerate(cs):
        for l in c:
            if l < 0 or (l >> 1) >= nv:
                raise Invalid("rup: %s clause %d lit %d out of range" % (label, i, l))


def verify_rup_unsat(nv, orig, trace):
    """cert SatUnsatRup rule: trace must derive [] from orig by RUP alone (no RAT, no deletion)."""
    if nv < 0 or nv > 1_000_000:
        raise Invalid("rup: invalid numVars")
    _check_clause_bounds(nv, orig, "orig")
    _check_clause_bounds(nv, trace, "trace")
    ck = Checker(nv)
    for c in orig:
        ck.add_original(c)
    for i, c in enumerate(trace):
        ck.add_lemma(c, i, rat=False)
        if not c:
            return
    raise Invalid("rup: trace ended without deriving empty clause")


def verify_model(nv, orig, model):
    if nv < 0 or nv > 1_000_000 or len(model) != nv:
        raise Invalid("rup: invalid model length")
    _check_clause_bounds(nv, orig, "orig")
    for i, c in enumerate(orig):
        if not any(model[l >> 1] != bool(l & 1) for l in c):
            raise Invalid("rup: clause %d unsatisfied by model" % i)


# ---------------------------------------------------------------------------------------
# Per-rule obligation verification
# ---------------------------------------------------------------------------------------
def _need_status(o, allowed, rule):
    if o.status not in allowed:
        raise Invalid("[%s] %s status must be one of %s, got %s" % (o.id, rule, "/".join(allowed), o.status))


def _evidence_nonempty(o):
    return o.has_evidence and o.evidence is not None and not (isinstance(o.evidence, JObj) and False)


def decode_evidence(o):
    if not o.has_evidence or o.evidence is None:
        raise Invalid("[%s] rule %s requires non-null evidence" % (o.id, o.rule))
    check_strict_tree(o.evidence)
    return EVIDENCE_SCHEMAS[o.rule](o.evidence, "evidence")


def verify_obligation(o, depth, unsupported):
    if depth > MAX_PROOF_DEPTH:
        raise Invalid("proof nesting depth exceeds limit")
    if o.status not in STATUS_RANK:
        raise Invalid("[%s] invalid status %r" % (o.id, o.status))
    if o.rule not in V1_RULES and o.rule not in V2_RULES:
        raise Invalid("[%s] unknown proof rule %r" % (o.id, o.rule))
    if o.has_evidence and o.evidence is not None:
        check_strict_tree(o.evidence)
    elif o.has_evidence:
        pass  # explicit null
    r = o.rule
    if r in FULLY_UNSUPPORTED:
        unsupported.add(r)
        UNSUPPORTED_REASONS[r] = FULLY_UNSUPPORTED[r]
        return
    if r in EXT_RULES:
        try:
            EXT_RULES[r](o, depth, unsupported)
        except Unsupported as u:
            unsupported.add(r)
            UNSUPPORTED_REASONS[r] = str(u)
        return
    if r not in IMPLEMENTED:
        unsupported.add(r)
        return
    if r == "Refl":
        _need_status(o, ("PROVED",), r)
        ev = decode_evidence(o)
        expr = (ev["expr"] or "").strip(GO_WS)
        if expr == "":
            raise Invalid("Refl evidence requires non-empty expr")
        eq = split_equality(o.goal)
        if eq is None:
            raise Invalid("Refl goal must be an equality")
        if eq[0] != eq[1] or eq[0] != expr:
            raise Invalid("Refl goal does not match expr")
    elif r in ("Sym", "Trans"):
        _need_status(o, ("PROVED",), r)
        if o.has_evidence and (o.evidence is None or True):
            # evidence present (even "null") -> must decode as the empty struct
            decode_evidence(o)
        want = 1 if r == "Sym" else 2
        if len(o.subs) != want:
            raise Invalid("[%s] %s requires exactly %d sub-proof(s)" % (o.id, r, want))
        for s in o.subs:
            if s.status != "PROVED":
                raise Invalid("[%s] %s premise must be PROVED" % (o.id, r))
            verify_obligation(s, depth + 1, unsupported)
        eqs = [split_equality(s.goal) for s in o.subs]
        if any(e is None or e[0] == "" or e[1] == "" for e in eqs):
            raise Invalid("[%s] %s premises must be equalities" % (o.id, r))
        g = split_equality(o.goal)
        if r == "Sym":
            if g is None or g[0] == "" or g[1] == "":
                raise Invalid("Sym goal must be an equality")
            if g[0] != eqs[0][1] or g[1] != eqs[0][0]:
                raise Invalid("Sym goal is not the reverse of its premise")
        else:
            if eqs[0][1] != eqs[1][0]:
                raise Invalid("Trans chain mismatch")
            if g is None or g[0] != eqs[0][0] or g[1] != eqs[1][1]:
                raise Invalid("Trans conclusion mismatch")
    elif r == "Cong":
        _need_status(o, ("PROVED",), r)
        ev = decode_evidence(o)
        op = (ev["op"] or "").strip(GO_WS)
        if op == "":
            raise Invalid("Cong evidence requires non-empty op")
        if not o.subs:
            raise Invalid("Cong requires at least 1 sub-proof")
        for s in o.subs:
            if s.status != "PROVED":
                raise Invalid("Cong premise must be PROVED")
            verify_obligation(s, depth + 1, unsupported)
        g = split_equality(o.goal)
        if g is None:
            raise Invalid("Cong goal must be an equality")
        gl, gr = parse_expr(g[0]), parse_expr(g[1])
        if gl[0] == "call" and gr[0] == "call" and gl[1] == op and gr[1] == op:
            la, ra = list(gl[2]), list(gr[2])
        elif gl[0] == "bin" and gr[0] == "bin" and gl[1] == op and gr[1] == op:
            la, ra = [gl[2], gl[3]], [gr[2], gr[3]]
        else:
            raise Invalid("Cong goal does not apply operator on both sides")
        if len(la) != len(o.subs) or len(ra) != len(o.subs):
            raise Invalid("Cong arity mismatch")
        for i, s in enumerate(o.subs):
            se = split_equality(s.goal)
            if se is None:
                raise Invalid("Cong sub-proof goal must be an equality")
            try:
                sl, sr = parse_expr(se[0]), parse_expr(se[1])
            except Invalid:
                raise Invalid("Cong sub-proof %d goal does not match" % i)
            if sl != la[i] or sr != ra[i]:
                raise Invalid("Cong sub-proof %d goal does not match argument" % i)
    elif r == "PolyEq":
        _need_status(o, ("PROVED", "REFUTED"), r)
        verify_polyeq(o)
    elif r == "LinArith":
        verify_linarith(o)
    elif r == "SatUnsatRup":
        _need_status(o, ("REFUTED", "PROVED"), r)
        up = o.goal.strip(GO_WS).upper()
        if o.status == "PROVED" and (up == "SAT" or up.startswith("SAT:") or up.startswith("SAT ")):
            raise Invalid("SatUnsatRup PROVED conflicts with SAT goal")
        ev = decode_evidence(o)
        verify_rup_unsat(ev["num_vars"] or 0, ev["clauses"] or [], ev["trace"] or [])
    elif r == "SatModel":
        _need_status(o, ("PROVED", "REFUTED"), r)
        ev = decode_evidence(o)
        verify_model(ev["num_vars"] or 0, ev["clauses"] or [], ev["model"] or [])
    elif r == "BoundedForall":
        verify_bounded_forall(o)
    elif r == "CheckedSim":
        _need_status(o, ("CHECKED", "UNKNOWN"), r)
        ev = decode_evidence(o)
        if (ev["method"] or "").strip(GO_WS) == "":
            raise Invalid("CheckedSim requires non-empty method")
        if (ev["steps"] or 0) <= 0:
            raise Invalid("CheckedSim steps must be > 0")
        dh, tol = ev["max_dh"] or 0.0, ev["tol"] or 0.0
        if math.isnan(dh) or math.isinf(dh) or dh < 0:
            raise Invalid("CheckedSim invalid max_dh")
        if math.isnan(tol) or math.isinf(tol) or tol <= 0 or tol > MAX_CHECKED_SIM_TOL:
            raise Invalid("CheckedSim invalid tol")
        if o.status == "CHECKED" and dh > tol:
            raise Invalid("CheckedSim max_dh exceeds tolerance")
    elif r == "RuntimeCheck":
        _need_status(o, ("CHECKED", "REFUTED"), r)
        ev = decode_evidence(o)
        if (ev["contract"] or "").strip(GO_WS) == "":
            raise Invalid("RuntimeCheck requires non-empty contract")
        passed = bool(ev["passed"])
        if passed and o.status != "CHECKED":
            raise Invalid("passed RuntimeCheck must be CHECKED")
        if not passed and o.status != "REFUTED":
            raise Invalid("failed RuntimeCheck must be REFUTED")


def _has_rel_op(s):
    return any(t in s for t in ("<=", ">=", "==", "!=", "<", ">"))


def _validate_linarith_proved_goal(goal):
    g = goal.strip(GO_WS)
    if g == "":
        return
    low = g.lower()
    if any(t in low for t in ("unsat", "infeasible", "contradiction", "=> false", "=>false")):
        return
    cand = strip_theorem_prefix(g)
    idx = cand.find(":")
    if idx >= 0:
        cand = cand[idx + 1:].strip(GO_WS)
    pp = cand.find("(")
    if pp > 0 and cand.endswith(")"):
        prefix = cand[:pp].strip(GO_WS)
        if _has_rel_op(prefix):
            cand = prefix
    if not _has_rel_op(cand):
        raise Invalid("LinArith PROVED goal must be an arithmetic relation or UNSAT claim")
    try:
        e = parse_expr(cand)
    except Invalid:
        return
    if not _expr_vars(e):
        try:
            if not eval_bool(e, {}):
                raise Invalid("LinArith PROVED goal is a false closed claim")
        except Invalid as ex:
            if "false closed claim" in str(ex):
                raise


def _expr_vars(e):
    t = e[0]
    if t == "var":
        return {e[1]}
    if t in ("neg", "not"):
        return _expr_vars(e[1])
    if t == "bin":
        return _expr_vars(e[2]) | _expr_vars(e[3])
    if t == "call":
        out = set()
        for a in e[2]:
            out |= _expr_vars(a)
        return out
    return set()


def verify_linarith(o):
    _need_status(o, ("PROVED", "REFUTED"), "LinArith")
    if o.status == "PROVED":
        _validate_linarith_proved_goal(o.goal)
    ev = decode_evidence(o)
    A, B, strict = ev["a"] or [], ev["b"] or [], ev["strict"] or []
    m = len(A)
    if m == 0 or len(B) != m:
        raise Invalid("LinArith dimension mismatch")
    if strict and len(strict) != m:
        raise Invalid("LinArith strict length mismatch")
    cols = len(A[0])
    AR, BR = [], []
    for i in range(m):
        if len(A[i]) != cols:
            raise Invalid("LinArith row %d width mismatch" % i)
        AR.append([parse_rat(x) for x in A[i]])
        BR.append(parse_rat(B[i]))

    def is_strict(i):
        return i < len(strict) and strict[i]
    if o.status == "PROVED":
        fy = ev["farkas_y"] or []
        if len(fy) != m:
            raise Invalid("LinArith FarkasY length mismatch")
        y = [parse_rat(v) for v in fy]
        has_strict_pos = False
        for i, v in enumerate(y):
            if v < 0:
                raise Invalid("LinArith negative Farkas weight")
            if is_strict(i) and v > 0:
                has_strict_pos = True
        for j in range(cols):
            if sum((y[i] * AR[i][j] for i in range(m) if y[i] != 0 and AR[i][j] != 0), Fraction(0)) != 0:
                raise Invalid("LinArith y^T A != 0")
        yb = sum((y[i] * BR[i] for i in range(m) if y[i] != 0 and BR[i] != 0), Fraction(0))
        if yb > 0 or (yb == 0 and not has_strict_pos):
            raise Invalid("LinArith Farkas contradiction failed")
        return
    wit = ev["witness"] or []
    if len(wit) != cols:
        raise Invalid("LinArith witness length mismatch")
    x = [parse_rat(v) for v in wit]
    for i in range(m):
        acc = sum((AR[i][j] * x[j] for j in range(cols) if AR[i][j] != 0 and x[j] != 0), Fraction(0))
        if is_strict(i):
            if acc >= BR[i]:
                raise Invalid("LinArith witness violates strict row %d" % i)
        elif acc > BR[i]:
            raise Invalid("LinArith witness violates row %d" % i)


def verify_polyeq(o, allow_ind_goal=False):
    ev = decode_evidence(o)
    lhs_src, rhs_src = ev["lhs"] or "", ev["rhs"] or ""
    lhs, rhs = parse_expr(lhs_src), parse_expr(rhs_src)
    if o.goal.strip(GO_WS) != "":
        g = strip_theorem_prefix(o.goal)
        eq = split_equality(g)
        if eq is not None:
            gl, gr = parse_expr(eq[0]), parse_expr(eq[1])
            if norm_rat_lit(gl) != norm_rat_lit(lhs) or norm_rat_lit(gr) != norm_rat_lit(rhs):
                raise Invalid("PolyEq goal does not match evidence")
        else:
            de = split_disequality(g)
            if de is not None:
                gl, gr = parse_expr(de[0]), parse_expr(de[1])
                if norm_rat_lit(gl) != norm_rat_lit(lhs) or norm_rat_lit(gr) != norm_rat_lit(rhs):
                    raise Invalid("PolyEq goal does not match evidence (!=)")
            elif not allow_ind_goal:
                raise Invalid("PolyEq goal must be an equality lhs == rhs")
    lerr = rerr = None
    lrf = rrf = None
    try:
        lrf = to_ratfunc(lhs)
    except Invalid as e:
        lerr = e
    try:
        rrf = to_ratfunc(rhs)
    except Invalid as e:
        rerr = e
    if o.status == "PROVED":
        if lerr:
            raise Invalid("PolyEq LHS not rational/polynomial: %s" % lerr)
        if rerr:
            raise Invalid("PolyEq RHS not rational/polynomial: %s" % rerr)
        if not lrf[1] or not rrf[1]:
            raise Invalid("PolyEq zero denominator")
        diff = p_add(p_mul(lrf[0], rrf[1]), p_neg(p_mul(rrf[0], lrf[1])))
        if diff:
            raise Invalid("PolyEq identity failed")
        return
    wit = ev["witness"]
    if wit:
        env = {k: parse_rat(v) for k, v in wit.items()}
        if eval_rat(lhs, env) == eval_rat(rhs, env):
            raise Invalid("PolyEq counterexample invalid")
        return
    if lerr is None and rerr is None:
        try:
            diff = p_add(p_mul(lrf[0], rrf[1]), p_neg(p_mul(rrf[0], lrf[1])))
            c = p_is_const(diff)
            if c is not None and c != 0:
                return
        except Invalid:
            pass
    raise Invalid("PolyEq REFUTED requires a valid counterexample witness or nonzero constant residual")


def verify_bounded_forall(o):
    _need_status(o, ("BOUNDED", "REFUTED"), "BoundedForall")
    ev = decode_evidence(o)
    var = ev["var"] or ""
    if var.strip(GO_WS) == "":
        raise Invalid("BoundedForall requires non-empty var")
    lo, hi = parse_bigint(ev["lo"] or ""), parse_bigint(ev["hi"] or "")
    if hi < lo:
        raise Invalid("BoundedForall requires hi >= lo")
    limit = ev["limit"] or 0
    if limit <= 0 or limit > MAX_BOUNDED_FORALL_LIMIT:
        raise Invalid("BoundedForall limit out of range")
    if hi - lo + 1 > limit:
        raise Invalid("BoundedForall range count exceeds limit")
    expr = parse_expr(ev["expr"] or "")
    if o.status == "REFUTED":
        ce = parse_bigint(ev["counterexample"] or "")
        if ce < lo or ce > hi:
            raise Invalid("BoundedForall counterexample outside range")
        if eval_bool(expr, {var: Fraction(ce)}):
            raise Invalid("BoundedForall counterexample actually satisfies expr")
        return
    for x in range(lo, hi + 1):
        if not eval_bool(expr, {var: Fraction(x)}):
            raise Invalid("BoundedForall falsified at %s=%d" % (var, x))


def _reject_v2(o, depth):
    if depth > MAX_PROOF_DEPTH:
        raise Invalid("proof nesting depth exceeds limit")
    if o.rule in V2_RULES:
        raise Invalid("[%s] v2 rule %r is not allowed in cert/v1 certificate" % (o.id, o.rule))
    for s in o.subs:
        _reject_v2(s, depth + 1)


_HEX64 = re.compile(r"^[0-9a-f]{64}$")


def verify_cert_data(c):
    """Full cert check. Returns set of unsupported rule names (empty set == fully verified)."""
    if c.schema not in ("cert/v1", "cert/v2"):
        raise Invalid("unsupported schema %r (expected cert/v1 or cert/v2)" % c.schema)
    if c.lang != "noether":
        raise Invalid("unsupported lang %r" % c.lang)
    if c.overall_status not in STATUS_RANK:
        raise Invalid("invalid overall_status %r" % c.overall_status)
    if c.source_sha256 != "" and not _HEX64.match(c.source_sha256):
        raise Invalid("invalid source_sha256")
    if c.digest == "":
        raise Invalid("E_CERT_TAMPERED: missing kernel_digest_sha256")
    want = compute_digest(c)
    if want != c.digest:
        raise Invalid("E_CERT_TAMPERED: digest mismatch: expected %s, got %s" % (want, c.digest))
    if c.schema == "cert/v1":
        for o in c.obligations:
            _reject_v2(o, 0)
    seen = set()
    unsupported = set()
    for o in c.obligations:
        if o.id != "":
            if o.id in seen:
                raise Invalid("duplicate obligation id %r" % o.id)
            seen.add(o.id)
    failure = None
    for o in c.obligations:
        try:
            verify_obligation(o, 0, unsupported)
        except Unsupported:
            raise
        except Invalid as e:
            failure = failure or e
    if failure:
        raise failure
    exp = overall_status(c.obligations)
    if c.overall_status != exp:
        raise Invalid("E_CERT_PROMOTION_FORBIDDEN: overall_status %r does not match honest combined status %r" % (c.overall_status, exp))
    return unsupported


def verify_cert_bytes(data):
    if data.strip(b" \t\r\n") == b"":
        raise Invalid("empty certificate JSON")
    tree = parse_json(data)
    check_strict_tree(tree)
    if tree is not None and not isinstance(tree, JObj):
        raise Invalid("invalid cert JSON: expected object")
    c = extract_cert(tree, True)
    return c, verify_cert_data(c)


def verify_pkg_bytes(data, artifact=None):
    tree = parse_json(data)
    if tree is not None and not isinstance(tree, JObj):
        raise Invalid("pkgcert: invalid JSON: expected object")
    f = _fields(tree, {"schema", "name", "source", "source_sha256", "artifact_sha256", "overall_status", "cert"},
                False, "pkg")
    schema = _t_str(f.get("schema"), "schema")
    name = _t_str(f.get("name"), "name")  # type check only
    source = _t_str(f.get("source"), "source")
    source_sha = _t_str(f.get("source_sha256"), "source_sha256")
    art_sha = _t_str(f.get("artifact_sha256"), "artifact_sha256")
    pkg_status = _t_str(f.get("overall_status"), "overall_status")
    cert_node = f.get("cert")
    # Type-check the embedded cert first (a Go Unmarshal type error fails the whole read).
    cert = extract_cert(cert_node, False, "cert") if cert_node is not None else None
    if schema != "noether.pkg/v1":
        raise Invalid("pkgcert: unsupported schema %r" % schema)
    got = hashlib.sha256(source.encode("utf-8")).hexdigest()
    if got != source_sha:
        raise Invalid("pkgcert: source SHA-256 mismatch (got %s, want %s)" % (got, source_sha))
    if cert is None:
        raise Invalid("pkgcert: missing embedded certificate")
    try:
        unsupported = verify_cert_data(cert)
    except Invalid as e:
        raise Invalid("pkgcert: embedded certificate invalid: %s" % e)
    if pkg_status != cert.overall_status:
        raise Invalid("pkgcert: overall_status %r disagrees with cert %r" % (pkg_status, cert.overall_status))
    notes = []
    if artifact is not None:
        if art_sha == "":
            raise Invalid("pkgcert: package carries no artifact_sha256 to check the artifact against")
        if hashlib.sha256(artifact).hexdigest() != art_sha:
            raise Invalid("pkgcert: artifact SHA-256 mismatch")
        notes.append("artifact_sha256 verified")
    elif art_sha:
        notes.append("artifact_sha256 present but no --artifact given (not checked)")
    return cert, unsupported, notes



# =======================================================================================
# Extended rules (independent re-implementation from the certificate formats).
# Every handler below either (a) semantically checks the obligation and raises Invalid on
# any failure, or (b) raises Unsupported (abstain).  Nothing returns "ok" without a check.
# Rules / modes that are NOT implemented are listed in FULLY_UNSUPPORTED or raise Unsupported
# with a reason; the reasons are exposed in --json output as "unsupported_reasons".
# =======================================================================================
UNSUPPORTED_REASONS = {}

FULLY_UNSUPPORTED = {}


def _t_uint(bits):
    hi = (1 << bits) - 1

    def f(v, path):
        if v is None:
            return 0
        if isinstance(v, JNum) and INT_RE.match(v):
            n = int(v)
            if 0 <= n <= hi:
                return n
        raise Invalid("%s: expected uint%d" % (path, bits))
    return f


def _t_arr(n, elem):
    """Go fixed-size array [n]T: extra JSON elements are skipped, missing ones are zero values."""
    def f(v, path):
        if v is None:
            return [elem(None, path) for _ in range(n)]
        if not isinstance(v, list):
            raise Invalid("%s: expected array" % path)
        out = [elem(x, "%s[%d]" % (path, i)) for i, x in enumerate(v[:n])]
        while len(out) < n:
            out.append(elem(None, path))
        return out
    return f


def _t_ptr(inner):
    def f(v, path):
        return None if v is None else inner(v, path)
    return f


_PAIR = _t_arr(2, _t_str)
_STRMAT = _t_list(_t_list(_t_str))
_LU = _t_struct({"p": _t_list(_t_int(64)), "l": _STRMAT, "u": _STRMAT})
_CIV = _t_struct({"re": _PAIR, "im": _PAIR})


def _t_pratt(v, path):
    if v is None:
        return None
    return _t_struct({"n": _t_str, "g": _t_str, "factors": _t_list(_t_struct({"p": _t_str, "cert": _t_pratt}))})(v, path)


def _t_pock(v, path):
    if v is None:
        return None
    return _t_struct({"n": _t_str, "a": _t_str, "factors": _t_list(_t_struct(
        {"p": _t_str, "exp": _t_int(64), "a": _t_str, "cert": _t_pratt}))})(v, path)


EVIDENCE_SCHEMAS.update({
    "IntervalBound": _t_struct({"expr": _t_str, "vars": _t_list(_t_str),
                                "boxes": _t_list(_t_struct({"bounds": _t_map(_PAIR)})),
                                "op": _t_str, "witness": _t_map(_t_str), "prec": _t_uint(64)}),
    "Induction1D": _t_struct({"base_goal": _t_str, "step_goal": _t_str}),
    "PrimeCert": _t_struct({"n": _t_str, "kind": _t_str, "status": _t_str, "cert": _t_raw}),
    "SOS": _t_struct({"poly": _t_str, "lower_bound": _t_str,
                      "terms": _t_list(_t_struct({"coeff": _t_str, "poly": _t_str})), "vars": _t_list(_t_str)}),
    "BuckinghamPi": _t_struct({"names": _t_list(_t_str), "dims": _t_list(_t_str), "vectors": _STRMAT}),
    "CollatzSieve": _t_struct({"k": _t_int(64), "total": _t_int(64), "rules": _t_list(_t_struct(
        {"residue": _t_str, "steps": _t_int(64), "a": _t_str, "b": _t_str}))}),
    "CollatzRange": _t_struct({"lo": _t_str, "hi": _t_str, "limit": _t_int(64), "max_steps": _t_int(64),
                               "max_step_n": _t_str, "max_peak": _t_str, "max_peak_n": _t_str}),
    "GrobnerIdeal": _t_struct({"target": _t_str, "gens": _t_list(_t_str), "cofactors": _t_list(_t_str),
                               "vars": _t_list(_t_str)}),
    "Nullstellensatz": _t_struct({"gens": _t_list(_t_str), "cofactors": _t_list(_t_str), "vars": _t_list(_t_str)}),
    "SmtModel": _t_struct({"num_vars": _t_int(64), "clauses": CLAUSES,
                           "atoms": _t_list(_t_struct({"var": _t_int(64), "kind": _t_str, "expr": _t_str})),
                           "model": _t_list(_t_bool), "rat_env": _t_map(_t_str), "int_vars": _t_list(_t_str),
                           "euf_classes": _t_list(_t_list(_t_str))}),
    "MatCert": _t_struct({"op": _t_str, "a": _STRMAT, "b": _STRMAT, "rhs": _t_list(_t_str), "x": _t_list(_t_str),
                          "n": _STRMAT, "pivots": _t_list(_t_int(64)), "det": _t_str, "lu": _t_ptr(_LU),
                          "e": _STRMAT, "e_inv": _STRMAT, "r": _STRMAT, "coeffs": _t_list(_t_str),
                          "char_evals": _t_list(_t_struct({"lambda": _t_str, "value": _t_str, "lu": _LU})),
                          "a_iv": _t_list(_t_list(_PAIR)), "b_iv": _t_list(_PAIR), "x_box": _t_list(_PAIR),
                          "r_approx": _STRMAT, "prec": _t_uint(64)}),
    "QuantumCert": _t_struct({"kind": _t_str, "mode": _t_str,
                              "a": _t_list(_t_list(_PAIR)), "b": _t_list(_t_list(_PAIR)),
                              "c": _t_list(_t_list(_PAIR)), "psi": _t_list(_PAIR),
                              "a_iv": _t_list(_t_list(_CIV)), "b_iv": _t_list(_t_list(_CIV)),
                              "c_iv": _t_list(_t_list(_CIV)), "psi_iv": _t_list(_CIV),
                              "tol": _t_float, "prec": _t_uint(64)}),
    "PdeMonitor": _t_struct({"scheme": _t_str, "cfl": _t_float, "cfl_limit": _t_float, "max_div": _t_float,
                             "energy_ratio": _t_float, "norm_err": _t_float, "tol": _t_float}),
    "BmcCert": _t_struct({"mode": _t_str, "k": _t_int(64), "init": _t_str, "trans": _t_str, "safe": _t_str,
                          "trace": _t_list(_t_struct({"step": _t_int(64), "state": _t_map(_t_str)}))}),
    "SynthCert": _t_struct({"spec": _t_str, "candidate": _t_str, "mode": _t_str, "result_var": _t_str,
                            "inputs": _t_list(_t_map(_t_str))}),
    "SmtUnsat": _t_struct({"num_vars": _t_int(64), "clauses": CLAUSES,
                           "atoms": _t_list(_t_struct({"var": _t_int(64), "kind": _t_str, "expr": _t_str})),
                           "int_vars": _t_list(_t_str),
                           "lemmas": _t_list(_t_raw),
                           "trace": CLAUSES}),
    "OdeEnclosure": _t_struct({"t_var": _t_str, "vars": _t_list(_t_str), "rhs": _t_list(_t_str),
                               "steps": _t_list(_t_struct({
                                   "t0": _PAIR, "t1": _PAIR,
                                   "y_in": _t_list(_PAIR), "y_hull": _t_list(_PAIR), "y_out": _t_list(_PAIR),
                                   "order": _t_int(64),
                               })),
                               "prec": _t_uint(64)}),
    "LoopInvariant": _t_struct({"pre": _t_str, "cond": _t_str, "trans": _t_str, "inv": _t_str,
                                "post": _t_str, "variant": _t_str,
                                "base_id": _t_str, "step_id": _t_str, "post_id": _t_str, "term_id": _t_str}),
})


def _collect_vars(e, out):
    t = e[0]
    if t == "var":
        out.add(e[1])
    elif t in ("neg", "not"):
        _collect_vars(e[1], out)
    elif t == "bin":
        _collect_vars(e[2], out)
        _collect_vars(e[3], out)
    elif t == "call":
        for a in e[2]:
            _collect_vars(a, out)
    return out


def _has_call(e):
    t = e[0]
    if t == "call":
        return True
    if t in ("neg", "not"):
        return _has_call(e[1])
    if t == "bin":
        return _has_call(e[2]) or _has_call(e[3])
    return False


def to_poly(e):
    """Polynomial over Q (denominator must be a non-zero constant), as the kernel's exprToPoly."""
    num, den = to_ratfunc(e)
    c = p_is_const(den)
    if c is None or c == 0:
        raise Invalid("expression is not a polynomial (non-constant denominator)")
    if c == 1:
        return num
    return p_mul(num, p_const(1 / c))


def _p_sub(p, q):
    return p_add(p, p_neg(q))


def _go_ws_norm(s):
    return "".join(s.split())


# ---------------------------------------------------------------------------------------
# Induction1D
# ---------------------------------------------------------------------------------------
def _is_ident_char(c):
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or ("0" <= c <= "9") or c == "_"


def _subst_ident(src, name, repl):
    out, i, n = [], 0, len(src)
    while i < n:
        if _is_ident_char(src[i]):
            j = i
            while j < n and _is_ident_char(src[j]):
                j += 1
            out.append(repl if src[i:j] == name else src[i:j])
            i = j
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def _norm_nospace(s):
    return "".join(ch for ch in s if ch not in " \t\n\r")


def _split_top_implies(s):
    depth = 0
    for i in range(len(s) - 1):
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "=" and depth == 0 and s[i + 1] == ">":
            return s[:i].strip(GO_WS), s[i + 2:].strip(GO_WS)
    return None


def _infer_step_var(body, ind_var, hyp):
    nb, nh = _norm_nospace(body), _norm_nospace(hyp)
    i, n = 0, len(nb)
    while i < n:
        if _is_ident_char(nb[i]):
            start = i
            while i < n and _is_ident_char(nb[i]):
                i += 1
            if nb[start:i] == ind_var:
                if start <= len(nh) and nb[:start] == nh[:start]:
                    j = start
                    while j < len(nh) and _is_ident_char(nh[j]):
                        j += 1
                    if j > start:
                        return nh[start:j]
                return ind_var
            continue
        i += 1
    return ind_var


def _match_induction_goals(goal, base_goal, step_goal):
    g = goal.strip(GO_WS)
    if not g.lower().startswith("forall "):
        raise Invalid("Induction1D goal must start with 'forall <var>:'")
    colon = g.find(":")
    if colon < 0:
        raise Invalid("Induction1D goal missing ':'")
    header = g[len("forall "):colon].strip(GO_WS)
    body = g[colon + 1:].strip(GO_WS)
    if header == "" or body == "":
        raise Invalid("Induction1D goal has empty quantifier or body")
    j = 0
    while j < len(header) and _is_ident_char(header[j]):
        j += 1
    ind_var = header[:j]
    if ind_var == "":
        raise Invalid("Induction1D goal missing induction variable")
    base_val = "0"
    rest = header[j:].strip(GO_WS)
    if rest.startswith(">="):
        v = rest[2:].strip(GO_WS)
        try:
            parse_bigint(v)
        except Invalid:
            raise Invalid("Induction1D goal has non-integer base bound %r" % v)
        base_val = v
    if _norm_nospace(base_goal) != _norm_nospace(_subst_ident(body, ind_var, base_val)):
        raise Invalid("Induction1D base_goal does not match body[%s:=%s]" % (ind_var, base_val))
    imp = _split_top_implies(step_goal)
    if imp is None or imp[0] == "" or imp[1] == "":
        raise Invalid("Induction1D step_goal must be of the form P(k) => P(k+1)")
    hyp, concl = imp
    sv = _infer_step_var(body, ind_var, hyp)
    if _norm_nospace(hyp) != _norm_nospace(_subst_ident(body, ind_var, sv)):
        raise Invalid("Induction1D step_goal hypothesis does not match body[%s:=%s]" % (ind_var, sv))
    c1 = _norm_nospace(_subst_ident(body, ind_var, sv + "+1"))
    c2 = _norm_nospace(_subst_ident(body, ind_var, "(" + sv + "+1)"))
    nc = _norm_nospace(concl)
    if nc != c1 and nc != c2:
        raise Invalid("Induction1D step_goal conclusion does not match body[%s:=%s+1]" % (ind_var, sv))


def verify_induction1d(o, depth, unsupported):
    _need_status(o, ("PROVED",), "Induction1D")
    ev = decode_evidence(o)
    bg, sg = (ev["base_goal"] or "").strip(GO_WS), (ev["step_goal"] or "").strip(GO_WS)
    if bg == "" or sg == "":
        raise Invalid("Induction1D requires non-empty base_goal and step_goal")
    if len(o.subs) != 2:
        raise Invalid("Induction1D requires exactly 2 sub-proofs (base and step)")
    base, step = o.subs
    if base.status != "PROVED" or step.status != "PROVED":
        raise Invalid("Induction1D premises must be PROVED")
    if base.goal.strip(GO_WS) == "" or base.goal.strip(GO_WS) != bg:
        raise Invalid("Induction1D base sub-proof goal mismatch")
    if step.goal.strip(GO_WS) == "" or step.goal.strip(GO_WS) != sg:
        raise Invalid("Induction1D step sub-proof goal mismatch")
    _match_induction_goals(o.goal, bg, sg)
    for sp in (base, step):
        if sp.rule == "PolyEq":
            if depth + 1 > MAX_PROOF_DEPTH:
                raise Invalid("proof nesting depth exceeds limit")
            if sp.status not in STATUS_RANK:
                raise Invalid("invalid status")
            if sp.has_evidence and sp.evidence is not None:
                check_strict_tree(sp.evidence)
            _need_status(sp, ("PROVED", "REFUTED"), "PolyEq")
            verify_polyeq(sp, allow_ind_goal=True)
        else:
            verify_obligation(sp, depth + 1, unsupported)


# ---------------------------------------------------------------------------------------
# PrimeCert (own Miller-Rabin / BPSW / Pratt / Pocklington)
# ---------------------------------------------------------------------------------------
DET_MR_BOUND = 3317044064679887385961981
DET_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def _sprp(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def is_prime_det_mr(n):
    if n < 2 or n >= DET_MR_BOUND:
        return False
    for a in DET_MR_BASES:
        if n == a:
            return True
        if n % a == 0:
            return False
    return all(_sprp(n, a) for a in DET_MR_BASES)


def _jacobi(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def _strong_lucas(n):
    """Strong Lucas probable-prime test with Selfridge's method A parameters (n odd, not a square)."""
    D = 5
    while True:
        j = _jacobi(D, n)
        if j == -1:
            break
        if j == 0 and abs(D) != n:
            return False
        D = -D - 2 if D > 0 else -D + 2
        if abs(D) > 1000000:
            return None
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    inv2 = (n + 1) // 2

    def half(x):
        return (x * inv2) % n
    U, V, Qk = 1, P % n, Q % n
    for bit in bin(d)[3:]:
        U, V = (U * V) % n, (V * V - 2 * Qk) % n
        Qk = (Qk * Qk) % n
        if bit == "1":
            U, V = half(P * U + V), half(D * U + P * V)
            Qk = (Qk * Q) % n
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = (Qk * Qk) % n
        if V == 0:
            return True
    return False


def py_is_composite(n):
    """True iff n is definitely composite (or < 2). Never claims primality."""
    if n < 2:
        return True
    for p in DET_MR_BASES:
        if n == p:
            return False
        if n % p == 0:
            return True
    if n < DET_MR_BOUND:
        return not all(_sprp(n, a) for a in DET_MR_BASES)
    if not _sprp(n, 2):
        return True
    r = math.isqrt(n)
    if r * r == n:
        return True
    res = _strong_lucas(n)
    return res is False


def _verify_pratt(pc, depth):
    if depth > 128:
        raise Invalid("Pratt certificate depth limit exceeded")
    if pc is None:
        raise Invalid("nil Pratt certificate")
    n = parse_bigint(pc["n"] or "")
    if n < 2:
        raise Invalid("Pratt n < 2")
    if n == 2:
        return
    if n % 2 == 0:
        raise Invalid("Pratt n is even")
    g = parse_bigint(pc["g"] or "")
    if g <= 1 or g >= n:
        raise Invalid("Pratt witness out of range")
    nm1 = n - 1
    if pow(g, nm1, n) != 1:
        raise Invalid("Pratt Fermat check failed")
    facs = pc["factors"] or []
    if not facs:
        raise Invalid("Pratt cert has no factors of n-1")
    rem, seen = nm1, set()
    for f in facs:
        p = parse_bigint(f["p"] or "")
        if p < 2:
            raise Invalid("Pratt factor < 2")
        if p in seen:
            raise Invalid("Pratt duplicate factor")
        seen.add(p)
        if rem % p != 0:
            raise Invalid("Pratt factor does not divide n-1")
        if f["cert"] is not None:
            try:
                cn = parse_bigint(f["cert"]["n"] or "")
            except Invalid:
                raise Invalid("Pratt sub-cert n mismatch")
            if cn != p:
                raise Invalid("Pratt sub-cert n mismatch")
            _verify_pratt(f["cert"], depth + 1)
        elif not is_prime_det_mr(p):
            raise Invalid("Pratt factor lacks primality certificate")
        if pow(g, nm1 // p, n) == 1:
            raise Invalid("Pratt order check failed")
        while rem % p == 0:
            rem //= p
    if rem != 1:
        raise Invalid("Pratt factors incomplete for n-1")


def _verify_pocklington(pc, depth):
    if depth > 128:
        raise Invalid("Pocklington certificate depth limit exceeded")
    n = parse_bigint(pc["n"] or "")
    if n < 2:
        raise Invalid("Pocklington n < 2")
    if n == 2:
        return
    if n % 2 == 0:
        raise Invalid("Pocklington n is even")
    nm1 = n - 1
    F, seen = 1, set()
    for f in pc["factors"] or []:
        p = parse_bigint(f["p"] or "")
        e = f["exp"] or 0
        if p < 2 or e < 1:
            raise Invalid("invalid Pocklington factor")
        if e > nm1.bit_length():
            raise Invalid("Pocklington factor exponent exceeds n-1")
        if p in seen:
            raise Invalid("Pocklington duplicate factor")
        seen.add(p)
        if f["cert"] is not None:
            try:
                cn = parse_bigint(f["cert"]["n"] or "")
            except Invalid:
                raise Invalid("Pocklington sub-cert n mismatch")
            if cn != p:
                raise Invalid("Pocklington sub-cert n mismatch")
            _verify_pratt(f["cert"], depth + 1)
        elif not is_prime_det_mr(p):
            raise Invalid("Pocklington factor lacks primality certificate")
        a = parse_bigint((f["a"] or "") or (pc["a"] or ""))
        if a <= 1 or a >= n:
            raise Invalid("Pocklington base out of range")
        if pow(a, nm1, n) != 1:
            raise Invalid("Pocklington Fermat check failed")
        t = pow(a, nm1 // p, n) - 1
        if math.gcd(t, n) != 1:
            raise Invalid("Pocklington gcd check failed")
        F *= p ** e
    if nm1 % F != 0:
        raise Invalid("Pocklington F does not divide n-1")
    if F * F <= n:
        raise Invalid("Pocklington bound failed: F^2 <= n")


def verify_primecert(o, depth, unsupported):
    ev = decode_evidence(o)
    n = parse_bigint(ev["n"] or "")
    kind = (ev["kind"] or "").strip(GO_WS).lower()
    pst = (ev["status"] or "").strip(GO_WS)
    cert = ev["cert"]
    if kind == "bpsw" or pst == "PROBABILISTIC_PRIME":
        if o.status in ("PROVED", "CERTIFIED"):
            raise Invalid("probabilistic primality cannot be promoted to %s" % o.status)
        if o.status not in ("UNKNOWN", "CHECKED"):
            raise Invalid("probabilistic primality must be UNKNOWN or CHECKED")
        if py_is_composite(n):
            raise Invalid("PrimeCert BPSW rejected composite n")
        return
    if kind == "composite" or pst == "COMPOSITE":
        if o.status != "REFUTED":
            raise Invalid("composite PrimeCert requires status REFUTED")
        if not isinstance(cert, JObj):
            raise Invalid("PrimeCert composite witness: expected object")
        cc = _t_struct({"factor": _t_str})(cert, "cert")
        f = parse_bigint(cc["factor"] or "")
        if f <= 1 or f >= n or n % f != 0:
            raise Invalid("PrimeCert factor is not a non-trivial factor of n")
        return
    if o.status != "PROVED":
        raise Invalid("PrimeCert %s requires status PROVED" % kind)
    if pst != "PROVED_PRIME":
        raise Invalid("PrimeCert status field must be PROVED_PRIME")
    if kind == "det_mr":
        if n >= DET_MR_BOUND:
            raise Invalid("det_mr is only deterministic below the Sorenson-Webster bound")
        if not is_prime_det_mr(n):
            raise Invalid("det_mr rejected composite n")
        return
    if kind in ("pratt", "pocklington"):
        if cert is None:
            raise Invalid("%s PrimeCert requires cert payload" % kind)
        if kind == "pratt":
            pc = _t_pratt(cert, "cert")
            if pc is None:
                raise Invalid("Pratt cert is null")
            if parse_bigint(pc["n"] or "") != n:
                raise Invalid("Pratt cert n does not match obligation n")
            _verify_pratt(pc, 0)
        else:
            pc = _t_pock(cert, "cert")
            if pc is None:
                raise Invalid("Pocklington cert is null")
            if parse_bigint(pc["n"] or "") != n:
                raise Invalid("Pocklington cert n does not match obligation n")
            _verify_pocklington(pc, 0)
        return
    raise Invalid("unknown PrimeCert kind %r" % ev["kind"])


# ---------------------------------------------------------------------------------------
# SOS / BuckinghamPi / Collatz*
# ---------------------------------------------------------------------------------------
def verify_sos(o, depth, unsupported):
    _need_status(o, ("PROVED",), "SOS")
    ev = decode_evidence(o)
    pe = parse_expr(ev["poly"] or "")
    p = to_poly(pe)
    lb = parse_rat(ev["lower_bound"] or "")
    allowed = set(ev["vars"] or [])

    def chk(e):
        if allowed and not (_collect_vars(e, set()) <= allowed):
            raise Invalid("SOS: undeclared variable")
    chk(pe)
    acc = {}
    for t in ev["terms"] or []:
        c = parse_rat(t["coeff"] or "")
        if c < 0:
            raise Invalid("SOS term has negative coefficient")
        qe = parse_expr(t["poly"] or "")
        chk(qe)
        q = to_poly(qe)
        acc = p_add(acc, p_mul(p_const(c), p_mul(q, q)))
    if _p_sub(_p_sub(p, p_const(lb)), acc):
        raise Invalid("SOS identity failed: poly - lower_bound - sum(c_i * q_i^2) != 0")


def _eval_dim(e, scale, out):
    t = e[0]
    if t == "num":
        if e[1] != 1:
            raise Invalid("dimension base constant must be 1")
        return
    if t == "var":
        cur = out.get(e[1], Fraction(0)) + scale
        if cur == 0:
            out.pop(e[1], None)
        else:
            out[e[1]] = cur
        return
    if t == "bin":
        op = e[1]
        if op == "*":
            _eval_dim(e[2], scale, out)
            _eval_dim(e[3], scale, out)
            return
        if op == "/":
            _eval_dim(e[2], scale, out)
            _eval_dim(e[3], -scale, out)
            return
        if op == "^":
            _eval_dim(e[2], scale * eval_rat(e[3], {}), out)
            return
        raise Invalid("unsupported dimension operator %r" % op)
    raise Invalid("unsupported dimension expression node")


def _parse_dim_vec(s):
    s = s.strip(GO_WS)
    if s == "":
        raise Invalid("empty dimension string")
    has_open, has_close = s.startswith("["), s.endswith("]")
    if has_open != has_close:
        raise Invalid("unmatched bracket in dimension string")
    if has_open or "," in s:
        trim = s[1:-1].strip(GO_WS) if has_open else s
        if "[" in trim or "]" in trim:
            raise Invalid("unexpected bracket in dimension tuple")
        if trim == "":
            raise Invalid("empty dimension tuple")
        parts = trim.split(",")
        out = {}
        for i, p in enumerate(parts):
            r = parse_rat(p)
            if r != 0:
                out["#%d" % i] = r
        return out, True, len(parts)
    if "[" in s or "]" in s:
        raise Invalid("unexpected bracket in dimension expression")
    out = {}
    _eval_dim(parse_expr(s), Fraction(1), out)
    return out, False, 0


def verify_buckingham(o, depth, unsupported):
    _need_status(o, ("PROVED",), "BuckinghamPi")
    ev = decode_evidence(o)
    names, dims, vectors = ev["names"] or [], ev["dims"] or [], ev["vectors"] or []
    n = len(names)
    if n == 0 or len(dims) != n:
        raise Invalid("BuckinghamPi names/dims mismatch")
    if not vectors:
        raise Invalid("BuckinghamPi requires at least one nullspace vector")
    seen, dvs, keys = set(), [], set()
    ref_tuple = ref_len = None
    for j in range(n):
        nm = names[j].strip(GO_WS)
        if nm == "":
            raise Invalid("BuckinghamPi empty variable name")
        if nm in seen:
            raise Invalid("BuckinghamPi duplicate variable name")
        seen.add(nm)
        dv, is_tuple, tlen = _parse_dim_vec(dims[j])
        if j == 0:
            ref_tuple, ref_len = is_tuple, tlen
        else:
            if is_tuple != ref_tuple:
                raise Invalid("BuckinghamPi cannot mix named dimension expressions and exponent tuples")
            if is_tuple and tlen != ref_len:
                raise Invalid("BuckinghamPi tuple length mismatch")
        dvs.append(dv)
        keys |= set(dv)
    for g, vec in enumerate(vectors):
        if len(vec) != n:
            raise Invalid("BuckinghamPi vector length mismatch")
        exps = [parse_rat(x) for x in vec]
        if all(x == 0 for x in exps):
            raise Invalid("BuckinghamPi vector is identically zero")
        for dk in keys:
            acc = Fraction(0)
            for j in range(n):
                if dk in dvs[j] and exps[j] != 0:
                    acc += dvs[j][dk] * exps[j]
            if acc != 0:
                raise Invalid("BuckinghamPi vector %d is not dimensionless on %s" % (g, dk))


def _collatz_rule_ok(k, residue, steps, a_claim, b_claim):
    if k < 1 or k > 20:
        raise Invalid("collatz rule k out of range")
    if steps < 1:
        raise Invalid("collatz rule steps must be >= 1")
    mod = 1 << k
    if residue < 0 or residue >= mod:
        raise Invalid("collatz residue out of range")
    a, b = mod, residue
    for _ in range(steps):
        if a % 2 != 0:
            raise Invalid("collatz parity becomes ambiguous")
        if b % 2 == 0:
            a //= 2
            b //= 2
        else:
            a *= 3
            b = 3 * b + 1
    if a != a_claim or b != b_claim:
        raise Invalid("collatz rule simulation mismatch")
    if a >= mod:
        raise Invalid("collatz rule does not contract")
    if residue >= 2:
        if not b < residue:
            raise Invalid("collatz rule does not contract")
    elif not (a + b < mod + residue):
        raise Invalid("collatz rule does not contract")


def verify_collatz_sieve(o, depth, unsupported):
    _need_status(o, ("BOUNDED",), "CollatzSieve")
    ev = decode_evidence(o)
    k = ev["k"] or 0
    if k < 1 or k > 20:
        raise Invalid("CollatzSieve k out of range [1, 20]")
    if (ev["total"] or 0) != (1 << k):
        raise Invalid("CollatzSieve total != 2^k")
    rules = ev["rules"] or []
    if not rules:
        raise Invalid("CollatzSieve requires at least one rule")
    seen = set()
    for r in rules:
        res, a, b = parse_bigint(r["residue"] or ""), parse_bigint(r["a"] or ""), parse_bigint(r["b"] or "")
        if res in seen:
            raise Invalid("CollatzSieve duplicate residue")
        seen.add(res)
        _collatz_rule_ok(k, res, r["steps"] or 0, a, b)


def _collatz_range_stats(lo, hi):
    steps_c, peak_c = {}, {}
    best_s, best_sn, best_p, best_pn = -1, lo, 0, lo
    for n in range(lo, hi + 1):
        cur, s, pk = n, 0, n
        while cur != 1 and not (lo <= cur < n):
            if cur & 1:
                cur = 3 * cur + 1
                if cur > pk:
                    pk = cur
            else:
                cur >>= 1
            s += 1
        if cur == 1:
            tot, peak = s, pk
        else:
            tot, peak = s + steps_c[cur], max(pk, peak_c[cur])
        steps_c[n], peak_c[n] = tot, peak
        if tot > best_s:
            best_s, best_sn = tot, n
        if peak > best_p:
            best_p, best_pn = peak, n
    return best_s, best_sn, best_p, best_pn


def verify_collatz_range(o, depth, unsupported):
    _need_status(o, ("BOUNDED",), "CollatzRange")
    ev = decode_evidence(o)
    lo, hi = parse_bigint(ev["lo"] or ""), parse_bigint(ev["hi"] or "")
    if lo <= 0 or hi < lo:
        raise Invalid("CollatzRange requires 1 <= lo <= hi")
    lim = ev["limit"] or 0
    if lim <= 0 or lim > 1_000_000:
        raise Invalid("CollatzRange limit out of range")
    if hi - lo + 1 > lim:
        raise Invalid("CollatzRange count exceeds limit")
    msn, mp, mpn = parse_bigint(ev["max_step_n"] or ""), parse_bigint(ev["max_peak"] or ""), parse_bigint(ev["max_peak_n"] or "")
    s, sn, p, pn = _collatz_range_stats(lo, hi)
    if s != (ev["max_steps"] or 0) or sn != msn or p != mp or pn != mpn:
        raise Invalid("CollatzRange mismatch with re-execution")

# ---------------------------------------------------------------------------------------
# Exact rational interval arithmetic (a tighter, exact superset-free analogue of the kernel's
# outward-rounded intervals). Transcendental functions are not implemented -> Unsupported.
# ---------------------------------------------------------------------------------------
def _iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def _iv_neg(a):
    return (-a[1], -a[0])


def _iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def _iv_div(a, b):
    if b[0] <= 0 <= b[1]:
        raise Invalid("interval division by interval containing zero")
    return _iv_mul(a, (1 / b[1], 1 / b[0]))


def _iv_pow(a, n):
    if n == 0:
        return (Fraction(1), Fraction(1))
    if abs(n) > 10_000:
        raise Unsupported("interval exponent too large for the exact checker")
    if n < 0:
        return _iv_div((Fraction(1), Fraction(1)), _iv_pow(a, -n))
    if n % 2 == 1 or a[0] >= 0:
        return (a[0] ** n, a[1] ** n)
    if a[1] <= 0:
        return (a[1] ** n, a[0] ** n)
    return (Fraction(0), max(a[0] ** n, a[1] ** n))


def _iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return _iv_neg(a)
    return (Fraction(0), max(-a[0], a[1]))


_SQRT_K = 160


def _sqrt_bounds(x):
    """(lo, hi) rational bounds with lo <= sqrt(x) <= hi; exact when x is a rational square."""
    if x == 0:
        return Fraction(0), Fraction(0)
    rn, rd = math.isqrt(x.numerator), math.isqrt(x.denominator)
    if rn * rn == x.numerator and rd * rd == x.denominator:
        r = Fraction(rn, rd)
        return r, r
    s = math.isqrt((x.numerator << (2 * _SQRT_K)) // x.denominator)
    return Fraction(s, 1 << _SQRT_K), Fraction(s + 1, 1 << _SQRT_K)


def _iv_sqrt(a):
    if a[0] < 0:
        raise Invalid("interval sqrt of negative value")
    return (_sqrt_bounds(a[0])[0], _sqrt_bounds(a[1])[1])


def iv_eval(e, env):
    t = e[0]
    if t == "num":
        return (e[1], e[1])
    if t == "var":
        if e[1] not in env:
            raise Invalid("unbound variable %r" % e[1])
        return env[e[1]]
    if t == "neg":
        return _iv_neg(iv_eval(e[1], env))
    if t == "bin":
        op = e[1]
        if op not in ("+", "-", "*", "/", "^"):
            raise Invalid("unsupported interval operator %r" % op)
        if op == "^":
            if e[3][0] == "num" and e[3][1].denominator == 1 and -(1 << 63) <= e[3][1].numerator < (1 << 63):
                return _iv_pow(iv_eval(e[2], env), e[3][1].numerator)
            raise Unsupported("non-integer-literal power needs interval exp/ln (transcendental)")
        a, b = iv_eval(e[2], env), iv_eval(e[3], env)
        return {"+": _iv_add, "-": _iv_sub, "*": _iv_mul, "/": _iv_div}[op](a, b)
    if t == "call":
        name, args = e[1], e[2]
        if name == "abs":
            if len(args) != 1:
                raise Invalid("abs expects 1 arg")
            return _iv_abs(iv_eval(args[0], env))
        if name == "sqrt":
            if len(args) != 1:
                raise Invalid("sqrt expects 1 arg")
            return _iv_sqrt(iv_eval(args[0], env))
        if name == "pow":
            if len(args) != 2:
                raise Invalid("pow expects 2 args")
            return iv_eval(("bin", "^", args[0], args[1]), env)
        if name in ("sin", "cos", "tan", "exp", "ln"):
            raise Unsupported("interval %s (transcendental) not implemented" % name)
        raise Invalid("unsupported interval function %r" % name)
    raise Invalid("unsupported interval expression")


_NEG_OP = {">=": "<", ">": "<=", "<=": ">", "<": ">=", "==": "!=", "!=": "=="}


def _iv_op_ok(iv, op):
    lo, hi = iv
    return {">=": lo >= 0, ">": lo > 0, "<=": hi <= 0, "<": hi < 0, "==": lo == 0 and hi == 0,
            "!=": lo > 0 or hi < 0}[op]


def _parse_goal_interval_1d(goal):
    i = goal.find(" on [")
    if i < 0:
        return None
    rest = goal[i + len(" on ["):]
    end = rest.find("]")
    if end < 0:
        return None
    parts = rest[:end].split(",")
    if len(parts) != 2:
        return None
    try:
        lo, hi = parse_rat(parts[0]), parse_rat(parts[1])
    except (Invalid, Unsupported):
        return None
    if lo > hi:
        return None
    return lo, hi


def _verify_cover(boxes):
    """Every point of the bounding hull must lie in some (closed) box."""
    if not boxes:
        raise Invalid("no interval boxes provided")
    d = len(boxes[0][0])
    if d == 0:
        raise Invalid("interval cover dimension must be > 0")
    if d == 1:
        iv = sorted((b[0][0], b[1][0]) for b in boxes)
        reach = iv[0][1]
        for lo, hi in iv[1:]:
            if lo > reach:
                raise Invalid("interval boxes do not form a gap-free cover")
            reach = max(reach, hi)
        return
    coords = []
    for j in range(d):
        cs = sorted({b[0][j] for b in boxes} | {b[1][j] for b in boxes})
        pts = []
        for i, c in enumerate(cs):
            pts.append(c)
            if i + 1 < len(cs):
                pts.append((c + cs[i + 1]) / 2)
        coords.append(pts)
    total = 1
    for pts in coords:
        total *= len(pts)
    if total * len(boxes) > 20_000_000:
        raise Unsupported("box cover too large for the exact grid checker")
    import itertools
    for p in itertools.product(*coords):
        if not any(all(b[0][j] <= p[j] <= b[1][j] for j in range(d)) for b in boxes):
            raise Invalid("interval boxes do not form a gap-free cover")


def verify_interval_bound(o, depth, unsupported):
    _need_status(o, ("CERTIFIED", "REFUTED"), "IntervalBound")
    ev = decode_evidence(o)
    prec = ev["prec"] or 128
    if prec < 53:
        raise Invalid("IntervalBound prec < 53")
    if prec > 4096:
        raise Invalid("IntervalBound prec exceeds limit")
    expr = parse_expr(ev["expr"] or "")
    op = (ev["op"] or "").strip(GO_WS)
    if op == "" and expr[0] == "bin" and expr[1] in _NEG_OP:
        op = expr[1]
        expr = ("bin", "-", expr[2], expr[3])
    if op not in _NEG_OP:
        raise Invalid("IntervalBound invalid op %r" % ev["op"])
    variables, boxes_ev, witness = ev["vars"] or [], ev["boxes"] or [], ev["witness"] or {}

    def box_bounds(bi, box):
        bd = box["bounds"] or {}
        los, his = [], []
        for vn in variables:
            if vn not in bd:
                raise Invalid("IntervalBound box %d missing bound for var %r" % (bi, vn))
            lo, hi = parse_rat(bd[vn][0]), parse_rat(bd[vn][1])
            if lo > hi:
                raise Invalid("IntervalBound box %d var %r has lo > hi" % (bi, vn))
            los.append(lo)
            his.append(hi)
        return los, his

    if o.status == "REFUTED":
        wr = {k: parse_rat(v) for k, v in witness.items()}
        if boxes_ev:
            if len(boxes_ev) > 10_000:
                raise Invalid("IntervalBound box count exceeds limit")
            in_any = False
            for bi, box in enumerate(boxes_ev):
                in_box = True
                los, his = box_bounds(bi, box)
                for vi, vn in enumerate(variables):
                    if vn not in wr:
                        raise Invalid("IntervalBound REFUTED witness missing var %r" % vn)
                    if wr[vn] < los[vi] or wr[vn] > his[vi]:
                        in_box = False
                if in_box:
                    in_any = True
            if not in_any:
                raise Invalid("IntervalBound REFUTED witness lies outside domain boxes")
        g = _parse_goal_interval_1d(o.goal)
        if g is not None:
            ev_vars = _collect_vars(expr, set())
            target = ""
            if len(ev_vars) == 1:
                target = next(iter(ev_vars))
            elif variables:
                target = variables[0]
            if target != "":
                if target not in wr:
                    raise Invalid("IntervalBound REFUTED witness missing var %r" % target)
                if wr[target] < g[0] or wr[target] > g[1]:
                    raise Invalid("IntervalBound REFUTED witness lies outside goal domain")
        iv = iv_eval(expr, {k: (v, v) for k, v in wr.items()})
        if not _iv_op_ok(iv, _NEG_OP[op]):
            raise Invalid("IntervalBound witness does not refute %s 0" % op)
        return
    if not boxes_ev:
        raise Invalid("IntervalBound CERTIFIED requires at least one box")
    if len(boxes_ev) > 10_000:
        raise Invalid("IntervalBound box count exceeds limit")
    rboxes = []
    for bi, box in enumerate(boxes_ev):
        los, his = box_bounds(bi, box)
        env = {vn: (los[i], his[i]) for i, vn in enumerate(variables)}
        rboxes.append((los, his))
        iv = iv_eval(expr, env)
        if not _iv_op_ok(iv, op):
            raise Invalid("IntervalBound box %d failed %s 0" % (bi, op))
    _verify_cover(rboxes)
    if len(variables) == 1:
        g = _parse_goal_interval_1d(o.goal)
        if g is not None:
            hl = min(b[0][0] for b in rboxes)
            hh = max(b[1][0] for b in rboxes)
            if hl > g[0] or hh < g[1]:
                raise Invalid("IntervalBound boxes do not cover goal domain")


# ---------------------------------------------------------------------------------------
# GrobnerIdeal / Nullstellensatz
# ---------------------------------------------------------------------------------------
def _polys_equal_str(a, b):
    if _go_ws_norm(a) == _go_ws_norm(b):
        return True
    try:
        return not _p_sub(to_poly(parse_expr(a)), to_poly(parse_expr(b)))
    except (Invalid, Unsupported):
        return False


def _ideal_combo(o, target_src, gens, cofs, variables):
    _need_status(o, ("PROVED",), o.rule)
    if not gens:
        raise Invalid("%s requires at least one generator" % o.rule)
    if len(cofs) != len(gens):
        raise Invalid("%s generator/cofactor count mismatch" % o.rule)
    allowed = set(variables)

    def chk(e, label):
        if allowed and not (_collect_vars(e, set()) <= allowed):
            raise Invalid("%s uses undeclared variable" % label)
    te = parse_expr(target_src)
    chk(te, "target")
    total = {}
    for i in range(len(gens)):
        ge = parse_expr(gens[i])
        chk(ge, "gen[%d]" % i)
        ce = parse_expr(cofs[i])
        chk(ce, "cofactor[%d]" % i)
        total = p_add(total, p_mul(to_poly(ce), to_poly(ge)))
    if _p_sub(to_poly(te), total):
        raise Invalid("%s identity failed: target - sum cofactors*gens != 0" % o.rule)


def _goal_binds_ideal(o, target_src, gens):
    goal = o.goal.strip(GO_WS)
    if goal == "":
        raise Invalid("%s requires non-empty goal" % o.rule)
    idx = goal.find("\u2208")
    if idx >= 0:
        lhs, rhs = goal[:idx].strip(GO_WS), goal[idx + 1:].strip(GO_WS)
    else:
        i2 = goal.lower().find(" in ")
        if i2 < 0:
            raise Invalid("%s goal does not match ideal membership form" % o.rule)
        lhs, rhs = goal[:i2].strip(GO_WS), goal[i2 + 4:].strip(GO_WS)
    if not _polys_equal_str(lhs, target_src):
        raise Invalid("%s goal target does not match evidence target" % o.rule)
    if rhs.startswith("\u27e8") and rhs.endswith("\u27e9"):
        inner = rhs[1:-1].strip(GO_WS)
    elif rhs.startswith("<") and rhs.endswith(">"):
        inner = rhs[1:-1].strip(GO_WS)
    else:
        raise Invalid("%s goal ideal must be delimited by <...>" % o.rule)
    if inner == "":
        raise Invalid("%s goal generator list is empty" % o.rule)
    parts = inner.split(",")
    if len(parts) != len(gens):
        raise Invalid("%s goal generator count mismatch" % o.rule)
    for i, p in enumerate(parts):
        if not _polys_equal_str(p.strip(GO_WS), gens[i]):
            raise Invalid("%s goal generator[%d] mismatch" % (o.rule, i))


def verify_grobner(o, depth, unsupported):
    ev = decode_evidence(o)
    if (ev["target"] or "").strip(GO_WS) == "":
        raise Invalid("GrobnerIdeal requires non-empty target")
    _ideal_combo(o, ev["target"], ev["gens"] or [], ev["cofactors"] or [], ev["vars"] or [])
    _goal_binds_ideal(o, ev["target"], ev["gens"] or [])


def verify_nullstellensatz(o, depth, unsupported):
    ev = decode_evidence(o)
    _ideal_combo(o, "1", ev["gens"] or [], ev["cofactors"] or [], ev["vars"] or [])
    _goal_binds_ideal(o, "1", ev["gens"] or [])


# ---------------------------------------------------------------------------------------
# SmtModel (subset: boolean/LRA/LIA/eq/neq atoms evaluated exactly; EUF congruence -> Unsupported)
# ---------------------------------------------------------------------------------------
def verify_smt_model(o, depth, unsupported):
    _need_status(o, ("PROVED", "REFUTED"), "SmtModel")
    ev = decode_evidence(o)
    nv, clauses, model = ev["num_vars"] or 0, ev["clauses"] or [], ev["model"] or []
    verify_model(nv, clauses, model)
    env = {k: parse_rat(v) for k, v in (ev["rat_env"] or {}).items()}
    int_vars = set()
    for iv in ev["int_vars"] or []:
        if iv not in env:
            raise Invalid("SmtModel int_var %r missing from rat_env" % iv)
        if env[iv].denominator != 1:
            raise Invalid("SmtModel int_var %r has non-integer value" % iv)
        int_vars.add(iv)
    if ev["euf_classes"]:
        raise Unsupported("EUF congruence-closure model classes not re-implemented")
    seen = set()
    for i, a in enumerate(ev["atoms"] or []):
        var, kind, expr = a["var"] or 0, a["kind"] or "", a["expr"] or ""
        if var < 0 or var >= nv:
            raise Invalid("SmtModel atom %d var out of range" % i)
        if var in seen:
            raise Invalid("SmtModel duplicate atom var %d" % var)
        seen.add(var)
        truth = model[var]
        if kind == "bool":
            continue
        if kind in ("lra", "lia"):
            e = parse_expr(expr)
            if kind == "lia" and not (_collect_vars(e, set()) <= int_vars):
                raise Invalid("SmtModel lia atom %d var missing from int_vars" % i)
            if eval_bool(e, env) != truth:
                raise Invalid("SmtModel atom %d evaluates differently from the model" % i)
        elif kind in ("eq", "neq"):
            if kind == "eq":
                sp = split_equality(expr)
                is_diseq = False
                if sp is None or sp[0] == "" or sp[1] == "":
                    raise Invalid("SmtModel eq atom must be 'lhs == rhs'")
            else:
                sp = split_disequality(expr)
                is_diseq = True
                if sp is None or sp[0] == "" or sp[1] == "":
                    sp = split_equality(expr)
                    is_diseq = False
                    if sp is None or sp[0] == "" or sp[1] == "":
                        raise Invalid("SmtModel neq atom must be 'lhs != rhs'")
            try:
                le, re_ = parse_expr(sp[0]), parse_expr(sp[1])
            except Invalid:
                raise Unsupported("EUF term atoms not re-implemented")
            if _has_call(le) or _has_call(re_):
                raise Unsupported("EUF/function-term atoms need congruence closure; not re-implemented")
            try:
                eq = eval_rat(le, env) == eval_rat(re_, env)
            except Invalid:
                raise Unsupported("non-evaluable eq atom needs EUF reasoning; not re-implemented")
            if (not eq if is_diseq else eq) != truth:
                raise Invalid("SmtModel eq atom %d evaluates differently from the model" % i)
        elif kind == "bv":
            raise Invalid("SmtModel bit-vector atoms cannot be evaluated via rational arithmetic")
        else:
            raise Invalid("SmtModel atom %d unknown kind %r" % (i, kind))


# ---------------------------------------------------------------------------------------
# MatCert
# ---------------------------------------------------------------------------------------
def _mat(raw, name):
    rows = len(raw)
    if rows == 0 or rows > 256:
        raise Invalid("%s row count out of range" % name)
    cols = len(raw[0])
    if cols == 0 or cols > 256:
        raise Invalid("%s col count out of range" % name)
    M = []
    for i in range(rows):
        if len(raw[i]) != cols:
            raise Invalid("%s row %d width mismatch" % (name, i))
        M.append([parse_rat(x) for x in raw[i]])
    return M, rows, cols


def _mmul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum((A[i][p] * B[p][j] for p in range(k) if A[i][p] != 0 and B[p][j] != 0), Fraction(0))
             for j in range(n)] for i in range(m)]


def _is_identity(M):
    n = len(M)
    return all(len(M[i]) == n and all(M[i][j] == (1 if i == j else 0) for j in range(n)) for i in range(n))


def _mdet(src):
    n = len(src)
    M = [r[:] for r in src]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    return det


def _mrank(src):
    M = [r[:] for r in src]
    m, n = len(M), len(M[0])
    rank = 0
    for c in range(n):
        if rank >= m:
            break
        piv = next((r for r in range(rank, m) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for r in range(rank + 1, m):
            if M[r][c] != 0:
                f = M[r][c] / M[rank][c]
                for k in range(c, n):
                    M[r][k] -= f * M[rank][k]
        rank += 1
    return rank


def _minv(src):
    n = len(src)
    aug = [src[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if piv is None:
            raise Invalid("singular matrix")
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [aug[r][k] - f * aug[c][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def _verify_lu(A, lu):
    if lu is None:
        raise Invalid("missing LU witness")
    n = len(A)
    if n == 0 or len(A[0]) != n:
        raise Invalid("LU requires square matrix")
    P = lu["p"] or []
    if len(P) != n:
        raise Invalid("LU permutation length mismatch")
    seen = [False] * n
    for p in P:
        if p < 0 or p >= n or seen[p]:
            raise Invalid("LU invalid permutation")
        seen[p] = True
    inv = sum(1 for i in range(n) for j in range(i + 1, n) if P[i] > P[j])
    L, lr, lc = _mat(lu["l"] or [], "L")
    U, ur, uc = _mat(lu["u"] or [], "U")
    if lr != n or lc != n or ur != n or uc != n:
        raise Invalid("LU factor dimension mismatch")
    for i in range(n):
        if L[i][i] != 1:
            raise Invalid("LU L diagonal != 1")
        for j in range(i + 1, n):
            if L[i][j] != 0:
                raise Invalid("LU L not lower triangular")
        for j in range(i):
            if U[i][j] != 0:
                raise Invalid("LU U not upper triangular")
    LU = _mmul(L, U)
    for i in range(n):
        for j in range(n):
            if LU[i][j] != A[P[i]][j]:
                raise Invalid("LU mismatch: L*U != P*A")
    det = Fraction(-1 if inv % 2 else 1)
    for i in range(n):
        det *= U[i][i]
    return det


def _mid(lo, hi):
    return (lo + hi) / 2


def _verify_krawczyk(o, ev):
    _need_status(o, ("CERTIFIED",), "MatCert krawczyk")
    prec = ev["prec"] or 256
    if prec < 53 or prec > 4096:
        raise Invalid("MatCert krawczyk prec out of range")
    AIv, BIv, XB = ev["a_iv"] or [], ev["b_iv"] or [], ev["x_box"] or []
    n = len(AIv)
    if n == 0 or n > 256 or len(BIv) != n or len(XB) != n:
        raise Invalid("MatCert krawczyk dimension mismatch")

    def piv(pair, label):
        lo, hi = parse_rat(pair[0]), parse_rat(pair[1])
        if lo > hi:
            raise Invalid("%s lo > hi" % label)
        return (lo, hi)
    A, Amid = [], []
    for i in range(n):
        if len(AIv[i]) != n:
            raise Invalid("MatCert krawczyk row width != n")
        row = [piv(AIv[i][j], "a_iv") for j in range(n)]
        A.append(row)
        Amid.append([_mid(*x) for x in row])
    B, X, xmid = [], [], []
    for i in range(n):
        B.append(piv(BIv[i], "b_iv"))
        xv = piv(XB[i], "x_box")
        X.append(xv)
        m = _mid(*xv)
        xmid.append((m, m))
    if ev["r_approx"]:
        R, _, _ = _mat(ev["r_approx"], "r_approx")
        if len(R) != n or len(R[0]) != n:
            raise Invalid("MatCert krawczyk invalid r_approx")
    else:
        R = _minv(Amid)
    zero = (Fraction(0), Fraction(0))

    def isum(items):
        acc = zero
        for x in items:
            acc = _iv_add(acc, x)
        return acc
    res = []
    for i in range(n):
        acc = isum(_iv_mul(A[i][j], xmid[j]) for j in range(n))
        res.append(_iv_sub(acc, B[i]))
    dx = [_iv_sub(X[i], xmid[i]) for i in range(n)]
    for i in range(n):
        rres = isum(_iv_mul((R[i][j], R[i][j]), res[j]) for j in range(n))
        corr = zero
        for j in range(n):
            ra = isum(_iv_mul((R[i][k], R[i][k]), A[k][j]) for k in range(n))
            idv = (Fraction(1), Fraction(1)) if i == j else zero
            corr = _iv_add(corr, _iv_mul(_iv_sub(idv, ra), dx[j]))
        ki = _iv_add(_iv_sub(xmid[i], rres), corr)
        if ki[0] <= X[i][0] or ki[1] >= X[i][1]:
            raise Invalid("MatCert krawczyk failed strict inclusion at index %d" % i)


def verify_matcert(o, depth, unsupported):
    ev = decode_evidence(o)
    op = ev["op"] or ""
    if op == "krawczyk":
        return _verify_krawczyk(o, ev)
    _need_status(o, ("PROVED",), "MatCert " + op)
    A, m, n = _mat(ev["a"] or [], "a")
    if op == "inv":
        if m != n:
            raise Invalid("MatCert inv requires square matrix")
        B, br, bc = _mat(ev["b"] or [], "b")
        if br != n or bc != n:
            raise Invalid("MatCert inv invalid B")
        if not _is_identity(_mmul(A, B)) or not _is_identity(_mmul(B, A)):
            raise Invalid("MatCert inv failed: A*B != I")
    elif op == "solve":
        b = [parse_rat(x) for x in ev["rhs"] or []]
        x = [parse_rat(v) for v in ev["x"] or []]
        if len(b) != m or len(x) != n:
            raise Invalid("MatCert solve dimension mismatch")
        for i in range(m):
            if sum((A[i][j] * x[j] for j in range(n)), Fraction(0)) != b[i]:
                raise Invalid("MatCert solve mismatch at row %d" % i)
    elif op == "nullspace":
        N, nr, k = _mat(ev["n"] or [], "n")
        if nr != n:
            raise Invalid("MatCert nullspace invalid N")
        AN = _mmul(A, N)
        if any(AN[i][j] != 0 for i in range(m) for j in range(k)):
            raise Invalid("MatCert nullspace A*N != 0")
        piv = ev["pivots"] or []
        if len(piv) != k:
            raise Invalid("MatCert nullspace pivot count mismatch")
        seen = set()
        sub = []
        for p in piv:
            if p < 0 or p >= n or p in seen:
                raise Invalid("MatCert nullspace invalid/duplicate pivot")
            seen.add(p)
            sub.append(N[p][:k])
        if _mdet(sub) == 0:
            raise Invalid("MatCert nullspace columns not independent on pivot rows")
        if k != n - _mrank(A):
            raise Invalid("MatCert nullspace basis size != nullity")
    elif op == "det":
        if m != n:
            raise Invalid("MatCert det requires square matrix")
        claimed = parse_rat(ev["det"] or "")
        if claimed != _verify_lu(A, ev["lu"]):
            raise Invalid("MatCert det mismatch")
    elif op == "rref":
        E, er, ec = _mat(ev["e"] or [], "e")
        EI, ir, ic = _mat(ev["e_inv"] or [], "e_inv")
        R, rr, rc = _mat(ev["r"] or [], "r")
        if er != m or ec != m or ir != m or ic != m or rr != m or rc != n:
            raise Invalid("MatCert rref dimension mismatch")
        if not _is_identity(_mmul(EI, E)):
            raise Invalid("MatCert rref failed: E_inv*E != I")
        if _mmul(E, A) != R:
            raise Invalid("MatCert rref E*A != R")
        last, zero_seen = -1, False
        for i in range(m):
            pc = next((j for j in range(n) if R[i][j] != 0), None)
            if pc is None:
                zero_seen = True
                continue
            if zero_seen:
                raise Invalid("MatCert rref nonzero row below zero row")
            if R[i][pc] != 1:
                raise Invalid("MatCert rref pivot != 1")
            if pc <= last:
                raise Invalid("MatCert rref pivot columns not increasing")
            if any(r != i and R[r][pc] != 0 for r in range(m)):
                raise Invalid("MatCert rref pivot column not cleared")
            last = pc
    elif op == "charpoly":
        if m != n:
            raise Invalid("MatCert charpoly requires square matrix")
        raw = ev["coeffs"] or []
        if len(raw) != n + 1:
            raise Invalid("MatCert charpoly coeffs length mismatch")
        co = [parse_rat(x) for x in raw]
        if co[n] != 1:
            raise Invalid("MatCert charpoly must be monic")
        wits = ev["char_evals"] or []
        if len(wits) < n + 1:
            raise Invalid("MatCert charpoly requires at least n+1 lambda witnesses")
        seen = set()
        for w in wits:
            lam = parse_rat(w["lambda"] or "")
            if lam in seen:
                raise Invalid("MatCert charpoly duplicate lambda")
            seen.add(lam)
            M = [[(lam if i == j else Fraction(0)) - A[i][j] for j in range(n)] for i in range(n)]
            detM = _verify_lu(M, w["lu"])
            pl = co[n]
            for k in range(n - 1, -1, -1):
                pl = pl * lam + co[k]
            if (w["value"] or "").strip(GO_WS) != "" and parse_rat(w["value"]) != pl:
                raise Invalid("MatCert charpoly witness value mismatch")
            if detM != pl:
                raise Invalid("MatCert charpoly mismatch")
    else:
        raise Invalid("unknown MatCert op %r" % op)


# ---------------------------------------------------------------------------------------
# QuantumCert (ComplexRat and ComplexIV exact; float64/ComplexFloat -> Unsupported)
# ---------------------------------------------------------------------------------------
def _cmat(raw, name):
    n = len(raw)
    if n == 0 or n > 256:
        raise Invalid("%s invalid matrix size" % name)
    M = []
    for i in range(n):
        if len(raw[i]) != n:
            raise Invalid("%s must be square" % name)
        M.append([(parse_rat(raw[i][j][0]), parse_rat(raw[i][j][1])) for j in range(n)])
    return M, n


def _c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def _c_conj(a):
    return (a[0], -a[1])


_C0 = (Fraction(0), Fraction(0))


def _cmmul(A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = _C0
            for k in range(n):
                acc = _c_add(acc, _c_mul(A[i][k], B[k][j]))
            row.append(acc)
        out.append(row)
    return out


def _cdag(A):
    n = len(A)
    return [[_c_conj(A[j][i]) for j in range(n)] for i in range(n)]


def _cexpect(A, psi):
    n = len(psi)
    acc = _C0
    for i in range(n):
        row = _C0
        for j in range(n):
            row = _c_add(row, _c_mul(A[i][j], psi[j]))
        acc = _c_add(acc, _c_mul(_c_conj(psi[i]), row))
    return acc


def _c_is_herm(A):
    n = len(A)
    return all(_c_conj(A[j][i]) == A[i][j] for i in range(n) for j in range(n))


def _c_is_unitary(U):
    n = len(U)
    P1, P2 = _cmmul(_cdag(U), U), _cmmul(U, _cdag(U))
    one = (Fraction(1), Fraction(0))
    for i in range(n):
        for j in range(n):
            tgt = one if i == j else _C0
            if P1[i][j] != tgt or P2[i][j] != tgt:
                return False
    return True


def _quantum_rat(o, ev):
    _need_status(o, ("PROVED", "REFUTED"), "QuantumCert ComplexRat")
    A, n = _cmat(ev["a"] or [], "a")
    kind = ev["kind"] or ""
    if kind == "hermitian":
        holds = _c_is_herm(A)
    elif kind == "unitary":
        holds = _c_is_unitary(A)
    elif kind == "commutator":
        B, nb = _cmat(ev["b"] or [], "b")
        C, nc = _cmat(ev["c"] or [], "c")
        if nb != n or nc != n:
            raise Invalid("QuantumCert commutator dimension mismatch")
        AB, BA = _cmmul(A, B), _cmmul(B, A)
        holds = all(_c_sub(AB[i][j], BA[i][j]) == C[i][j] for i in range(n) for j in range(n))
    elif kind == "heisenberg":
        B, nb = _cmat(ev["b"] or [], "b")
        if nb != n:
            raise Invalid("QuantumCert heisenberg invalid b")
        if not _c_is_herm(A) or not _c_is_herm(B):
            raise Invalid("QuantumCert heisenberg requires Hermitian operators A and B")
        raw = ev["psi"] or []
        if len(raw) != n:
            raise Invalid("QuantumCert heisenberg psi length mismatch")
        psi = [(parse_rat(p[0]), parse_rat(p[1])) for p in raw]
        if sum((x[0] * x[0] + x[1] * x[1] for x in psi), Fraction(0)) != 1:
            raise Invalid("QuantumCert heisenberg state not normalized")
        eA, eB = _cexpect(A, psi), _cexpect(B, psi)
        eA2, eB2 = _cexpect(_cmmul(A, A), psi), _cexpect(_cmmul(B, B), psi)
        varA, varB = eA2[0] - eA[0] * eA[0], eB2[0] - eB[0] * eB[0]
        AB, BA = _cmmul(A, B), _cmmul(B, A)
        comm = [[_c_sub(AB[i][j], BA[i][j]) for j in range(n)] for i in range(n)]
        ec = _cexpect(comm, psi)
        holds = varA * varB >= Fraction(1, 4) * (ec[0] * ec[0] + ec[1] * ec[1])
    else:
        raise Invalid("unknown QuantumCert kind %r" % kind)
    if o.status == "PROVED" and not holds:
        raise Invalid("QuantumCert ComplexRat %s check failed" % kind)
    if o.status == "REFUTED" and holds:
        raise Invalid("QuantumCert ComplexRat %s actually holds (cannot be REFUTED)" % kind)


def _civ_mat(raw, name):
    n = len(raw)
    if n == 0 or n > 256:
        raise Invalid("%s invalid matrix size" % name)
    M = []
    for i in range(n):
        if len(raw[i]) != n:
            raise Invalid("%s must be square" % name)
        row = []
        for j in range(n):
            c = raw[i][j]
            rl, rh = parse_rat(c["re"][0]), parse_rat(c["re"][1])
            il, ih = parse_rat(c["im"][0]), parse_rat(c["im"][1])
            if rl > rh or il > ih:
                raise Invalid("%s[%d][%d] invalid interval" % (name, i, j))
            row.append(((rl, rh), (il, ih)))
        M.append(row)
    return M, n


def _ci_mul(a, b):
    rr, ii = _iv_mul(a[0], b[0]), _iv_mul(a[1], b[1])
    ri, ir = _iv_mul(a[0], b[1]), _iv_mul(a[1], b[0])
    return (_iv_sub(rr, ii), _iv_add(ri, ir))


def _ci_add(a, b):
    return (_iv_add(a[0], b[0]), _iv_add(a[1], b[1]))


def _ci_sub(a, b):
    return (_iv_sub(a[0], b[0]), _iv_sub(a[1], b[1]))


def _ci_conj(a):
    return (a[0], _iv_neg(a[1]))


_CI0 = ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)))


def _ci_mmul(A, B):
    n = len(A)
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = _CI0
            for k in range(n):
                acc = _ci_add(acc, _ci_mul(A[i][k], B[k][j]))
            row.append(acc)
        out.append(row)
    return out


def _ci_expect(A, psi):
    n = len(psi)
    acc = _CI0
    for i in range(n):
        row = _CI0
        for j in range(n):
            row = _ci_add(row, _ci_mul(A[i][j], psi[j]))
        acc = _ci_add(acc, _ci_mul(_ci_conj(psi[i]), row))
    return acc


def _ci_abs2(a):
    return _iv_add(_iv_pow(a[0], 2), _iv_pow(a[1], 2))


def _ci_zero_within(a, tol):
    if a[0][0] > 0 or a[0][1] < 0 or a[1][0] > 0 or a[1][1] < 0:
        return False
    return _iv_abs(a[0])[1] <= tol and _iv_abs(a[1])[1] <= tol


def _ci_disjoint_zero(a):
    return a[0][0] > 0 or a[0][1] < 0 or a[1][0] > 0 or a[1][1] < 0


def _quantum_iv(o, ev):
    _need_status(o, ("CERTIFIED", "REFUTED"), "QuantumCert ComplexIV")
    prec = ev["prec"] or 128
    if prec < 53 or prec > 4096:
        raise Invalid("QuantumCert prec out of range")
    tol_f = ev["tol"] if ev["tol"] is not None else 0.0
    if tol_f == 0.0 and math.copysign(1.0, tol_f) > 0:
        tol_f = 1e-12
    if math.isnan(tol_f) or math.isinf(tol_f) or tol_f <= 0 or tol_f > 0.1:
        raise Invalid("QuantumCert invalid tol")
    tol = Fraction(tol_f)
    A, n = _civ_mat(ev["a_iv"] or [], "a_iv")
    kind = ev["kind"] or ""

    def herm_sym(M):
        return all(M[i][j] == _ci_conj(M[j][i]) for i in range(n) for j in range(n))
    if kind == "hermitian":
        if o.status == "CERTIFIED" and not herm_sym(A):
            raise Invalid("QuantumCert ComplexIV hermitian requires conjugate-symmetric interval matrix")
        if o.status == "REFUTED":
            if not any(_ci_disjoint_zero(_ci_sub(A[i][j], _ci_conj(A[j][i]))) for i in range(n) for j in range(n)):
                raise Invalid("QuantumCert ComplexIV hermitian REFUTED requires strictly disjoint conjugate entries")
        return
    if kind == "unitary":
        dag = [[_ci_conj(A[j][i]) for j in range(n)] for i in range(n)]
        P = _ci_mmul(dag, A)
        one = ((Fraction(1), Fraction(1)), (Fraction(0), Fraction(0)))
        all_ok, any_dis = True, False
        for i in range(n):
            for j in range(n):
                d = _ci_sub(P[i][j], one if i == j else _CI0)
                if not _ci_zero_within(d, tol):
                    all_ok = False
                if _ci_disjoint_zero(d):
                    any_dis = True
        if o.status == "CERTIFIED" and not all_ok:
            raise Invalid("QuantumCert ComplexIV unitary check failed")
        if o.status == "REFUTED" and not any_dis:
            raise Invalid("QuantumCert ComplexIV unitary REFUTED not strictly violated")
        return
    if kind == "commutator":
        B, nb = _civ_mat(ev["b_iv"] or [], "b_iv")
        C, nc = _civ_mat(ev["c_iv"] or [], "c_iv")
        if nb != n or nc != n:
            raise Invalid("QuantumCert ComplexIV commutator dimension mismatch")
        AB, BA = _ci_mmul(A, B), _ci_mmul(B, A)
        all_ok, any_dis = True, False
        for i in range(n):
            for j in range(n):
                d = _ci_sub(_ci_sub(AB[i][j], BA[i][j]), C[i][j])
                if not _ci_zero_within(d, tol):
                    all_ok = False
                if _ci_disjoint_zero(d):
                    any_dis = True
        if o.status == "CERTIFIED" and not all_ok:
            raise Invalid("QuantumCert ComplexIV commutator check failed")
        if o.status == "REFUTED" and not any_dis:
            raise Invalid("QuantumCert ComplexIV commutator REFUTED not strictly violated")
        return
    if kind == "heisenberg":
        B, nb = _civ_mat(ev["b_iv"] or [], "b_iv")
        if nb != n:
            raise Invalid("QuantumCert ComplexIV heisenberg invalid b_iv")
        if not herm_sym(A) or not herm_sym(B):
            raise Invalid("QuantumCert ComplexIV heisenberg requires conjugate-symmetric Hermitian A and B")
        raw = ev["psi_iv"] or []
        if len(raw) != n:
            raise Invalid("QuantumCert ComplexIV heisenberg psi_iv length mismatch")
        psi, norm2 = [], (Fraction(0), Fraction(0))
        for c in raw:
            rl, rh = parse_rat(c["re"][0]), parse_rat(c["re"][1])
            il, ih = parse_rat(c["im"][0]), parse_rat(c["im"][1])
            if rl > rh or il > ih:
                raise Invalid("QuantumCert psi_iv invalid interval")
            z = ((rl, rh), (il, ih))
            psi.append(z)
            norm2 = _iv_add(norm2, _ci_abs2(z))
        dn = _iv_sub(norm2, (Fraction(1), Fraction(1)))
        if not _ci_zero_within((dn, (Fraction(0), Fraction(0))), tol):
            raise Invalid("QuantumCert ComplexIV heisenberg state not normalized")
        eA, eB = _ci_expect(A, psi), _ci_expect(B, psi)
        eA2, eB2 = _ci_expect(_ci_mmul(A, A), psi), _ci_expect(_ci_mmul(B, B), psi)
        varA = _iv_sub(eA2[0], _iv_pow(eA[0], 2))
        varB = _iv_sub(eB2[0], _iv_pow(eB[0], 2))
        lhs = _iv_mul(varA, varB)
        AB, BA = _ci_mmul(A, B), _ci_mmul(B, A)
        comm = [[_ci_sub(AB[i][j], BA[i][j]) for j in range(n)] for i in range(n)]
        rhs = _iv_mul((Fraction(1, 4), Fraction(1, 4)), _ci_abs2(_ci_expect(comm, psi)))
        if o.status == "CERTIFIED" and lhs[0] < rhs[1]:
            raise Invalid("QuantumCert ComplexIV heisenberg not certified")
        if o.status == "REFUTED" and lhs[1] >= rhs[0]:
            raise Invalid("QuantumCert ComplexIV heisenberg REFUTED not strictly violated")
        return
    raise Invalid("unknown QuantumCert kind %r" % kind)


def verify_quantum(o, depth, unsupported):
    ev = decode_evidence(o)
    mode = ev["mode"] or ""
    if mode == "ComplexRat":
        return _quantum_rat(o, ev)
    if mode == "ComplexIV":
        return _quantum_iv(o, ev)
    if mode in ("float64", "ComplexFloat"):
        raise Unsupported("float64 QuantumCert modes depend on bit-exact complex128 evaluation order; not re-implemented")
    raise Invalid("unknown QuantumCert mode %r" % mode)


# ---------------------------------------------------------------------------------------
# PdeMonitor / BmcCert / SynthCert
# ---------------------------------------------------------------------------------------
def verify_pde_monitor(o, depth, unsupported):
    _need_status(o, ("CHECKED",), "PdeMonitor")
    ev = decode_evidence(o)
    if (ev["scheme"] or "").strip(GO_WS) == "":
        raise Invalid("PdeMonitor requires non-empty scheme")
    cfl, lim, div = ev["cfl"] or 0.0, ev["cfl_limit"] or 0.0, ev["max_div"] or 0.0
    en, ne, tol = ev["energy_ratio"] or 0.0, ev["norm_err"] or 0.0, ev["tol"] or 0.0
    if not all(math.isfinite(x) for x in (cfl, lim, div, en, ne, tol)):
        raise Invalid("PdeMonitor metrics must all be finite")
    if lim <= 0 or cfl < 0 or tol <= 0 or tol > 1.0:
        raise Invalid("PdeMonitor requires cfl >= 0, cfl_limit > 0, 0 < tol <= 1")
    if cfl > lim:
        raise Invalid("PdeMonitor CFL violation")
    if div < 0 or div > tol:
        raise Invalid("PdeMonitor max_div exceeds tol")
    if ne < 0 or ne > tol:
        raise Invalid("PdeMonitor norm_err exceeds tol")
    if en < 0 or en > 1.0 + tol:
        raise Invalid("PdeMonitor energy_ratio exceeds 1+tol")


def _is_next_key(k):
    return k.endswith("_next") or k.startswith("next_") or k.endswith("_p")


def verify_bmc(o, depth, unsupported):
    ev = decode_evidence(o)
    k = ev["k"] or 0
    if k < 0:
        raise Invalid("BmcCert invalid k")
    if any((ev[f] or "").strip(GO_WS) == "" for f in ("init", "trans", "safe")):
        raise Invalid("BmcCert requires non-empty init, trans, and safe")
    mode = ev["mode"] or ""
    if mode == "refuted":
        _need_status(o, ("REFUTED",), "BmcCert refuted")
        trace = ev["trace"] or []
        if len(trace) == 0 or len(trace) > k + 1:
            raise Invalid("BmcCert trace length out of range")
        init, trans, safe = parse_expr(ev["init"]), parse_expr(ev["trans"]), parse_expr(ev["safe"])
        states = []
        for i, st in enumerate(trace):
            if (st["step"] or 0) != i:
                raise Invalid("BmcCert trace step %d expected index %d" % (st["step"] or 0, i))
            states.append({kk: parse_rat(v) for kk, v in (st["state"] or {}).items()})
        try:
            ok_init = eval_bool(init, states[0])
        except Invalid:
            ok_init = False
        if not ok_init:
            raise Invalid("BmcCert trace step 0 fails Init")
        for i in range(len(states) - 1):
            tenv = {kk: v for kk, v in states[i].items() if not _is_next_key(kk)}
            for kk, v in states[i + 1].items():
                if _is_next_key(kk):
                    continue
                tenv[kk + "_next"] = v
                tenv["next_" + kk] = v
                tenv[kk + "_p"] = v
            try:
                ok_t = eval_bool(trans, tenv)
            except Invalid:
                ok_t = False
            if not ok_t:
                raise Invalid("BmcCert transition %d->%d fails Trans" % (i, i + 1))
        try:
            ok_safe = eval_bool(safe, states[-1])
        except Invalid:
            raise Invalid("BmcCert final state Safe is not evaluable")
        if ok_safe:
            raise Invalid("BmcCert final trace step does not violate Safe")
        return
    if mode in ("bounded", "k_induction"):
        raise Unsupported("BmcCert %s is bound to SmtUnsat/SatUnsatRup sub-proofs by textual goal matching; "
                          "only mode=refuted (concrete trace replay) is re-implemented" % mode)
    raise Invalid("unknown BmcCert mode %r" % mode)


def verify_synth(o, depth, unsupported):
    ev = decode_evidence(o)
    if (ev["spec"] or "").strip(GO_WS) == "" or (ev["candidate"] or "").strip(GO_WS) == "":
        raise Invalid("SynthCert requires non-empty spec and candidate")
    mode = ev["mode"] or ""
    if mode == "smt":
        raise Unsupported("SynthCert smt mode relies on an SmtUnsat sub-proof bound by textual matching; "
                          "only mode=bounded (finite input replay) is re-implemented")
    if mode != "bounded":
        raise Invalid("unknown SynthCert mode %r" % mode)
    _need_status(o, ("BOUNDED",), "SynthCert bounded")
    inputs = ev["inputs"] or []
    if not inputs:
        raise Invalid("SynthCert bounded requires at least 1 test input")
    spec, cand = parse_expr(ev["spec"]), parse_expr(ev["candidate"])
    rv = (ev["result_var"] or "").strip(GO_WS) or "res"
    for i, inp in enumerate(inputs):
        env = {}
        for kk, v in inp.items():
            if kk == "result" or kk == rv:
                raise Invalid("SynthCert input %d must not supply reserved result variable" % i)
            env[kk] = parse_rat(v)
        cv = eval_rat(cand, env)
        env[rv] = cv
        env["result"] = cv
        if not eval_bool(spec, env):
            raise Invalid("SynthCert candidate falsified spec on input %d" % i)



# ---- Independent SmtUnsat checker (Farkas, EUF, BB-split, CG-cut, BV-blast + RUP) ----

def _jobj_dict(v, path):
    if v is None:
        return {}
    if not isinstance(v, JObj):
        raise Invalid("%s: expected object" % path)
    return dict(v.pairs)


def _jstr(v, default=""):
    if v is None:
        return default
    if isinstance(v, JNum) or not isinstance(v, str):
        raise Invalid("expected string")
    return v


def _jlist(v):
    if v is None:
        return []
    if not isinstance(v, list):
        raise Invalid("expected list")
    return v


def _jint(v, default=0):
    if v is None:
        return default
    if isinstance(v, JNum) and INT_RE.match(v):
        return int(v)
    if isinstance(v, bool) or not isinstance(v, int):
        raise Invalid("expected int")
    return v


def _parse_lin_atom(expr_src, negated):
    """Parse a linear comparison atom (lhs op rhs) into (coeffs_dict, rhs_frac, strict_bool)
    representing sum(c_i * x_i) <= rhs (or < rhs when strict_bool is True)."""
    e = parse_expr(expr_src)
    if e[0] != "bin" or e[1] not in ("<=", "<", ">=", ">", "=="):
        raise Invalid("linear atom must be a comparison, got %r" % expr_src)
    op, lhs, rhs = e[1], e[2], e[3]
    if negated:
        flip = {"<=": ">", "<": ">=", ">=": "<", ">": "<="}
        if op not in flip:
            raise Invalid("cannot negate equality atom %r into single inequality" % expr_src)
        op = flip[op]
    diff = ("bin", "-", lhs, rhs) if op in ("<=", "<", "==") else ("bin", "-", rhs, lhs)
    p = to_poly(diff)
    coeffs = {}
    const = Fraction(0)
    for mon, c in p.items():
        if len(mon) == 0:
            const += c
        elif len(mon) == 1 and mon[0][1] == 1:
            coeffs[mon[0][0]] = coeffs.get(mon[0][0], Fraction(0)) + c
        else:
            raise Invalid("non-linear term in linear atom %r" % expr_src)
    strict = op in ("<", ">")
    return coeffs, -const, strict


def _check_farkas_dict(fk, expected_rows=None):
    """Verify Farkas certificate: y >= 0, sum y_i A_i == 0, and sum y_i b_i < 0 (or <= 0 with strict)."""
    f = _jobj_dict(fk, "farkas")
    A = _jlist(f.get("a"))
    b = _jlist(f.get("b"))
    y = _jlist(f.get("farkas_y"))
    strict = _jlist(f.get("strict"))
    if not A or len(A) != len(b) or len(A) != len(y):
        raise Invalid("Farkas certificate dimension mismatch")
    ncols = len(_jlist(A[0]))
    y_vals = [parse_rat(_jstr(yi)) for yi in y]
    for yi in y_vals:
        if yi < 0:
            raise Invalid("Farkas multiplier must be >= 0")
    if not any(yi > 0 for yi in y_vals):
        raise Invalid("Farkas multipliers cannot all be zero")
    for c in range(ncols):
        s = Fraction(0)
        for r in range(len(A)):
            row = _jlist(A[r])
            if len(row) != ncols:
                raise Invalid("Farkas matrix A ragged")
            s += y_vals[r] * parse_rat(_jstr(row[c]))
        if s != 0:
            raise Invalid("Farkas combination y^T A != 0 at col %d" % c)
    yb = Fraction(0)
    has_strict_pos = False
    for r in range(len(b)):
        yb += y_vals[r] * parse_rat(_jstr(b[r]))
        if r < len(strict) and strict[r] is True and y_vals[r] > 0:
            has_strict_pos = True
    if not (yb < 0 or (yb == 0 and has_strict_pos)):
        raise Invalid("Farkas certificate fails contradiction: y^T b = %s (strict=%s)" % (yb, has_strict_pos))


def _verify_smt_farkas_lemma(lem, atom_map, nv):
    clause = [_jint(x) for x in _jlist(lem.get("clause"))]
    fk = lem.get("farkas")
    if fk is None:
        raise Invalid("farkas lemma missing farkas payload")
    _check_farkas_dict(fk)
    # Also verify row_lits binding if provided
    row_lits = [_jint(x) for x in _jlist(lem.get("row_lits"))]
    if row_lits:
        f = _jobj_dict(fk, "farkas")
        A = _jlist(f.get("a"))
        b = _jlist(f.get("b"))
        var_names = [_jstr(v) for v in _jlist(lem.get("vars"))]
        if len(row_lits) != len(A):
            raise Invalid("farkas lemma row_lits length != len(A)")
        clause_set = set(clause)
        for idx, lit in enumerate(row_lits):
            if lit < 0:
                continue
            if lit not in clause_set:
                raise Invalid("farkas lemma row_lit %d not in lemma clause" % lit)
            assumed = lit ^ 1
            v = assumed >> 1
            if v in atom_map and atom_map[v]["kind"] in ("lra", "lia"):
                neg = (assumed & 1) == 1
                ac, ab, astr = _parse_lin_atom(atom_map[v]["expr"], neg)
                if var_names:
                    row = [parse_rat(_jstr(x)) for x in _jlist(A[idx])]
                    for ci, vn in enumerate(var_names):
                        if ci < len(row) and row[ci] != ac.get(vn, Fraction(0)):
                            raise Invalid("farkas lemma row %d var %s mismatch" % (idx, vn))
                    if parse_rat(_jstr(b[idx])) != ab:
                        raise Invalid("farkas lemma row %d rhs mismatch" % idx)


def _norm_eq_term(s):
    return "".join(s.split())


def _verify_smt_euf_lemma(lem, atom_map):
    clause = [_jint(x) for x in _jlist(lem.get("clause"))]
    euf = _jobj_dict(lem.get("euf"), "euf")
    steps = _jlist(euf.get("steps"))
    if not steps:
        raise Invalid("euf lemma requires non-empty steps")
    # Collect premise equalities from negated literals in clause
    derived = []
    premises = set()
    for lit in clause:
        v = lit >> 1
        if v not in atom_map:
            continue
        a = atom_map[v]
        if a["kind"] == "eq" and (lit & 1) == 1:
            e = parse_expr(a["expr"])
            if e[0] == "bin" and e[1] == "==":
                ls, rs = split_equality(a["expr"])
                premises.add((_norm_eq_term(ls), _norm_eq_term(rs)))
                premises.add((_norm_eq_term(rs), _norm_eq_term(ls)))
    for si, raw_st in enumerate(steps):
        st = _jobj_dict(raw_st, "euf.steps[%d]" % si)
        kind = _jstr(st.get("kind"))
        lhs = _norm_eq_term(_jstr(st.get("lhs")))
        rhs = _norm_eq_term(_jstr(st.get("rhs")))
        frm = [_jint(x) for x in _jlist(st.get("from"))]
        if kind == "premise":
            if (lhs, rhs) not in premises:
                raise Invalid("euf step %d premise %s == %s not in clause" % (si, lhs, rhs))
        elif kind == "refl":
            if lhs != rhs:
                raise Invalid("euf step %d refl requires lhs == rhs" % si)
        elif kind == "sym":
            if len(frm) != 1 or frm[0] < 0 or frm[0] >= len(derived):
                raise Invalid("euf step %d invalid sym antecedent" % si)
            pl, pr = derived[frm[0]]
            if not (lhs == pr and rhs == pl):
                raise Invalid("euf step %d sym mismatch" % si)
        elif kind == "trans":
            if len(frm) != 2 or any(x < 0 or x >= len(derived) for x in frm):
                raise Invalid("euf step %d invalid trans antecedents" % si)
            l1, r1 = derived[frm[0]]
            l2, r2 = derived[frm[1]]
            if not (r1 == l2 and lhs == l1 and rhs == r2):
                raise Invalid("euf step %d trans mismatch" % si)
        elif kind == "cong":
            fn = _norm_eq_term(_jstr(st.get("func")))
            if not fn or any(x < 0 or x >= len(derived) for x in frm):
                raise Invalid("euf step %d invalid cong" % si)
            al = ",".join(derived[x][0] for x in frm)
            ar = ",".join(derived[x][1] for x in frm)
            if not (lhs == "%s(%s)" % (fn, al) and rhs == "%s(%s)" % (fn, ar)):
                raise Invalid("euf step %d cong mismatch" % si)
        else:
            raise Invalid("euf step %d unknown kind %r" % (si, kind))
        derived.append((lhs, rhs))


def _verify_bb_node(node_raw, int_vars, depth=0):
    if depth > 64:
        raise Invalid("bb_split tree exceeds depth limit")
    nd = _jobj_dict(node_raw, "bb_split")
    fk = nd.get("farkas")
    if fk is not None:
        _check_farkas_dict(fk)
        return
    var = _jstr(nd.get("var"))
    if not var or (int_vars and var not in int_vars):
        raise Invalid("bb_split split var %r not in int_vars" % var)
    lo = parse_rat(_jstr(nd.get("floor")))
    hi = parse_rat(_jstr(nd.get("ceil")))
    if lo.denominator != 1 or hi.denominator != 1 or hi != lo + 1:
        raise Invalid("bb_split requires consecutive integers floor, ceil = floor+1")
    left = nd.get("left")
    right = nd.get("right")
    if left is None or right is None:
        raise Invalid("bb_split internal node requires left and right children")
    _verify_bb_node(left, int_vars, depth + 1)
    _verify_bb_node(right, int_vars, depth + 1)


def _verify_cg_cut_lemma(lem, int_vars):
    cg = _jobj_dict(lem.get("cg_cut"), "cg_cut")
    A = _jlist(cg.get("a"))
    b = _jlist(cg.get("b"))
    u = _jlist(cg.get("y") if cg.get("y") is not None else cg.get("u"))
    vars_list = [_jstr(v) for v in _jlist(cg.get("vars"))]
    cut_coeffs = [parse_rat(_jstr(x)) for x in _jlist(cg.get("cut_coeffs"))]
    cut_rhs = parse_rat(_jstr(cg.get("cut_rhs")))
    if not A or len(A) != len(b) or len(A) != len(u):
        raise Invalid("cg_cut dimension mismatch")
    u_vals = [parse_rat(_jstr(ui)) for ui in u]
    if any(ui < 0 for ui in u_vals):
        raise Invalid("cg_cut multipliers must be >= 0")
    ncols = len(vars_list)
    if len(cut_coeffs) != ncols:
        raise Invalid("cg_cut cut_coeffs length != len(vars)")
    cg_iv = set(_jstr(v) for v in _jlist(cg.get("int_vars"))) | int_vars
    for c in range(ncols):
        s = Fraction(0)
        for r in range(len(A)):
            s += u_vals[r] * parse_rat(_jstr(_jlist(A[r])[c]))
        if vars_list[c] in cg_iv:
            if s.denominator != 1:
                raise Invalid("cg_cut int var %s has non-integer combined coeff %s" % (vars_list[c], s))
        else:
            if s != 0:
                raise Invalid("cg_cut non-int var %s has nonzero combined coeff %s" % (vars_list[c], s))
        if s != cut_coeffs[c]:
            raise Invalid("cg_cut cut_coeffs[%d] mismatch" % c)
    ub = Fraction(0)
    for r in range(len(b)):
        ub += u_vals[r] * parse_rat(_jstr(b[r]))
    if math.floor(ub) != cut_rhs:
        raise Invalid("cg_cut cut_rhs %s != floor(%s)" % (cut_rhs, ub))


def verify_smt_unsat(o, depth, unsupported):
    _need_status(o, ("PROVED", "REFUTED"), "SmtUnsat")
    ug = o.goal.strip(GO_WS).upper()
    if o.status == "PROVED" and (ug == "SAT" or ug.startswith("SAT:") or ug.startswith("SAT ")):
        raise Invalid("[%s] SmtUnsat PROVED conflicts with SAT goal %r" % (o.id, o.goal))
    ev = decode_evidence(o)
    nv = ev["num_vars"]
    if nv < 0 or nv > 1_000_000:
        raise Invalid("[%s] SmtUnsat invalid num_vars %d" % (o.id, nv))
    atom_map = {}
    for a in (ev["atoms"] or []):
        v = a["var"]
        if v < 0 or v >= nv:
            raise Invalid("[%s] SmtUnsat atom var %d out of range" % (o.id, v))
        if v in atom_map:
            raise Invalid("[%s] SmtUnsat duplicate atom var %d" % (o.id, v))
        atom_map[v] = a
    int_vars = set(ev["int_vars"] or [])
    combined = list(ev["clauses"] or [])
    for idx, raw_lem in enumerate(ev["lemmas"] or []):
        lem = _jobj_dict(raw_lem, "lemmas[%d]" % idx)
        cl = [_jint(x) for x in _jlist(lem.get("clause"))]
        _check_clause_bounds(nv, [cl], "SmtUnsat lemma %d" % idx)
        th = _jstr(lem.get("theory"))
        if th == "farkas":
            _verify_smt_farkas_lemma(lem, atom_map, nv)
        elif th == "euf":
            _verify_smt_euf_lemma(lem, atom_map)
        elif th == "bb_split":
            if lem.get("bb_split") is None:
                raise Invalid("bb_split lemma missing bb_split payload")
            _verify_bb_node(lem.get("bb_split"), int_vars)
        elif th == "cg_cut":
            if lem.get("cg_cut") is None:
                raise Invalid("cg_cut lemma missing cg_cut payload")
            _verify_cg_cut_lemma(lem, int_vars)
        elif th == "bv_blast":
            bv = _jobj_dict(lem.get("bv_blast"), "bv_blast")
            bnv = _jint(bv.get("num_vars"))
            bcl = [[_jint(x) for x in _jlist(c)] for c in _jlist(bv.get("clauses"))]
            btr = [[_jint(x) for x in _jlist(c)] for c in _jlist(bv.get("trace"))]
            verify_rup_unsat(bnv, bcl, btr)
        else:
            raise Invalid("[%s] SmtUnsat unknown TLemma theory %r" % (o.id, th))
        combined.append(cl)
    verify_rup_unsat(nv, combined, ev["trace"] or [])


# ---- Independent OdeEnclosure checker (exact Fraction interval Taylor-jet + Picard-Lindelof) ----

def _iv_subset(a, b):
    return a[0] >= b[0] and a[1] <= b[1]


def _jet_zero(n):
    z = (Fraction(0), Fraction(0))
    return [z for _ in range(n)]


def _jet_const(iv, n):
    out = _jet_zero(n)
    out[0] = iv
    return out


def _jet_add(a, b, k):
    return [_iv_add(a[i], b[i]) for i in range(k + 1)]


def _jet_sub(a, b, k):
    return [_iv_sub(a[i], b[i]) for i in range(k + 1)]


def _jet_neg(a, k):
    return [_iv_neg(a[i]) for i in range(k + 1)]


def _jet_mul(a, b, k):
    out = []
    for m in range(k + 1):
        s = (Fraction(0), Fraction(0))
        for j in range(m + 1):
            s = _iv_add(s, _iv_mul(a[j], b[m - j]))
        out.append(s)
    return out


def _jet_div(a, b, k):
    if b[0][0] <= 0 <= b[0][1]:
        raise Invalid("OdeEnclosure Taylor-jet division by interval containing zero")
    out = []
    for m in range(k + 1):
        s = a[m]
        for j in range(m):
            s = _iv_sub(s, _iv_mul(out[j], b[m - j]))
        out.append(_iv_div(s, b[0]))
    return out


def _jet_pow(a, n, k):
    if n == 0:
        return _jet_const((Fraction(1), Fraction(1)), k + 1)
    if n < 0:
        return _jet_div(_jet_const((Fraction(1), Fraction(1)), k + 1), _jet_pow(a, -n, k), k)
    res = _jet_const((Fraction(1), Fraction(1)), k + 1)
    base = a[:k + 1]
    e = n
    while e > 0:
        if e & 1:
            res = _jet_mul(res, base, k)
        e >>= 1
        if e > 0:
            base = _jet_mul(base, base, k)
    return res


def _eval_taylor_jet(e, env, k):
    t = e[0]
    if t == "num":
        r = parse_rat(e[1])
        return _jet_const((r, r), k + 1)
    if t == "var":
        if e[1] not in env:
            raise Invalid("OdeEnclosure unbound variable %r" % e[1])
        return env[e[1]][:k + 1]
    if t == "un":
        if e[1] == "-":
            return _jet_neg(_eval_taylor_jet(e[2], env, k), k)
        raise Invalid("OdeEnclosure unsupported unary op %r" % e[1])
    if t == "neg":
        return _jet_neg(_eval_taylor_jet(e[1], env, k), k)
    if t == "bin":
        op, l, r = e[1], e[2], e[3]
        if op == "+":
            return _jet_add(_eval_taylor_jet(l, env, k), _eval_taylor_jet(r, env, k), k)
        if op == "-":
            return _jet_sub(_eval_taylor_jet(l, env, k), _eval_taylor_jet(r, env, k), k)
        if op == "*":
            return _jet_mul(_eval_taylor_jet(l, env, k), _eval_taylor_jet(r, env, k), k)
        if op == "/":
            return _jet_div(_eval_taylor_jet(l, env, k), _eval_taylor_jet(r, env, k), k)
        if op == "^":
            if r[0] == "num":
                rv = parse_rat(r[1])
                if rv.denominator == 1:
                    return _jet_pow(_eval_taylor_jet(l, env, k), int(rv.numerator), k)
            raise Unsupported("OdeEnclosure non-integer exponent in RHS")
        raise Invalid("OdeEnclosure unsupported binary op %r" % op)
    if t == "call":
        raise Unsupported("OdeEnclosure transcendental/call %r in RHS" % e[1])
    raise Invalid("OdeEnclosure unsupported expression %r" % (e,))


def verify_ode_enclosure(o, depth, unsupported):
    _need_status(o, ("CERTIFIED",), "OdeEnclosure")
    ev = decode_evidence(o)
    prec = ev["prec"] or 128
    if prec < 32 or prec > 4096:
        raise Invalid("[%s] OdeEnclosure prec %d out of range" % (o.id, prec))
    vars_list = ev["vars"] or []
    rhs_list = ev["rhs"] or []
    steps = ev["steps"] or []
    dim = len(vars_list)
    if dim == 0 or len(rhs_list) != dim or len(steps) == 0:
        raise Invalid("[%s] OdeEnclosure requires non-empty vars, matching rhs, and >= 1 step" % o.id)
    if len(steps) > 10000:
        raise Invalid("[%s] OdeEnclosure step count exceeds limit" % o.id)
    t_var = (ev["t_var"] or "").strip(GO_WS) or "t"
    seen = {t_var}
    for v in vars_list:
        if not v or v in seen:
            raise Invalid("[%s] OdeEnclosure invalid or duplicate var %r" % (o.id, v))
        seen.add(v)
    rhs_exprs = [parse_expr(s) for s in rhs_list]

    def parse_iv(pair, label):
        lo = parse_rat(pair[0])
        hi = parse_rat(pair[1])
        if lo > hi:
            raise Invalid("[%s] OdeEnclosure %s lo > hi" % (o.id, label))
        return (lo, hi)

    prev_t1 = None
    prev_yout = None
    for si, st in enumerate(steps):
        order = st["order"]
        if order < 1 or order > 16:
            raise Invalid("[%s] OdeEnclosure step %d order %d out of range" % (o.id, si, order))
        y_in_raw = st["y_in"] or []
        y_hull_raw = st["y_hull"] or []
        y_out_raw = st["y_out"] or []
        if len(y_in_raw) != dim or len(y_hull_raw) != dim or len(y_out_raw) != dim:
            raise Invalid("[%s] OdeEnclosure step %d vector length mismatch" % (o.id, si))
        t0 = parse_iv(st["t0"], "step[%d].t0" % si)
        t1 = parse_iv(st["t1"], "step[%d].t1" % si)
        if t1[0] < t0[1]:
            raise Invalid("[%s] OdeEnclosure step %d t1 < t0" % (o.id, si))
        y_in = [parse_iv(y_in_raw[i], "step[%d].y_in[%d]" % (si, i)) for i in range(dim)]
        y_hull = [parse_iv(y_hull_raw[i], "step[%d].y_hull[%d]" % (si, i)) for i in range(dim)]
        y_out = [parse_iv(y_out_raw[i], "step[%d].y_out[%d]" % (si, i)) for i in range(dim)]
        if si > 0:
            if not _iv_subset(prev_t1, t0):
                raise Invalid("[%s] OdeEnclosure step %d time discontinuity" % (o.id, si))
            for i in range(dim):
                if not _iv_subset(prev_yout[i], y_in[i]):
                    raise Invalid("[%s] OdeEnclosure step %d state discontinuity at %s" % (o.id, si, vars_list[i]))
        # 1. Picard-Lindelof check: y_in + [0, t1.hi - t0.lo] * F([t0.lo, t1.hi], y_hull) <= y_hull
        t_span = (t0[0], t1[1])
        h0 = (Fraction(0), t1[1] - t0[0])
        pl_env = {t_var: t_span}
        for i, v in enumerate(vars_list):
            pl_env[v] = y_hull[i]
        for i in range(dim):
            fi = iv_eval(rhs_exprs[i], pl_env)
            pi = _iv_add(y_in[i], _iv_mul(h0, fi))
            if not _iv_subset(pi, y_hull[i]):
                raise Invalid("[%s] OdeEnclosure step %d Picard-Lindelof failed for %s" % (o.id, si, vars_list[i]))
        # 2. Exact interval Taylor jet + Lagrange remainder
        y_jet = [_jet_zero(order + 2) for _ in range(dim)]
        y_rem = [_jet_zero(order + 2) for _ in range(dim)]
        for i in range(dim):
            y_jet[i][0] = y_in[i]
            y_rem[i][0] = y_hull[i]
        t_jet = _jet_zero(order + 2)
        t_jet[0] = t0
        t_jet[1] = (Fraction(1), Fraction(1))
        t_rem = _jet_zero(order + 2)
        t_rem[0] = t_span
        t_rem[1] = (Fraction(1), Fraction(1))
        jet_env = {t_var: t_jet}
        rem_env = {t_var: t_rem}
        for i, v in enumerate(vars_list):
            jet_env[v] = y_jet[i]
            rem_env[v] = y_rem[i]
        for k in range(order):
            inv_k1 = (Fraction(1, k + 1), Fraction(1, k + 1))
            for i in range(dim):
                fk = _eval_taylor_jet(rhs_exprs[i], jet_env, k)
                y_jet[i][k + 1] = _iv_mul(fk[k], inv_k1)
        for k in range(order + 1):
            inv_k1 = (Fraction(1, k + 1), Fraction(1, k + 1))
            for i in range(dim):
                fk = _eval_taylor_jet(rhs_exprs[i], rem_env, k)
                y_rem[i][k + 1] = _iv_mul(fk[k], inv_k1)
        h = _iv_sub(t1, t0)
        h_pow = _iv_pow(h, order + 1)
        for i in range(dim):
            poly_val = y_jet[i][order]
            for k in range(order - 1, -1, -1):
                poly_val = _iv_add(_iv_mul(poly_val, h), y_jet[i][k])
            enc = _iv_add(poly_val, _iv_mul(y_rem[i][order + 1], h_pow))
            if not _iv_subset(enc, y_out[i]):
                raise Invalid("[%s] OdeEnclosure step %d enclosure not contained in y_out for %s" % (o.id, si, vars_list[i]))
        prev_t1 = t1
        prev_yout = y_out


# ---- Independent LoopInvariant checker ----

_LOOP_ADMISSIBLE_RULES = {
    "SmtUnsat", "SatUnsatRup", "PolyEq", "LinArith", "IntervalBound",
    "GrobnerIdeal", "Nullstellensatz", "SOS", "Induction1D", "BoundedForall",
}


def _formula_vars(formulas):
    out = set()
    for f in formulas:
        if not f or not f.strip(GO_WS):
            continue
        for m in re.finditer(r"\b[A-Za-z_][A-Za-z0-9_]*\b", f):
            w = m.group(0)
            if w not in ("true", "false", "and", "or", "not"):
                out.add(w)
    return out


def _goal_binds_role(goal, keywords, formulas):
    gl = goal.lower()
    if any(kw in gl for kw in keywords):
        return True
    gn = _norm_nospace(goal)
    for f in formulas:
        fn = _norm_nospace(f)
        if fn and fn in gn:
            return True
    return False


def verify_loop_invariant(o, depth, unsupported):
    ev = decode_evidence(o)
    for field in ("pre", "cond", "trans", "inv", "post"):
        if (ev[field] or "").strip(GO_WS) == "":
            raise Invalid("[%s] LoopInvariant requires non-empty %s" % (o.id, field))
    if len(o.subs) < 3:
        raise Invalid("[%s] LoopInvariant requires at least 3 sub-proofs, got %d" % (o.id, len(o.subs)))
    by_id = {}
    for i, sp in enumerate(o.subs):
        if sp.id:
            if sp.id in by_id:
                raise Invalid("[%s] LoopInvariant duplicate sub-proof id %r" % (o.id, sp.id))
            by_id[sp.id] = i
        verify_obligation(sp, depth + 1, unsupported)
    base_id, step_id, post_id, term_id = ev["base_id"] or "", ev["step_id"] or "", ev["post_id"] or "", ev["term_id"] or ""
    has_term = False
    if base_id or step_id or post_id or term_id:
        if not (base_id and step_id and post_id):
            raise Invalid("[%s] LoopInvariant explicit role ids require base_id, step_id, post_id" % o.id)
        req = [base_id, step_id, post_id] + ([term_id] if term_id else [])
        if len(set(req)) != len(req):
            raise Invalid("[%s] LoopInvariant role id reused" % o.id)
        for rid in req:
            if rid not in by_id:
                raise Invalid("[%s] LoopInvariant missing required sub-proof id %r" % (o.id, rid))
        base_i, step_i, post_i = by_id[base_id], by_id[step_id], by_id[post_id]
        term_i = by_id[term_id] if term_id else -1
        has_term = bool(term_id)
    else:
        if len(o.subs) > 4:
            raise Invalid("[%s] LoopInvariant expects 3 or 4 sub-proofs without role ids" % o.id)
        base_i, step_i, post_i = 0, 1, 2
        if len(o.subs) == 4:
            term_i = 3
            has_term = True
        else:
            term_i = -1
    expected = overall_status(o.subs)
    if o.status != expected:
        raise Invalid("[%s] LoopInvariant status %r != Combine(%r) of sub-proofs" % (o.id, o.status, expected))
    roles = [
        (base_i, "base", ("base", "pre", "inv"), (ev["pre"], ev["inv"])),
        (step_i, "step", ("step", "cond", "trans", "inv"), (ev["cond"], ev["trans"], ev["inv"])),
        (post_i, "post", ("post", "exit", "inv"), (ev["post"], ev["inv"])),
    ]
    if has_term:
        roles.append((term_i, "term", ("term", "variant", "dec"), (ev["variant"] or "", ev["cond"])))
    for idx, rname, kws, fms in roles:
        sp = o.subs[idx]
        if not sp.goal.strip(GO_WS):
            raise Invalid("[%s] LoopInvariant %s sub-proof has empty goal" % (o.id, rname))
        if sp.rule not in _LOOP_ADMISSIBLE_RULES:
            raise Invalid("[%s] LoopInvariant %s sub-proof uses inadmissible rule %r" % (o.id, rname, sp.rule))
        if not _goal_binds_role(sp.goal, kws, fms):
            raise Invalid("[%s] LoopInvariant %s sub-proof goal %r does not bind to role" % (o.id, rname, sp.goal))
        rvars = _formula_vars(fms)
        min_rup = max(2, len(rvars))
        if sp.rule == "SatUnsatRup":
            spev = decode_evidence(sp)
            if spev["num_vars"] < min_rup:
                raise Invalid("[%s] LoopInvariant %s SatUnsatRup num_vars %d < %d" % (o.id, rname, spev["num_vars"], min_rup))
        elif sp.rule == "SmtUnsat" and rvars:
            spev = decode_evidence(sp)
            avars = set()
            for a in (spev["atoms"] or []):
                avars |= _formula_vars([a["expr"] or ""])
            if not (avars & rvars):
                raise Invalid("[%s] LoopInvariant %s SmtUnsat atoms do not bind any role variable" % (o.id, rname))

EXT_RULES = {
    "IntervalBound": verify_interval_bound, "Induction1D": verify_induction1d, "PrimeCert": verify_primecert,
    "SOS": verify_sos, "BuckinghamPi": verify_buckingham, "CollatzSieve": verify_collatz_sieve,
    "CollatzRange": verify_collatz_range, "GrobnerIdeal": verify_grobner, "Nullstellensatz": verify_nullstellensatz,
    "SmtModel": verify_smt_model, "MatCert": verify_matcert, "QuantumCert": verify_quantum,
    "PdeMonitor": verify_pde_monitor, "BmcCert": verify_bmc, "SynthCert": verify_synth,
    "SmtUnsat": verify_smt_unsat, "OdeEnclosure": verify_ode_enclosure, "LoopInvariant": verify_loop_invariant,
}


# ---------------------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------------------
USAGE = """usage:
  noether_verify.py --dimacs F.cnf --drat F.drat [--allow-dangling-delete] [--json]
  noether_verify.py --cert F.cert.json [--json]
  noether_verify.py --pkg F.pkg.json [--artifact FILE] [--json]
Exit: 0 valid, 1 invalid, 2 usage, 3 unsupported (verifier abstains; never a pass).
"""


def _emit(as_json, rep, ok_line, code):
    if as_json:
        sys.stdout.write(json.dumps(rep, sort_keys=True) + "\n")
    elif code == 0:
        sys.stdout.write("VALID " + ok_line + "\n")
    elif code == 3:
        sys.stdout.write("UNSUPPORTED " + ok_line + "\n")
    else:
        sys.stdout.write("INVALID " + ok_line + "\n")
    return code


def _read(path):
    with open(path, "rb") as fh:
        return fh.read()


def main(argv):
    args = list(argv)
    if not args or "-h" in args or "--help" in args:
        sys.stdout.write(__doc__ + "\n" + USAGE)
        return 0 if args else 2
    opts = {"json": False, "allow": False}
    vals = {}
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--json":
            opts["json"] = True
        elif a == "--allow-dangling-delete":
            opts["allow"] = True
        elif a in ("--dimacs", "--drat", "--cert", "--pkg", "--artifact"):
            if i + 1 >= len(args):
                sys.stderr.write("error: %s needs a value\n" % a)
                return 2
            vals[a[2:]] = args[i + 1]
            i += 1
        else:
            sys.stderr.write("error: unexpected argument %s\n%s" % (a, USAGE))
            return 2
        i += 1
    modes = [m for m, on in (("drat", "dimacs" in vals or "drat" in vals), ("cert", "cert" in vals),
                             ("pkg", "pkg" in vals)) if on]
    if len(modes) != 1:
        sys.stderr.write("error: specify exactly one mode (--dimacs+--drat, --cert, or --pkg)\n" + USAGE)
        return 2
    mode = modes[0]
    if opts["allow"] and mode != "drat":
        sys.stderr.write("error: --allow-dangling-delete is only valid with --drat\n")
        return 2
    if "artifact" in vals and mode != "pkg":
        sys.stderr.write("error: --artifact is only valid with --pkg\n")
        return 2
    rep = {"mode": mode, "valid": False, "verifier": "noether_verify.py"}
    try:
        if mode == "drat":
            if "dimacs" not in vals or "drat" not in vals:
                sys.stderr.write("error: --dimacs and --drat are both required\n")
                return 2
            cnf = _read(vals["dimacs"]).decode("utf-8", errors="replace")
            dr = _read(vals["drat"]).decode("utf-8", errors="replace")
            res = verify_drat(cnf, dr, opts["allow"])
            rep.update(res, valid=True, status="UNSAT")
            return _emit(opts["json"], rep, "drat %s + %s (status=UNSAT vars=%d clauses=%d rup=%d rat=%d del=%d)" % (
                vals["dimacs"], vals["drat"], res["num_vars"], res["num_clauses"], res["rup_steps"],
                res["rat_steps"], res["del_steps"]), 0)
        if mode == "cert":
            c, unsup = verify_cert_bytes(_read(vals["cert"]))
            rep.update(schema=c.schema, status=c.overall_status, digest=c.digest, obligations=len(c.obligations))
            if unsup:
                rep.update(unsupported_rules=sorted(unsup), unsupported_reasons={k: UNSUPPORTED_REASONS[k] for k in sorted(unsup) if k in UNSUPPORTED_REASONS}, error="rules not implemented by this verifier")
                return _emit(opts["json"], rep, "cert %s: rules not independently checked: %s" % (
                    vals["cert"], ",".join(sorted(unsup))), 3)
            rep["valid"] = True
            return _emit(opts["json"], rep, "cert %s (schema=%s status=%s obligations=%d)" % (
                vals["cert"], c.schema, c.overall_status, len(c.obligations)), 0)
        art = _read(vals["artifact"]) if "artifact" in vals else None
        c, unsup, notes = verify_pkg_bytes(_read(vals["pkg"]), art)
        rep.update(schema="noether.pkg/v1", status=c.overall_status, digest=c.digest,
                   obligations=len(c.obligations), notes=notes)
        if unsup:
            rep.update(unsupported_rules=sorted(unsup), unsupported_reasons={k: UNSUPPORTED_REASONS[k] for k in sorted(unsup) if k in UNSUPPORTED_REASONS})
            return _emit(opts["json"], rep, "pkg %s: rules not independently checked: %s" % (
                vals["pkg"], ",".join(sorted(unsup))), 3)
        rep["valid"] = True
        return _emit(opts["json"], rep, "pkg %s (status=%s obligations=%d)%s" % (
            vals["pkg"], c.overall_status, len(c.obligations), "".join(" [" + n + "]" for n in notes)), 0)
    except Unsupported as e:
        rep["error"] = str(e)
        return _emit(opts["json"], rep, "%s: %s" % (mode, e), 3)
    except Invalid as e:
        rep["error"] = str(e)
        return _emit(opts["json"], rep, "%s: %s" % (mode, e), 1)
    except (OSError, MemoryError) as e:
        rep["error"] = "io error: %s" % e
        return _emit(opts["json"], rep, "%s: %s" % (mode, rep["error"]), 1)
    except RecursionError:
        rep["error"] = "recursion limit"
        return _emit(opts["json"], rep, "%s: recursion limit" % mode, 1)
    except Exception as e:  # internal bug: never masquerade as a verdict
        sys.stderr.write("INTERNAL ERROR: %r\n" % (e,))
        return 4


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    sys.exit(main(sys.argv[1:]))
