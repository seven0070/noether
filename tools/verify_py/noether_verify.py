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
Rules implemented independently here:
  Refl Sym Trans Cong PolyEq LinArith SatUnsatRup SatModel BoundedForall CheckedSim RuntimeCheck
All other rules (IntervalBound, Induction1D, PrimeCert, SOS, BuckinghamPi, Collatz*,
and all 11 cert/v2 proof rules) are structurally validated (status/rule names, digest, lattice,
v2-rule-in-v1 ban) but their semantic check is reported as UNSUPPORTED (exit 3).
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


def verify_polyeq(o):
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
            else:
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
                rep.update(unsupported_rules=sorted(unsup), error="rules not implemented by this verifier")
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
            rep.update(unsupported_rules=sorted(unsup))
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
