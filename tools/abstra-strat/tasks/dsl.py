"""Stitch-compatible functional lambda-calculus DSL for algorithmic synthesis & compression.

Syntax matches Stitch's S-expression format with de Bruijn indices ($0, $1, ...):
  - Literals: integers (e.g. 0, 1, 2, -3), booleans (true, false)
  - Input variable: x (bound per test case)
  - Lambda & de Bruijn vars: (lam body), $0, $1, ...
  - Arithmetic: (+ a b), (- a b), (* a b)
  - Predicates: (even a), (odd a), (gt0 a)
  - List ops: (map f xs), (filter p xs), (sum xs), (len xs), (rev xs)
  - Learned abstractions: fn_0, fn_1, ... (expanded or invoked as closures)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Mapping, Sequence


Node = int | bool | str | list["Node"]


class DSLError(ValueError):
    """Raised when parsing or evaluating an invalid DSL expression."""


@dataclass(frozen=True)
class Closure:
    """First-class lambda closure capturing lexical de Bruijn environment."""

    body: Node
    env: tuple[Any, ...]


def tokenize(source: str) -> list[str]:
    spaced = source.replace("(", " ( ").replace(")", " ) ")
    return [tok for tok in spaced.split() if tok]


def parse(source: str) -> Node:
    """Parse an S-expression string into nested Python AST nodes."""
    tokens = tokenize(source)
    if not tokens:
        raise DSLError("empty S-expression")

    pos = 0

    def parse_one() -> Node:
        nonlocal pos
        if pos >= len(tokens):
            raise DSLError("unexpected EOF while parsing S-expression")
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            items: list[Node] = []
            while True:
                if pos >= len(tokens):
                    raise DSLError("unclosed '(' in S-expression")
                if tokens[pos] == ")":
                    pos += 1
                    break
                items.append(parse_one())
            if not items:
                raise DSLError("empty list '()' is not valid in DSL")
            return items
        if tok == ")":
            raise DSLError("unexpected ')' in S-expression")
        if tok == "true":
            return True
        if tok == "false":
            return False
        try:
            return int(tok)
        except ValueError:
            return tok

    node = parse_one()
    if pos != len(tokens):
        raise DSLError(f"unexpected trailing token: {tokens[pos]!r}")
    return node


def unparse(node: Node) -> str:
    """Serialize an AST node back to canonical Stitch-style S-expression text."""
    if isinstance(node, bool):
        return "true" if node else "false"
    if isinstance(node, int):
        return str(node)
    if isinstance(node, str):
        return node
    return "(" + " ".join(unparse(part) for part in node) + ")"


def ast_size(node: Node | str) -> int:
    """Count total AST nodes (atoms + list applications)."""
    if isinstance(node, str):
        node = parse(node)
    if isinstance(node, list):
        return sum(ast_size(child) for child in node)
    return 1


def used_primitives(node: Node | str, prefix: str = "fn_") -> set[str]:
    """Return all learned primitive names referenced in an expression."""
    if isinstance(node, str):
        node = parse(node)
    found: set[str] = set()
    if isinstance(node, str) and node.startswith(prefix):
        found.add(node)
    elif isinstance(node, list):
        for child in node:
            found.update(used_primitives(child, prefix=prefix))
    return found


def expand_primitives(node: Node | str, library: Mapping[str, str], max_depth: int = 8) -> Node:
    """Recursively inline library primitive bodies for semantic equivalence checks."""
    parsed = parse(node) if isinstance(node, str) else node

    def _expand(n: Node, depth: int) -> Node:
        if depth > max_depth:
            raise DSLError("primitive expansion exceeded max_depth")
        if isinstance(n, str) and n in library:
            return _expand(parse(library[n]), depth + 1)
        if isinstance(n, list):
            return [_expand(child, depth) for child in n]
        return n

    return _expand(parsed, 0)


def _apply_unary(fn: Any, arg: Any, evaluator: Callable[[Node, tuple[Any, ...]], Any]) -> Any:
    if isinstance(fn, Closure):
        return evaluator(fn.body, (arg,) + fn.env)
    if callable(fn):
        return fn(arg)
    raise DSLError(f"expected callable function, got {fn!r}")


def eval_node(
    node: Node,
    *,
    x: Any,
    library: Mapping[str, str] | None = None,
    step_limit: int = 20_000,
) -> Any:
    """Deterministically evaluate a parsed AST node with bounded step count."""
    lib = library or {}
    parsed_lib: dict[str, Node] = {}
    steps = 0

    def _get_prim(name: str) -> Node:
        if name not in parsed_lib:
            parsed_lib[name] = parse(lib[name])
        return parsed_lib[name]

    def _eval(n: Node, db_env: tuple[Any, ...]) -> Any:
        nonlocal steps
        steps += 1
        if steps > step_limit:
            raise DSLError("step limit exceeded")

        if isinstance(n, (bool, int)):
            return n
        if isinstance(n, str):
            if n == "x":
                return x
            if n.startswith("$"):
                idx = int(n[1:])
                if idx < 0 or idx >= len(db_env):
                    raise DSLError(f"unbound de Bruijn index {n}")
                return db_env[idx]
            if n in lib:
                return _eval(_get_prim(n), ())
            if n == "even":
                return lambda v: int(v) % 2 == 0
            if n == "odd":
                return lambda v: int(v) % 2 != 0
            if n == "gt0":
                return lambda v: int(v) > 0
            if n in {"+", "-", "*", "map", "filter", "sum", "len", "rev"}:
                return n
            raise DSLError(f"unknown symbol: {n!r}")

        if not n:
            raise DSLError("cannot evaluate empty application")
        head = n[0]
        args = n[1:]

        if head == "lam":
            if len(args) != 1:
                raise DSLError("lam expects exactly 1 body expression")
            return Closure(body=args[0], env=db_env)

        if head == "+":
            return int(_eval(args[0], db_env)) + int(_eval(args[1], db_env))
        if head == "-":
            return int(_eval(args[0], db_env)) - int(_eval(args[1], db_env))
        if head == "*":
            return int(_eval(args[0], db_env)) * int(_eval(args[1], db_env))
        if head == "even":
            return int(_eval(args[0], db_env)) % 2 == 0
        if head == "odd":
            return int(_eval(args[0], db_env)) % 2 != 0
        if head == "gt0":
            return int(_eval(args[0], db_env)) > 0
        if head == "sum":
            return sum(int(v) for v in _eval(args[0], db_env))
        if head == "len":
            return len(_eval(args[0], db_env))
        if head == "rev":
            return list(reversed(_eval(args[0], db_env)))
        if head == "map":
            fn = _eval(args[0], db_env)
            if len(args) == 1:
                return lambda xs, _fn=fn: [_apply_unary(_fn, v, _eval) for v in xs]
            xs = _eval(args[1], db_env)
            return [_apply_unary(fn, v, _eval) for v in xs]
        if head == "filter":
            fn = _eval(args[0], db_env)
            if len(args) == 1:
                return lambda xs, _fn=fn: [v for v in xs if bool(_apply_unary(_fn, v, _eval))]
            xs = _eval(args[1], db_env)
            return [v for v in xs if bool(_apply_unary(fn, v, _eval))]

        # General application (e.g. (fn_0 x) or ((lam ...) a b))
        fn = _eval(head, db_env)
        for arg_node in args:
            arg_val = _eval(arg_node, db_env)
            fn = _apply_unary(fn, arg_val, _eval)
        return fn

    return _eval(node, ())


def eval_expr(
    source: str,
    x: Any,
    library: Mapping[str, str] | None = None,
    step_limit: int = 20_000,
) -> Any:
    """Parse and evaluate an S-expression string."""
    return eval_node(parse(source), x=x, library=library, step_limit=step_limit)


def verify_task_cases(
    source: str,
    cases: Sequence[Mapping[str, Any]],
    library: Mapping[str, str] | None = None,
) -> tuple[bool, int, int, list[str]]:
    """Run an expression against [{input, output}] cases, returning (all_ok, passed, total, errors)."""
    passed = 0
    errors: list[str] = []
    try:
        node = parse(source)
    except Exception as exc:  # noqa: BLE001
        return False, 0, len(cases), [f"parse error: {exc}"]

    for idx, case in enumerate(cases):
        inp = case["input"]
        expected = case["output"]
        try:
            got = eval_node(node, x=inp, library=library)
        except Exception as exc:  # noqa: BLE001
            errors.append(f"case {idx} raised {type(exc).__name__}: {exc}")
            continue
        if got == expected:
            passed += 1
        else:
            errors.append(f"case {idx}: input={inp!r} expected={expected!r} got={got!r}")
    return passed == len(cases), passed, len(cases), errors
