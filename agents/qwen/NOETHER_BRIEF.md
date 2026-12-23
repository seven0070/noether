# Noether brief for a coding model

Noether is a scientific programming language. A program is a sequence of statements. The checker, not the model, decides whether a program is valid and what status it earned.

## Statuses

- `PROVED`: an exact proof or a verified witness.
- `CERTIFIED`: an outward-rounded enclosure.
- `BOUNDED`: a finite exhaustive check. This is not an unbounded theorem.
- `CHECKED`: a runtime or floating-point check.
- `REFUTED`: a checked counterexample.
- `UNKNOWN`: no decisive proof.
- `INVALID`: the program did not parse, type-check, or run.

A finite check must stay `BOUNDED`. Do not call it `PROVED`.

## Small programs

```noe
let x = 2 + 2
println(x)
assert_eq(x, 4, "sum")
```

```noe
theorem sq_diff(a: Rat, b: Rat) { (a + b) * (a - b) == a^2 - b^2 } by poly
```

```noe
check n * n >= n for n in 1..12
```

```noe
check 2 + 2 == 5
```

`Rat` is an exact rational. `by poly` asks the checker to prove a polynomial identity. `check expr for n in lo..hi` is a finite check.

## Reply format

Return one Noether program inside a fenced block:

```noe
let x = 1
```

Do not claim a status. The checker reports the status.
