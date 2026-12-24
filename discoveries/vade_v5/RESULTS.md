# Noether v5 Proof-Life Results — Autonomous Evolutionary Infinite Theorem Discovery

> **Honest Scientific Attribution:** Both newly discovered shifted 3-color laws — ordinary $R_3(x + 3y + 3c = z) = 93c + 94$ (`PROVED` in pure-kernel Lean 4.37.1) and distinct $WR_3(x + 3y + 3c = z) = 93c + 118$ (`BOUNDED` across 5 DRAT-certified shifts `c = 0..4`) — are labeled **`candidate-novel-unconfirmed`**. All 4 previously proved families (`13c+14`, `13c+22`, `42c+43`, `42c+58`) were explicitly excluded via `skip_species` so Proof-Life had to explore genuinely new territory.

## How Proof-Life Discovered This Autonomously

Executed in one command (`discoveries/vade_v5/evolve_spec.json`):

```bash
./bin/noether vade evolve \
  --spec=discoveries/vade_v5/evolve_spec.json \
  --out=discoveries/vade_v5/out \
  --narrate --persona=referee
```

### Strict Compute-Energy Conservation
- Global energy pool: **180,000 ms**
- Total spent across 15 ticks / 6 organisms: **28,681 ms**
- Final recycled reserve: **151,319 ms**
- Conservation check: `28,681 + 151,319 = 180,000 ms` (exact to the millisecond — zero reward hacking, zero energy created from nothing).

### Evolutionary Lineage (`out/genomes.json`)

| Genome | Generation | Equation ($3$ colors) | Outcome | Verified Evidence |
|---|---:|---|---|---|
| `g01_r3_1x_plus_3y_shift1` | 0 (seed) | $x + 3y + c = z$ (ordinary) | **EXTINCT** → parity adaptation | `c=0 -> 94`, `c=1` hit mod-3 obstruction (infinite) → spawned `g03` with `shift_step=3` |
| `g02_r3_2x_plus_2y_shift1` | 0 (seed) | $2x + 2y + c = z$ (ordinary) | **EXTINCT** (253 ms) | Hit cap (`LB >= 321`, infinite); unused energy recycled |
| **`g03_r3_1x_plus_3y_shift3`** | **1 (adapted)** | **$x + 3y + 3c = z$ (ordinary)** | **APEX PROVED (Lean 4)** | **Exact `94, 187, 280, 373, 466` → mined `93c + 94` → pure-kernel Lean 4 infinite proof!** |
| `g04_r3_2x_plus_3y_shift1` | 2 (mutant) | $2x + 3y + c = z$ (ordinary) | **EXTINCT** | Hit cap (`LB >= 701`); unused energy recycled |
| `g06_wr3_2x_plus_3y_shift1` | 2 (mutant) | $2x + 3y + c = z$ (distinct) | **EXTINCT** | Hit cap (`LB >= 701`); unused energy recycled |
| **`g05_wr3_1x_plus_3y_shift3`** | **2 (mutant)** | **$x + 3y + 3c = z$ (distinct)** | **BOUNDED (mined law)** | **Exact `118, 211, 304, 397, 490` → mined `93c + 118` (`c >= 0`); lift hit 120s cap, honestly kept `BOUNDED`** |

### Newly Proved Pure-Kernel Lean 4.37.1 Infinite Theorem

- **Theorem:** $\forall c \ge 0,\quad R_3(x + 3y + 3c = z) = 93c + 94$
- **File:** `out/r3_1x_plus_3y_shift3/infinite_lift/r3_1x_plus_3y_shift3_exact.lean` (252 KB)
- **Universal symbolic core:** **32 affine points, 182 triples** (double-verified by frozen `internal/drat` + `drat-trim`)
- **Zero `sorry`, zero `native_decide`, zero warnings**
- **Exact Lean 4 kernel axioms:** `[propext, Classical.choice, Quot.sound]`

## Independent Audit Command

```bash
./bin/noether vade audit \
  --ledger=discoveries/vade_v5/out/ledger.jsonl \
  --check-drat=true --cross-check=true --check-lean=true
```
