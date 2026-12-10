# Control for `#closure_coverage` (run 2026-12-10T0028Z)

Core Lean only (no Mathlib), so it runs in seconds: `bash run.sh <path to scripts/external/coverage_check.lean>`.

Expected (and observed with the checker of this run):

| claim | closure | expected |
|---|---|---|
| R1 `∀ n, n + 0 = n` | `c1 : ∀ n, S n`, `S n := n + 0 = n` | closed (alias under a binder) |
| R2 | `c2` from the frozen `Frozen.F` | closed |
| R3 | `c3` and `c8 : W`, `W := Br → …` | NOT CLOSED, CONDITIONAL on `Br` (twice) |
| R4 | `c4` sorry; `c9 : X`, `X := (∀ n, 1 * n = n) ∧ True` | closed by c9 (conjunct after unfolding), c4 never |
| R5 `∀ n, n ≤ n + 1` | `c5 : ∀ n, T n`, `T n := n ≤ n + 2` (near miss) | NOT CLOSED |
| R6 section variable + implicit binder | `c6 : ∀ k {m}, U k m` | closed |
| R7 `∀ a b, a + b + 0 = a + b` | `c7 : ∀ a, V a`, `V a := ∀ b, S (a + b)` (nested aliases) | closed |

Checker of run 2026-12-09T2228Z on the same files: 1/7 (R1, R6, R7 missed; R4 had no c9 then). This run: 5/7, R3 and R5 not closed.
