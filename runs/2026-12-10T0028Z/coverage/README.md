# Control for `#closure_coverage` (run 2026-12-10T0028Z)

Core Lean only (no Mathlib), so it runs in seconds: `bash run.sh <absolute path to a coverage_check.lean>`.
Run it on the NEW and on the PREVIOUS checker: the new one must close every claim the previous one closed
(this run's first fix closed R1/R6/R7 and lost R8, a regression seen on real data, O123, before the control had R8).

| claim | closure | expected |
|---|---|---|
| R1 `∀ n, n + 0 = n` | `c1 : ∀ n, S n`, `S n := n + 0 = n` | closed (alias under a binder) |
| R2 | `c2` from the frozen `Frozen.F` | closed |
| R3 | `c3` and `c8 : W`, `W := Br → …` | NOT CLOSED, CONDITIONAL on `Br` (twice) |
| R4 | `c4` sorry; `c9 : X`, `X := (∀ n, 1 * n = n) ∧ True` | closed by c9 (conjunct after unfolding), never by c4 |
| R5 `∀ n, n ≤ n + 1` | `c5 : ∀ n, T n`, `T n := n ≤ n + 2` (near miss) | NOT CLOSED |
| R6 section variable + implicit binder | `c6 : ∀ k {m}, U k m` | closed |
| R7 `∀ a b, a + b + 0 = a + b` | `c7 : ∀ a, V a`, `V a := ∀ b, S (a + b)` (nested aliases) | closed |
| R8 `Hyp 3`, `Hyp` a reading alias for a conjunction | `c10 : type_of% @R8` | closed |
| R9 `2 + 0 = 2 ∧ 0 + 2 = 2` | `c11 : (…) ∧ True` (a middle node of the conjunction tree) | closed |

Observed: checker of run 2026-12-09T2228Z 2/9 (R2, R8); this run's first fix (acb33c2d) 5/9 (lost R8);
final (this run) 7/9, R3 and R5 not closed.
