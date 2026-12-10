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
| R10 `∀ n, n - n = 0` | `c12 : (∀ n, n * 1 = n) ↔ R10` (an equivalence with a true but NON-frozen statement) | NOT CLOSED, CONDITIONAL on the other side |
| R11 | `c13 : Frozen.F's statement ↔ R11` | closed |
| R12 `∀ α : Type u, …` | `c14` proves it only for `Type` | NOT CLOSED, UNIVERSE-SPECIALIZED |
| R13 `∀ α : Type u, …` | `c15` universe-polymorphic | closed |
| R14 | `c16` assumes `Frozen.G`, a sorry'd non-target theorem of the challenge | NOT CLOSED, CONDITIONAL |
| R15 (maintained copy only) | `c17` assumes `OtherFrozen.H`, the target of ANOTHER challenge module | NOT CLOSED, ELSEWHERE on `OtherFrozen.H` (closed at family level by `coverage_sweep.py` when H is a target of a line of the same family) |

Observed (14 claims; `checker_2228Z.lean` and `checker_acb33c2d.lean` are the earlier checkers, kept to rerun):
- checker of run 2026-12-09T2228Z: 9 "closed": R2, R8, R11, R13 rightly; R3, R10, R12, R14 WRONGLY (any `X ↔ claim`
  with X not frozen, universe specialisation, a sorry'd non-target challenge theorem taken as frozen); R1 only via
  `c13 : F ↔ R11` (unsound step; R1 is closed rightly by `c1`, which that checker did not see);
- this run's first fix (acb33c2d): 11, the same four wrong ones, R8 lost;
- final (this run): 9 = R1, R2, R4, R6, R7, R8, R9, R11, R13; none of R3, R5, R10, R12, R14.

The maintained control (run in CI before every dispatch) is `scripts/external/coverage_control/` (these cases plus R15); this folder is the record of the run.
