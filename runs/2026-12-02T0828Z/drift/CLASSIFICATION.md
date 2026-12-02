# Pin drift: classification of direct differences (run 2026-12-02T0828Z)

Reports from `drift.yml` runs 46832611155 (Readings.triremoval, dickman, tiling: O91–O93) and 46835887442
(Readings.taming, chromatic, heilbronn: O94–O96), fetched with `scripts/external/drift_fetch.sh` into `ci/`. Same rules
as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O91 dickman | `dite`, `ite`, `instDecidableAnd` | kept | Lean core `ite`/`dite` and decidability instances (subsingletons) |
| O92 tiling | none | — | |
| O93 triremoval | `dite`, `ite`, `forall_prop_decidable`, `instDecidableEqFin`, `instDecidableNot` | kept | as above; O93 has no closure yet |
| O94 heilbronn | `instDecidableAnd`, `instDecidableEqProd`, `instDecidableNot` | kept | as above |
| O94 heilbronn | `InfSet.sInf`, `SupSet.sSup` | kept (presumed) | class projections; the instances on ℝ are not direct differences (as O73, O85) |
| O95 taming | `IsNormableSpace` (inductive here, MISSING at the pin) | changed (availability) | a reading uses a notion the pin's Mathlib lacks, so that reading does not elaborate at the pin; O95 has no closure; a closure must either avoid it or be compiled under this repository's Mathlib with the frozen statement copied (the replay at the pin cannot import these readings) |
| O95 taming | `extDeriv`, `ContinuousLinearMap.bilinearComp`, `Prod.normedAddCommGroup`, `SupSet.sSup` | kept (presumed) | exterior derivative and bilinear composition fixed by name and statement; sup norm on products as O83; re-check if an O95 closure uses them |
| O96 chromatic | `forall_prop_decidable`, `instDecidableAnd`, `instDecidableEqFin`, `ite` | kept | Lean core and decidability |
| O96 chromatic | `instLinearOrderPNat` | kept (presumed) | the order on ℕ+ is the subtype order of ℕ at both pins |

No meaning change found for O91, O92 (whose closures exist): their drift is classified, so they become DONE when their
replays pass with closures and leanchecker 4/4. O95: availability change recorded (no closure depends on it).
