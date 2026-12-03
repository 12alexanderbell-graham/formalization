# Pin drift: classification of direct differences (run 2026-12-03T0228Z)

Reports of `drift.yml` run 47016630185 (Readings.conductivity, Readings.hypercone, Readings.coboundary; dispatched by
run 2026-12-03T0028Z), copied to `ci/`. Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same
meaning) or **changed** (closures must be re-checked at the pin).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O125 conductivity | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as for O70, O77 (`eLpNorm` generalized after the pin). Moot for the closures: every O125 closure module compiles at OpenAI's pin (`runs/2026-12-03T0228Z/density/pin_compile.log`) and the replay compiles them there |
| O125 conductivity | `instDecidableEqFin` | kept | subsingleton |
| O123 hyperbolic | `dite`, `ite`, `instDecidableEqFin` | kept | Lean core definitions (toolchain 4.34.1 at the pin) and a decidability instance |
| O124 coboundary | `ite`, `instDecidableNot` | kept | Lean core and a decidability instance |
| O124 coboundary | `InfSet.sInf`, `ZMod.instField` | kept (presumed) | as for O73 and O45 |
