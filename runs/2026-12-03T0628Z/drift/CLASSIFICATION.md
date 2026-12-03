# Pin drift: classification of direct differences (run 2026-12-03T0628Z)

Reports of `drift.yml` run 47024502305 (Readings.cubictorus, Readings.gausssum, Readings.smoothmodel; dispatched by
run 2026-12-03T0028Z and not classified until now), copied to `ci/`. Same rules as
`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked at
the pin).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O126 cubictorus | `ite`, `instDecidableEqFin` | kept | Lean core definition (toolchain 4.34.1 at the pin) and a decidability instance |
| O126 cubictorus | `Pi.normedAddCommGroup` | kept (presumed) | the sup norm on finite products, unchanged in meaning; moot for the closures, which compile at the pin in the replay (O-cubictorus run 47024499091 PASSED) |
| O127 gausssum | `dite`, `ite`, `instDecidableAnd` | kept | Lean core definitions and a decidability instance |
| O128 smoothmodel | `instDecidableEqFin` | kept | subsingleton |
