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

Reports of `drift.yml` run 47062518269 (Readings.bicentral, Readings.harmonicdim, Readings.coulomb; this run).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O135 bicentral | `SupSet.sSup`, `ite` | kept (presumed) / kept | as for O73 and O45 (order-theoretic supremum instances); Lean core |
| O136 harmonicdim | `InfSet.sInf`, `Pi.normedAddCommGroup`, `instDecidableEqFin` | kept (presumed) / kept | as for O73, O45 and O126 above; a decidability instance |
| O137 coulomb | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as for O70, O77, O125 (`eLpNorm` generalized after the pin); moot: the closure compiles at the pin and the replay compiles it there |
| O137 coulomb | `Fintype.decidablePiFintype`, `instDecidableOr`, `ite` | kept | decidability instances and Lean core |
