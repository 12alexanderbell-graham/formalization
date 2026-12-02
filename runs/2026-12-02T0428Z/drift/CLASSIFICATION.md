# Pin drift: classification of direct differences (run 2026-12-02T0428Z)

Reports from `drift.yml` runs 46815216565 (Readings.entropy, Readings.naimark, Readings.hotspots) and 46815226412
(Readings.massaction, Readings.classicalon, Readings.cotype), copied to `ci/`. Same rules as
`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O78 entropy | none | — | |
| O76 naimark | none | — | |
| O79 massaction | none | — | |
| O80 classicalon | `dite`, `instDecidableAnd`, `instDecidableEqProd`, `Prod.instDecidableLE` | kept | Lean core `dite` (toolchain 4.34.1 at the pin) and decidability instances (subsingletons) |
| O81 cotype | `ite`, `instDecidableEqFin` | kept | Lean core and a decidability instance |
| O77 hotspots | `instDecidableEqFin` | kept | subsingleton |
| O77 hotspots | `InfSet.sInf`, `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as for O73 and O70 in run 0028Z's table |
| O77 hotspots | `Prod.normedAddCommGroup` | kept (presumed) | the sup norm on a product (reader C's plane `ℝ × ℝ`); not yet verified that only proofs differ; O77 has no closure yet |
