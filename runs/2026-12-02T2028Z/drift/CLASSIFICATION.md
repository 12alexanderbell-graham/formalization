# Pin drift: classification of direct differences (run 2026-12-02T2028Z)

Reports from `drift.yml` runs 46915593749 (run 1228Z's families: Readings.mub, .crouzeix, .hyper, .ar, .ryser; files in
this folder) and 46855179166, 46859242124 (run 0828Z's families: Readings.matrixremoval, .markov, .kahnkalai,
.liphilbert; `ci2/`), fetched with `scripts/external/drift_fetch.sh`. Same rules as
`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O108 ryser | `instDecidableEqFin` | kept | subsingleton; the closures were also compiled at the pin |
| O107 mub | `instDecidableEqFin`, `instDecidableOr`, `ite` | kept | Lean core and decidability instances |
| O110 crouzeix | `instDecidableEqFin`, `instDecidableEqProd`, `ite` | kept | as above |
| O109 hyper | `ite` | kept | Lean core |
| O109 hyper | `MeasureTheory.Lp`, `MeasureTheory.Lp.instNormedAddCommGroup`, `PadicInt`, `PadicInt.instNormedCommRing`, `instCommRingPadicInt` (missing at the pin) | not classified | O109 has open lines; classify when its verdict is written (read whether only proofs and instance paths differ) |
| O106 ar | `Coalgebra.IsFrobenius.instFinite`, `Coalgebra.IsFrobenius.of_commSemiring` (missing at the pin), `Module.compHom`, `ZMod.instField` | not classified | O106 has a running line (O-tachikawa); classify with its verdict |
| O99 matrixremoval | `Decidable.decide`, `Nat.decLe`, `instDecidableAnd`, `instDecidableEqFin`, `instDecidableNot`, `ite` | kept | Lean core and decidability instances (subsingletons) |
| O99 matrixremoval | `InfSet.sInf` | kept (presumed) | class projection; as O73, O85, O94 |
| O101 markov | `instDecidableEqFin` | kept | subsingleton |
| O101 markov | `NormedSpace.inclusionInDoubleDual` | kept (presumed) | the canonical map x ↦ (f ↦ f x) into the bidual at both pins (fixed by its defining property `inclusionInDoubleDual_apply`); not verified that only the construction path differs |
| O98 kahnkalai | `InfSet.sInf`, `instDecidableEqFin`, `instDecidableNot`, `ite` | kept | as above |
| O102 liphilbert | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as O70, O82, O90 |
