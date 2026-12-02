# Pin drift: classification of direct differences (run 2026-12-02T2228Z)

Reports from `drift.yml` run 46987530831 (`only`: run 1628Z's and 2028Z's families), fetched with
`scripts/external/drift_fetch.sh`. Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same
meaning) or **changed** (closures must be re-checked).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O115 thompson | none | — | no direct difference |
| O116 torus | `MeasureTheory.Lp`, `Lp.instNorm`, `Lp.instNormedAddCommGroup`, `Pi.normedAddCommGroup` | kept (presumed) | the L^p space as an additive subgroup of a.e.-classes and its norm at both pins; construction path only (as O109's `Lp`, still unclassified there); the closures were also compiled at the pin by run 1628Z |
| O116 torus | `dite` | kept | Lean core |
| O113 ppt | `instDecidableEqFin` | kept | subsingleton (verdict waits for leanchecker) |
| O112 symplectic | `Pi.normedAddCommGroup`, `Prod.normedAddCommGroup` | kept (presumed) | as O70, O82, O90 (verdict waits for leanchecker) |
| O111 lattice | `Prod.normedAddCommGroup`, `ite` | kept (presumed) / kept | as above (verdict waits for its lines) |
| O117 sle | `ite` | kept | Lean core |
| O118 bernoulli | `InfSet.sInf`; `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as O73, O85, O94; as O70, O82, O90 |
| O119 trace | `Decidable.decide`, `instDecidableEqFin`, `instDecidableEqList`, `ite` | kept | Lean core and decidability instances |
| O114 ksat | — | **no report** | `Readings_pin.lean` failed under this repository's Mathlib (its shim re-declares `Measure.uniformOfFinset`); blocker line in `EXTERNAL_BLOCKERS.md` |
