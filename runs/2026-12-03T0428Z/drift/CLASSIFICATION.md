# Pin drift: classification of direct differences (run 2026-12-03T0428Z)

Reports of `drift.yml` run 47034636559 (Readings.klinvariance, Readings.cannon, Readings.threemachine; dispatched by
run 2026-12-03T0228Z), copied here by `scripts/external/drift_fetch.sh`. Same rules as
`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked
at the pin).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O130 cannon | `CategoryTheory.End.instMul` (missing at the pin) | kept | as for O45 (`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`): the multiplication instance behind `Equiv.Perm`/`End` moved; reader readings use `G →* Equiv.Perm H3`, whose multiplication is composition in both versions. Moot for the closure: O-cannon (run 47034623274) compiled readings and closure at the pin and PASSED (leanchecker 4/4) |
| O130 cannon | `InfSet.sInf` | kept (presumed) | as for O73, O45, O124 |
| O129 klinvariance | `Polynomial.toLaurent`, `ite` | kept | `toLaurent` is the same ring map (definitional encoding only); `ite` is Lean core. O-klinvariance PASSED at the pin (run 47034623274, leanchecker 4/4) |
| O131 threemachine | `instDecidableEqFin`, `ite`, `noConfusionEnum`, `noConfusionTypeEnum` | kept | decidability instance (subsingleton) and Lean core / compiler-generated auxiliaries of enumeration types. O-threemachine PASSED at the pin (run 47034623274, leanchecker 4/4) |

No meaning-changing difference: no O129–O131 row returns to NOT DONE on drift.
