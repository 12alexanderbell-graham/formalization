# Pin drift: classification of direct differences (run 2026-12-03T1028Z)

Reports of `drift.yml` run 47078934444 (Readings.chobstruction, Readings.brenier, Readings.elasticity; dispatched by
run 2026-12-03T0628Z, not classified before), copied here by `scripts/external/drift_fetch.sh`. Same rules as
`runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked
at the pin). O129's readings were classified kept in `runs/2026-12-03T0428Z/drift/CLASSIFICATION.md` and are unchanged.

| family (report) | definition | classification | reason |
|---|---|---|---|
| O138 chobstruction | `InfSet.sInf` | kept (presumed) | as for O73, O45, O124, O130; O-chobstruction PASSED at the pin with this run's `BridgeB` module (run 47097126216, leanchecker 4/4) |
| O139 brenier | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as for O70, O77, O125, O133 (`eLpNorm` generalized to e-seminormed monoids after the pin; same norm); O-brenier PASSED at the pin (run 47078930178, leanchecker 4/4) |
| O140 elasticity | `Pi.normedAddCommGroup`, `Prod.normedAddCommGroup`, `SeminormedAddGroup.toESeminormedAddMonoid`, `instDecidableEqFin` | kept (presumed) | the sup norms of finite products (same norm), the e-seminormed generalization as above, a decidability instance (subsingleton); O-elasticity PASSED at the pin (run 47078930178); O140 stays NOT DONE on its named bridges |

No meaning-changing difference.
