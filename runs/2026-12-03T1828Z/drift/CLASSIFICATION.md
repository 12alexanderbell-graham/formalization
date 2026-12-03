# Pin drift: classification of direct differences (run 2026-12-03T1828Z)

Reports of `drift.yml` run 47210802253 (Readings.radial, Readings.selfsimilar, Readings.qacparity; files in `ci/`).
Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`. The readings and every closure also compile at OpenAI's
pin (`compile_closure.sh` with `PIN`, this run) and in the replays (external.yml runs 47200002573, 47207239965).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O147 radial | `Fintype.decidablePiFintype`, `ite` | kept | Lean core and decidability instances (subsingletons) |
| O147 radial | `SeminormedAddGroup.toESeminormedAddMonoid` | kept (presumed) | instance path for the norm/enorm of a seminormed group, missing at the pin under this name; the readings' norms are the same functions (the closures relating them to the frozen statements compile at the pin) |
| O148 selfsimilar | `instDecidableEqFin`, `instDecidableEqProd`, `ite` | kept | as above |
| O149 qacparity | `Decidable.decide`, `Fintype.decidablePiFintype`, `forall_prop_decidable`, `instDecidableAnd`, `instDecidableEqFin`, `instDecidableNot`, `ite` | kept | as above |
