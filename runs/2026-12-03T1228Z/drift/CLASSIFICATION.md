# Pin drift: classification of direct differences (run 2026-12-03T1228Z)

Reports of `drift.yml` run 47126621132 (Readings.talagrand, Readings.percolation, Readings.diskmax; files in `ci/`).
Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`. The readings, the closures and the split closures
also compile at OpenAI's pin (`compile_closure.sh` with `PIN`, this run) and in the replays (external.yml run
47126571170).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O144 talagrand | `instDecidableEqFin`, `ite` | kept | Lean core and decidability instances (subsingletons) |
| O145 percolation | `dite`, `instDecidableEqFin` | kept | as above |
| O145 percolation | `InfSet.sInf` | kept (presumed) | class projection, fixed by name; as O138 in run 2026-12-03T1028Z's table |
| O145 percolation | `Set.Icc.instOne` | kept (presumed) | the element 1 of `Set.Icc 0 1` (`⟨1, _⟩`); the value is fixed, only the proof fields can differ |
| O146 diskmax | `SupSet.sSup` | kept (presumed) | class projection, as `InfSet.sInf` |
| O146 diskmax | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | `eLpNorm` generalized to extended seminormed monoids after the pin; as O70 and O142 |
| O146 diskmax | `instDecidableEqFin` | kept | as above |
