# Pin drift: classification of direct differences (run 2026-12-02T0628Z)

Reports from `drift.yml` runs 46817255095 (Readings.riesz, isometric, symdomains) and 46819032672 (Readings.congruence,
riesz, symdomains, isometric, sqrtdeg, threshold), fetched with `scripts/external/drift_fetch.sh` into `ci/`. Same rules
as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`: **kept** (same meaning) or **changed** (closures must be re-checked).
The binding check of every closure is its replay at OpenAI's pin; drift only asks whether a reading meant, in this
repository's Mathlib, what it means at the pin.

| family (report) | definition | classification | reason |
|---|---|---|---|
| O86 congruence | none | — | |
| O87 sqrtdeg | `instDecidableEqFin`, `instDecidableNot`, `ite` | kept | Lean core `ite` and decidability instances (subsingletons) |
| O85 threshold | `instDecidableEqFin`, `instDecidableNot`, `ite` | kept | as above |
| O85 threshold | `InfSet.sInf` | kept (presumed) | projection of the class `InfSet`; the instance on ℝ is not a direct difference; as O73 in run 0028Z |
| O82 riesz | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | `eLpNorm` generalized to extended seminormed monoids after the pin; as O70 in run 0028Z |
| O83 isometric | `Pi.normedAddCommGroup`, `Prod.normedAddCommGroup`, `instDecidableEqFin` | kept (presumed) | sup norms on finite products, fixed by name; O83 has no closure (blocked) |
| O84 symdomains | `Pi.normedAddCommGroup` | kept (presumed) | as above; O84 has no closure |

No meaning change found. "Presumed" rows rest on judgment until the proof-erasing fingerprint (STATE 4g, earlier list)
exists. Note for O90 (triangular Hilbert, this run): this repository's `eLpNorm` is `∞` for functions that are not a.e.
strongly measurable; if the pin's is not, readers A and B of O90 differ in meaning only on such functions, and their
closure uses the frozen a.e. measurability of the maximal function, so it holds under either definition. Its drift
report (dispatched 07:1xZ for Readings.kervaire, lienard, trihilbert) is classified by the run that fetches it.

## Drift run 46830230501 (Readings.kervaire, lienard, trihilbert; this run's readings)

| family (report) | definition | classification | reason |
|---|---|---|---|
| O88 kervaire | none | — | |
| O89 lienard | none | — | |
| O90 trihilbert | `ite` | kept | Lean core |
| O90 trihilbert | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | as O70, O82; `MeasureTheory.eLpNorm` itself is not a direct difference |
