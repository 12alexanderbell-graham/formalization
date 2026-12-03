# Pin drift: classification of direct differences (run 2026-12-03T0828Z)

Report: `runs/2026-12-02T2028Z/drift/2026-12-02T1228Z_O_ar.md` (drift.yml run 46915593749, Readings.ar), left
"not classified" by run 2026-12-02T2028Z until O106's verdict. Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`.

| family (report) | definition | classification | reason |
|---|---|---|---|
| O106 ar | `Coalgebra.IsFrobenius.instFinite`, `Coalgebra.IsFrobenius.of_commSemiring` (missing at the pin) | kept | theorems (proofs of `Prop` instances): proof-irrelevant, no reading's meaning depends on which proof term an instance search finds; the readings and all closures compile at the pin (replay run 47082238667 compiled them there) |
| O106 ar | `Module.compHom` | kept | source identical in both Mathlibs (`Mathlib/Algebra/Module/RingHom.lean` line 57: action `f s • m`); the fingerprint differs only in proof fields |
| O106 ar | `ZMod.instField` | kept | a field structure on `ZMod p` extending the same commutative ring: the inverse in a field is unique, so every statement about the field operations has the same meaning |

Reports of `drift.yml` run 47092835006 (Readings.epni, Readings.vlasov, Readings.conjpoints; files in `ci/`).

| family (report) | definition | classification | reason |
|---|---|---|---|
| O141 epni | `Fintype.decidablePiFintype`, `instDecidableAnd`, `instDecidableEqFin`, `ite` | kept | Lean core and decidability instances (subsingletons) |
| O142 vlasov | `Pi.normedAddCommGroup`, `Pi.seminormedAddCommGroup`, `Pi.seminormedAddGroup`, `Prod.normedAddCommGroup`, `instDecidableEqFin` | kept (presumed) | sup norms on finite products, fixed by name; as O83 in run 2026-12-02T0628Z's table |
| O142 vlasov | `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | `eLpNorm` generalized to extended seminormed monoids after the pin; as O70 in run 2026-12-02T0028Z's table |
| O143 conjpoints | `CategoryTheory.End.group`, `CategoryTheory.End.monoid` | kept (presumed) | as O45 and O130 (fundamental-group instances; only reader statements excluded by scope document 358 use them) |
| O143 conjpoints | `Prod.normedAddCommGroup`, `instDecidableEqFin` | kept (presumed) | as above |
