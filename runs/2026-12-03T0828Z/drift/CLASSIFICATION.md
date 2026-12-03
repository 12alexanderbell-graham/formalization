# Pin drift: classification of direct differences (run 2026-12-03T0828Z)

Report: `runs/2026-12-02T2028Z/drift/2026-12-02T1228Z_O_ar.md` (drift.yml run 46915593749, Readings.ar), left
"not classified" by run 2026-12-02T2028Z until O106's verdict. Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`.

| family (report) | definition | classification | reason |
|---|---|---|---|
| O106 ar | `Coalgebra.IsFrobenius.instFinite`, `Coalgebra.IsFrobenius.of_commSemiring` (missing at the pin) | kept | theorems (proofs of `Prop` instances): proof-irrelevant, no reading's meaning depends on which proof term an instance search finds; the readings and all closures compile at the pin (replay run 47082238667 compiled them there) |
| O106 ar | `Module.compHom` | kept | source identical in both Mathlibs (`Mathlib/Algebra/Module/RingHom.lean` line 57: action `f s • m`); the fingerprint differs only in proof fields |
| O106 ar | `ZMod.instField` | kept | a field structure on `ZMod p` extending the same commutative ring: the inverse in a field is unique, so every statement about the field operations has the same meaning |
