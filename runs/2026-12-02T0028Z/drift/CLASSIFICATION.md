# Pin drift: classification of direct differences (run 2026-12-02T0028Z)

Each report in this folder lists the definitions a family's readings use directly whose fingerprint differs between
this repository's Mathlib and OpenAI's pin (Mathlib d13f23b). Each is classified here by reading the definition:
**kept** (same mathematical meaning; the difference is in an implementation, an instance path or a proof term inside
the value) or **changed** (the name means something else at the pin: the family's closures must be re-checked at the
pin before they count). The fingerprint follows proof terms that are not direct theorem applications, so proof-only
differences appear here; a proof-erasing fingerprint (MetaM `isProof`) would remove them and is the next refinement.

| family (report) | definition | classification | reason |
|---|---|---|---|
| O45 zerodiv (`zerodiv.md`) | `IsMulTorsionFree` | **changed** | unique roots (`∀ n ≠ 0, Injective (· ^ n)`) at the pin, commuting-roots form here; confirmed by the replay failure of job 140662988828; reader C's closures dropped from the replayed module |
| O45 zerodiv | `CategoryTheory.Aut`, `CategoryTheory.Aut.instMul`, `CategoryTheory.End.instMul` | kept | `Aut X` re-encoded from `X ≅ X` to a structure wrapping it, with the multiplication moved to new instances; reader B's closure `cs_B` through `Aut` replays at the pin (O-zerodiv PASSED) |
| O45 zerodiv | `ZMod.instField` | kept (presumed) | the field structure on `ZMod p`; not yet verified that only proofs differ |
| O67 sidorenko | `instDecidableEqFin` | kept | decidable equality on `Fin n`; any two `Decidable` instances are equal (subsingleton) |
| O68 barnette | `Set.Icc.instZero`, `Set.Icc.instOne` | kept (presumed) | the elements `0` and `1` of `[0,1]`; not yet verified that only the membership proofs differ |
| O68 barnette | `unitInterval.symm` | kept (presumed) | `t ↦ 1 − t` on `[0,1]`; not yet verified that only the membership proof differs |
| O69 immersion | none | — | |
| O72 ptf | `ite`, `Decidable.decide`, `instDecidableNot`, `instDecidableEqFin` | kept | Lean core definitions (toolchain 4.34.1 at the pin, 4.35.0 here); `if c then a else b` and `decide` mean the same; decidability instances are subsingletons |
| O70 lpdim | `ite` | kept | as above |
| O70 lpdim | `MeasureTheory.Lp`, `MeasureTheory.Lp.instNorm`, `SeminormedAddGroup.toESeminormedAddMonoid` (missing at the pin) | kept (presumed) | `eLpNorm` and `Lp` were generalized to extended seminormed monoids after the pin; for real-valued functions `Lp` is still the a.e.-classes with finite p-seminorm and `‖f‖ = (eLpNorm f p μ).toReal`; not yet verified mechanically |
| O73 sparsecut | `InfSet.sInf` | kept (presumed) | the projection of the class `InfSet`; not yet verified that only its elaborated form differs |
| O73 sparsecut | `instDecidableEqFin` | kept | subsingleton |
| O74 halving | `instDecidableAnd`, `instDecidableEqProd`, `instDecidableNot` | kept | decidability instances (subsingletons) |
| O75 burnside | `dite`, `instDecidableEqFin`, `instDecidableNot` | kept | Lean core definitions and decidability instances |
| O75 burnside | `ZMod.instField` | kept (presumed) | as for O45 |
| O75 burnside | `RingHomClass.toRingHom` | kept (presumed) | the coercion of a ring-hom-class map to a `RingHom`; used only in the readers' PAPER 2 statements, which have no frozen statement |
| O71 foulkes | `instDecidableEqFin` | kept | subsingleton |
