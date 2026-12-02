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

## All 74 Readings modules of the manifest (CI run 46798081856, workflow `drift.yml`, reports in `ci/`)

Every direct difference of the 74 reports, by definition (number of families in brackets). None changes meaning except
`IsMulTorsionFree` (O45, above).

| definition | classification | reason |
|---|---|---|
| `instDecidableEqFin` (15), `instDecidableNot` (7), `instDecidableAnd` (5), `instDecidableEqProd` (3), `Nat.decEq` (2), `Fintype.decidablePiFintype` (1), `Decidable`, `Decidable.isTrue`, `Decidable.isFalse`, `Decidable.decide` (1 each) | kept | decidability (subsingletons) and Lean core |
| `ite` (10), `dite` (6), `And.casesOn` (2), `noConfusionTypeEnum`, `noConfusionEnum` (1 each) | kept | Lean core (toolchain 4.34.1 vs 4.35.0) |
| `SupSet.sSup` (13), `InfSet.sInf` (12) | kept (presumed) | projections of the classes `SupSet`/`InfSet`; the instances (which carry the meaning) are compared separately and do not appear as direct differences |
| `Group.FG` (3: boonehigman, oddkaplansky, finfty) | kept | here an abbreviation for `IsMulFG G` with `Group.fg_def : Group.FG G ↔ (⊤ : Subgroup G).FG`, which is the pin's class field |
| `Commute` (1) | kept | the same definition `SemiconjBy a b b`, moved to `Algebra/Group/Semigroup.lean` |
| `SeminormedAddGroup.toESeminormedAddMonoid` (3), `MeasureTheory.Lp`, `MeasureTheory.Lp.instNorm` (1 each) | kept (presumed) | as for O70 |
| `CategoryTheory.Aut`, `CategoryTheory.Aut.instMul`, `CategoryTheory.End.instMul` | kept | as for O45 |
| `ZMod.instField` (2), `RingHomClass.toRingHom`, `SubringClass.toNormedRing`, `Prod.normedAddCommGroup`, `NormedSpace.inclusionInDoubleDual`, `Set.Icc.instZero`, `Set.Icc.instOne`, `unitInterval.symm` (1 each) | kept (presumed) | instances and maps whose values are fixed by their names; differences not yet shown to be proof-only (next refinement: proof-erasing fingerprints) |
| `IsMulTorsionFree` (1: zerodiv) | **changed** | above |
