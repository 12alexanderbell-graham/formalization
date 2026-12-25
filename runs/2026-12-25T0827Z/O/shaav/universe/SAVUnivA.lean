import Closure.ShaAVMainA
import Closure.SAVUnivAssembly

/-!
# ShaAV: reader A's claim at every universe, from OpenAI's `SAV.main` (row O176)

Run 2026-12-25T0827Z. Run 2026-12-23T0627Z's `ShaAVMainA.readerA_claim0` (reader A's claim at universe `0`, from OpenAI's
frozen `SAV.main` with no bridge) and this run's `SAVUniv.reading_univ_of_claim0` (universe `0` ⟹ every universe).
**`readerA_claim_univ`** has exactly the type of `ReaderShaAVA.reading_shaav_finite`.
-/

universe u

namespace SAVUnivA

/-- **Reader A's ShaAV claim at every universe, from OpenAI's frozen `SAV.main`.** -/
theorem readerA_claim_univ : type_of% @ReaderShaAVA.reading_shaav_finite.{u} :=
  SAVUniv.reading_univ_of_claim0.{u} ShaAVMainA.readerA_claim0

end SAVUnivA

#print axioms SAVUnivA.readerA_claim_univ
