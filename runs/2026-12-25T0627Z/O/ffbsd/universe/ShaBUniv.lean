import Closure.FFBSDShaB
import Closure.FFUnivShaBLower

/-!
# Reader B's Ш claim for FunctionFieldBSD at every universe (row O176)

Run 2026-12-25T0627Z. For reader B's curve `D : CurveData.{u}`, abelian variety `A` over `D.K` and local embeddings
`σ`, `FFUniv.lowerCurve D : CurveData.{0}` is the same curve at `Type` (`lowEC D : schemeLift.obj (lowC D) ≅ D.C`),
`FFUniv.lowerAVB D A` the same abelian variety over its function field and `FFUniv.sigmaLow D σ` the same embeddings;
their Ш is finite by run 2026-12-24T0427Z's `FFBSDShaB.reading_ffbsd_sha_B` (from OpenAI's frozen `TheoremA`), and
`FFUniv.finite_sha_of_lowerB` carries the finiteness back. **`reading_ffbsd_sha_B_univ`** is the statement of
`ReaderFFBSDB.reading_ffbsd_sha` at every universe.
-/

universe u

namespace FFBSDShaBUniv

/-- **Reader B's Ш claim for FunctionFieldBSD, at every universe, from OpenAI's frozen `TheoremA`.** Same statement as
`ReaderFFBSDB.reading_ffbsd_sha`. -/
theorem reading_ffbsd_sha_B_univ :
    ∀ (D : ReaderFFBSDB.CurveData.{u}) (A : ReaderFFBSDB.AbelianVariety D.K)
      (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x), Finite (ReaderFFBSDB.Sha D A σ) :=
  fun D A σ => FFUniv.finite_sha_of_lowerB.{u, 0} D A σ (FFBSDShaB.reading_ffbsd_sha_B _ _ _)

end FFBSDShaBUniv
