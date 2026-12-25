import Closure.FFBSDShaA
import Closure.FFUnivShaLower
import Closure.FFUnivFieldLower

/-!
# Reader A's Ш claim for FunctionFieldBSD at every universe (row O176)

Run 2026-12-25T0427Z, the end of piece (v4) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md` for reader A's Ш. For
a global function field `K : Type u` over a finite field `Fq` (reader A's hypotheses), `FFUniv.lower Fq K` gives the same
package at `Type` with `eK : K0 ≃+* K` and reader A's `hconst` (`Lowered.hconst`); the lowered abelian variety
`FFUniv.lowerAV eK A` has finite Ш by run 2027Z's `FFBSDShaA.reading_ffbsd_sha_A` (from OpenAI's frozen `TheoremA`),
and `FFUniv.finite_sha_of_lower` carries the finiteness back. **`reading_ffbsd_sha_A_univ`** is the statement of
`ReaderFFBSDA.reading_ffbsd_sha` at every universe.
-/

universe u

namespace FFBSDShaAUniv

/-- **Reader A's Ш claim for FunctionFieldBSD, at every universe, from OpenAI's frozen `TheoremA`.** Same statement as
`ReaderFFBSDA.reading_ffbsd_sha`. -/
theorem reading_ffbsd_sha_A_univ (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) :
    Finite (ReaderFFBSDA.Sha A) :=
  FFUniv.finite_sha_of_lower.{u, 0} (FFUniv.lower Fq K).eK A
    (FFBSDShaA.reading_ffbsd_sha_A (FFUniv.lower Fq K).Fq0 (FFUniv.lower Fq K).K0
      ((FFUniv.lower Fq K).hconst hconst) _)

end FFBSDShaAUniv
