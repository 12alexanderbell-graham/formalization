import Closure.HarmonicDimDivLib
import Closure.HarmonicLiouvilleLib
import Closure.LiouLiouville

/-!
# O136: the n = 16, k = 50000 readings closed from OpenAI's library (run 2026-12-10T0428Z)

The frozen claim `OAI.HarmonicCounterexample.MainClaim` is existential in `n` and `k`, so the three readings
that fix `n = 16`, `k = 50000` (the values the paper's construction uses) were closed only modulo
`MainClaimAt 16 50000`. OpenAI's library proves `main : MainClaim` (`OAI/Geometry/HarmonicGrowth/Main.lean:475`)
by exhibiting exactly these values: `refine ⟨16, 50000, F.metric, …⟩` with `F := constructedStream`. Its
ingredients are public, so `MainClaimAt 16 50000` is proved here from them, and the three readings close with
no named hypothesis (reader A with `EuclideanRankBoundA`, proved in run 2026-12-03T0828Z; readers B and C with
`divergenceFormBridge`, proved in run 2026-12-03T0628Z). This module imports the library, never the challenge
(`ClosureLib.lean` etc. are the earlier closures over the library's identical declarations).
-/

namespace HarmonicdimClosure

open OAI.HarmonicCounterexample OAI.HarmonicCounterexample.Construction

theorem mainClaimAt_16_50000 : MainClaimAt 16 50000 := by
  let F := constructedStream
  exact ⟨F.metric, F.geometry_main.1, F.ricci, F.geometry_main.2.1, F.geometry_main.2.2.1,
    fun i => F.harmonic (familyEmbedding i).1 (familyEmbedding i).2,
    F.harmonic_independent.comp familyEmbedding familyEmbedding.injective,
    fun i => F.harmonic_member (familyEmbedding i).1 (familyEmbedding i).2⟩

theorem liouvillePoly_lib : LiouvillePoly := by
  intro n k u hu hlap hg
  obtain ⟨q, hq, h⟩ := HarmonicMV.liouville_poly k n u ⟨hu, hlap⟩ hg
  exact ⟨q, hq, h⟩

theorem closure_A_reading_choices_16_50000_lib : type_of% @ReaderA.reading_choices_16_50000 :=
  closure_A_reading_choices_16_50000 (euclideanRankBoundA_of_liouville liouvillePoly_lib)
    mainClaimAt_16_50000

theorem closure_B_reading_n16_k50000_lib : type_of% @ReaderB.reading_n16_k50000 :=
  closure_B_reading_n16_k50000_uncond mainClaimAt_16_50000

theorem closure_C_reader_n16_k50000_lib : type_of% @ReaderC.reader_n16_k50000 :=
  closure_C_reader_n16_k50000_uncond mainClaimAt_16_50000

end HarmonicdimClosure

#print axioms HarmonicdimClosure.mainClaimAt_16_50000
#print axioms HarmonicdimClosure.closure_A_reading_choices_16_50000_lib
#print axioms HarmonicdimClosure.closure_B_reading_n16_k50000_lib
#print axioms HarmonicdimClosure.closure_C_reader_n16_k50000_lib
