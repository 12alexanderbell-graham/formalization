import Closure.HarmonicDim
import Closure.HarmonicPolyBound

/-!
# `HarmonicPolyRankBound` (family `harmonicdim`, O136), run 2026-12-03T0828Z

Proves the closure's named bridge `HarmonicdimClosure.HarmonicPolyRankBound` (reader A's
`harmonicPolyDim n k ≤ euclideanDimension n k` for `n, k ≥ 1`) from the general rank bound
`HarmonicPolyBound.rank_span_le` (Cauchy-data uniqueness for harmonic polynomials), and closes reader
A's two abstract readings with no named hypothesis.
-/

namespace HarmonicdimClosure

open OAI.HarmonicCounterexample

theorem harmonicPolyRankBound : HarmonicPolyRankBound := fun n k hn hk =>
  HarmonicPolyBound.rank_span_le hn hk (ReaderA.harmonicPolys n k) fun _ hp => hp

theorem closure_A_reading_abstract_sentences12_without_tangent_cones_uncond :
    type_of% @ReaderA.reading_abstract_sentences12_without_tangent_cones :=
  closure_A_reading_abstract_sentences12_without_tangent_cones harmonicPolyRankBound

theorem closure_A_reading_abstract_sentence1_uncond :
    type_of% @ReaderA.reading_abstract_sentence1 :=
  closure_A_reading_abstract_sentence1 harmonicPolyRankBound

end HarmonicdimClosure

#print axioms HarmonicdimClosure.harmonicPolyRankBound
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentences12_without_tangent_cones_uncond
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentence1_uncond
