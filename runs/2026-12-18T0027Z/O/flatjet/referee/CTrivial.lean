import Mathlib
import Readings.FlatJetC

/-! # O83 flat-jet, reader C's `reading_abstract_first_sentence` is trivial (run 2026-12-18T0027Z)

Reader C stated the abstract's first sentence without its non-realizability clause ("yet no neighbourhood of the
origin admits a smooth isometric immersion"). Read alone, the reading holds for the Euclidean metric itself, so it
is not a reading of the abstract: a reader defect, recorded here as a Lean fact. Coverage of the abstract rests on
readers A and B (both read it as the corollary) and on C's `reading_cor_flat_jet`. -/

namespace TargetO.FlatJetRef

/-- The Euclidean metric `δ` satisfies reader C's abstract reading. -/
theorem C_abstract_trivial : type_of% @ReaderC.reading_abstract_first_sentence := by
  refine ⟨fun i j _ => if i = j then 1 else 0, ⟨fun i j => contDiffOn_const, fun p _ i j => ?_, fun p _ v hv => ?_⟩,
    fun α i j => ?_⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · simp [Fin.sum_univ_two]
    by_contra hle
    push_neg at hle
    have h0 : v 0 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    have h1 : v 1 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    exact hv (funext fun i => by fin_cases i <;> simp [h0, h1])
  · simp [ReaderC.partialOrder]

end TargetO.FlatJetRef

#print axioms TargetO.FlatJetRef.C_abstract_trivial
