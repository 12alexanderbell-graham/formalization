import Mathlib
import Readings.borsuk
import ComparatorChallenges.BorsukNine
import Closure.BorsukLemmas

/-! # Target O, family O36 (a nine-dimensional counterexample to Borsuk's covering assertion): closures
(run 2026-12-10T1028Z).

Frozen statement (taken by name, never retyped): `OAI.BorsukNine.main_theorem` (`projectorSet` compact, inside
`traceOneSymmetric`, `Metric.diam = √2`, `¬ HasTenSmallCover`).
Transport (`Closure.BorsukLemmas`): `toE` (entries ↔ coordinates) maps each reader's `X` onto `projectorSet`;
reader A's Frobenius metric is carried isometrically; readers B/C's `sqrt (trace ((A - B) * (A - B)))` equals the
Euclidean distance on `X` (symmetric matrices, symmetry taken from the frozen `projectorSet ⊆ traceOneSymmetric`).
Dimension nine: `Y = phi '' projectorSet ⊆ ℝ⁹`, where `phi` preserves distances on the trace-one symmetric
hyperplane; a cover of `Y` pulls back to a cover of `projectorSet` with the same diameters. The attained pair
for reader B is `e₀e₀ᵀ, e₁e₁ᵀ`. -/

namespace TargetO.Borsuk

open OAI.BorsukNine Metric TargetO.BorsukLemmas

/-! ## Reader A -/

section A

open scoped Matrix.Norms.Frobenius

theorem closure_A_reading_main (frozen : type_of% @main_theorem) :
    type_of% @ReaderA.reading_main := by
  refine ⟨fun A hA => ?_, ?_, ?_, ?_⟩
  · have h := P_symm_trace frozen (mem_of_mem image_toE_A hA)
    exact ⟨Matrix.IsSymm.ext fun i j => h.1 j i, h.2⟩
  · rw [← image_fromE image_toE_A]
    exact frozen.1.image isometry_fromE.continuous
  · rw [← isometry_toE.diam_image, image_toE_A, frozen.2.2.1]
  · rintro ⟨C, hsub, hcov, hd⟩
    refine frozen.2.2.2 ⟨fun i => toE '' C i, fun i => ?_, ?_, fun i => ?_⟩
    · rw [← image_toE_A]; exact Set.image_mono (hsub i)
    · intro x hx
      rw [← image_toE_A] at hx
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hA)
      exact Set.mem_iUnion.2 ⟨i, A, hi, rfl⟩
    · rw [isometry_toE.diam_image]; exact hd i

end A

theorem closure_A_reading_dim_nine (frozen : type_of% @main_theorem) :
    type_of% @ReaderA.reading_dim_nine := by
  refine ⟨phi '' projectorSet, Y_bounded frozen, ?_, ?_⟩
  · rw [Y_diam frozen]; exact Real.sqrt_pos.2 two_pos
  · rintro ⟨C, hsub, hcov, hd⟩
    refine Y_no_cover frozen C hcov fun i => ?_
    rw [Set.inter_eq_left.2 (hsub i)]
    exact ediam_lt_of_diam_lt ((Y_bounded frozen).subset (hsub i)) (Real.sqrt_pos.2 two_pos)
      (Y_diam frozen ▸ hd i)

/-! ## Reader B -/

theorem closure_B_readingBorsukMain (frozen : type_of% @main_theorem) :
    type_of% @ReaderB.readingBorsukMain := by
  have hmem : ∀ {A}, A ∈ ReaderB.X → toE A ∈ projectorSet := fun hA => mem_of_mem image_toE_C hA
  refine ⟨?_, fun A hA => ?_, fun A hA B hB => ?_, ?_, ?_⟩
  · rw [XB_eq, ← image_fromE image_toE_C]
    exact frozen.1.image continuous_fromE
  · have h := P_symm_trace frozen (hmem hA)
    exact ⟨Matrix.IsSymm.ext fun i j => h.1 j i, h.2⟩
  · show Real.sqrt _ ≤ _
    rw [frob_eq_dist frozen (hmem hA) (hmem hB)]
    exact P_dist_le frozen (hmem hA) (hmem hB)
  · refine ⟨Matrix.vecMulVec ![1, 0, 0, 0] ![1, 0, 0, 0], ⟨_, by simp [Fin.sum_univ_four], rfl⟩,
      Matrix.vecMulVec ![0, 1, 0, 0] ![0, 1, 0, 0], ⟨_, by simp [Fin.sum_univ_four], rfl⟩, ?_⟩
    simp only [ReaderB.frobDist]
    congr 1
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  · rintro ⟨S, hsub, hcov, hr⟩
    refine frozen.2.2.2 ⟨fun i => toE '' S i, fun i => ?_, ?_, fun i => ?_⟩
    · rintro _ ⟨A, hA, rfl⟩; exact hmem (hsub i hA)
    · intro x hx
      rw [← image_toE_C] at hx
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hA)
      exact Set.mem_iUnion.2 ⟨i, A, hi, rfl⟩
    · obtain ⟨r, hr2, hrS⟩ := hr i
      refine lt_of_le_of_lt (diam_le_of_forall_dist_le (le_max_right r 0) ?_)
        (max_lt hr2 (Real.sqrt_pos.2 two_pos))
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rw [← frob_eq_dist frozen (hmem (hsub i hA)) (hmem (hsub i hB))]
      exact (hrS A hA B hB).trans (le_max_left _ _)

theorem closure_B_readingBorsukNine (frozen : type_of% @main_theorem) :
    type_of% @ReaderB.readingBorsukNine := by
  refine ⟨phi '' projectorSet, Y_bounded frozen, ?_, ?_⟩
  · rw [Y_diam frozen]; exact Real.sqrt_pos.2 two_pos
  · rintro ⟨S, hsub, hcov, hd⟩
    refine Y_no_cover frozen S hcov fun i => ?_
    rw [Set.inter_eq_left.2 (hsub i)]
    exact ediam_lt_of_diam_lt ((Y_bounded frozen).subset (hsub i)) (Real.sqrt_pos.2 two_pos)
      (Y_diam frozen ▸ hd i)

/-! ## Reader C -/

theorem closure_C_reading_X_compact_in_T (frozen : type_of% @main_theorem) :
    type_of% @ReaderC.reading_X_compact_in_T := by
  refine ⟨?_, fun A hA => ?_⟩
  · rw [← image_fromE image_toE_C]
    exact frozen.1.image continuous_fromE
  · have h := P_symm_trace frozen (mem_of_mem image_toE_C hA)
    exact ⟨Matrix.ext fun i j => h.1 j i, h.2⟩

theorem closure_C_reading_X_diam (frozen : type_of% @main_theorem) :
    type_of% @ReaderC.reading_X_diam := by
  rw [readingEDiam_eq ReaderC.readingFrob toE ReaderC.readingX fun A hA B hB =>
    frob_eq_dist frozen (mem_of_mem image_toE_C hA) (mem_of_mem image_toE_C hB), image_toE_C,
    P_ediam frozen]

theorem closure_C_reading_X_not_ten_cover (frozen : type_of% @main_theorem) :
    type_of% @ReaderC.reading_X_not_ten_cover := by
  rintro ⟨S, hcov, hS⟩
  have hmem : ∀ {A}, A ∈ ReaderC.readingX → toE A ∈ projectorSet := fun hA => mem_of_mem image_toE_C hA
  refine no_cover frozen (fun i => toE '' (S i ∩ ReaderC.readingX)) (fun i => ?_) ?_ (fun i => ?_)
  · rintro _ ⟨A, ⟨-, hA⟩, rfl⟩; exact hmem hA
  · intro x hx
    rw [← image_toE_C] at hx
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hA)
    exact Set.mem_iUnion.2 ⟨i, A, ⟨hi, hA⟩, rfl⟩
  · rw [← readingEDiam_eq ReaderC.readingFrob toE _ fun A hA B hB =>
      frob_eq_dist frozen (hmem hA.2) (hmem hB.2)]
    exact lt_of_le_of_lt (readingEDiam_mono _ Set.inter_subset_left) (hS i)

theorem closure_C_reading_dim_nine (frozen : type_of% @main_theorem) :
    type_of% @ReaderC.reading_dim_nine := by
  refine ⟨phi '' projectorSet, Y_bounded frozen, ?_, ?_⟩
  · rw [readingEDiam_dist, Y_ediam frozen]; exact ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 two_pos)
  · rintro ⟨S, hcov, hd⟩
    refine Y_no_cover frozen S hcov fun i => ?_
    refine lt_of_le_of_lt (ediam_mono Set.inter_subset_left) ?_
    rw [← readingEDiam_dist, ← Y_ediam frozen, ← readingEDiam_dist]
    exact hd i

end TargetO.Borsuk

#print axioms TargetO.Borsuk.closure_A_reading_main
#print axioms TargetO.Borsuk.closure_A_reading_dim_nine
#print axioms TargetO.Borsuk.closure_B_readingBorsukMain
#print axioms TargetO.Borsuk.closure_B_readingBorsukNine
#print axioms TargetO.Borsuk.closure_C_reading_X_compact_in_T
#print axioms TargetO.Borsuk.closure_C_reading_X_diam
#print axioms TargetO.Borsuk.closure_C_reading_X_not_ten_cover
#print axioms TargetO.Borsuk.closure_C_reading_dim_nine
