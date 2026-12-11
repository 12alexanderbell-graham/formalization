import Closure.Bridge4Defs

/-! # A5 paper 4 bridges (writer W2): the least normalized determinant `ndmin`

`minNormalizedDet (latticeOf B)` equals reader A's and reader B's `ndmin`. The two sets of values coincide:
a nonzero sublattice of `latticeOf B` is free of finite rank with a basis of lattice vectors (its `finBasis`),
and conversely `r ≥ 1` independent lattice vectors are a `ℤ`-basis of their span; the covolume does not depend
on the basis (the change of basis is an integer matrix of determinant `±1`). -/

open QL QL.Common QL.Euclid QL.P04
open Module Submodule

namespace Bridge4.NdminAux

set_option linter.unusedSectionVars false
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma gram_basis_change {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℤ F}
    (b₁ b₂ : Basis ι ℤ W) :
    Matrix.gram ℝ (fun i => ((b₂ i : W) : F)) =
      Matrix.transpose ((b₁.toMatrix b₂).map (Int.cast : ℤ → ℝ)) * Matrix.gram ℝ (fun i => ((b₁ i : W) : F)) *
        (b₁.toMatrix b₂).map (Int.cast : ℤ → ℝ) := by
  ext a c
  have h : ∀ j, ((b₂ j : W) : F) = ∑ i, ((b₁.toMatrix b₂ i j : ℤ) : ℝ) • ((b₁ i : W) : F) := by
    intro j
    rw [← b₁.sum_toMatrix_smul_self b₂ j, Submodule.coe_sum]
    simp only [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  rw [Matrix.gram_apply, h a, h c]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.gram_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma det_toMatrix_sq {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℤ F}
    (b₁ b₂ : Basis ι ℤ W) : (((b₁.toMatrix b₂).det : ℤ) : ℝ) ^ 2 = 1 := by
  have h := congrArg Matrix.det (b₁.toMatrix_mul_toMatrix_flip b₂)
  rw [Matrix.det_mul, Matrix.det_one] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h' | h' <;> rw [h'] <;> norm_num

lemma det_gram_basis_eq {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℤ F}
    (b₁ b₂ : Basis ι ℤ W) :
    (Matrix.gram ℝ (fun i => ((b₂ i : W) : F))).det = (Matrix.gram ℝ (fun i => ((b₁ i : W) : F))).det := by
  rw [gram_basis_change b₁ b₂, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h1 : ((b₁.toMatrix b₂).map (Int.cast : ℤ → ℝ)).det = (((b₁.toMatrix b₂).det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det _).symm
  rw [h1]
  have := det_toMatrix_sq b₁ b₂
  linear_combination (Matrix.gram ℝ (fun i => ((b₁ i : W) : F))).det * this

lemma covolume_eq_of_basis {r : ℕ} {W : Submodule ℤ F} (b : Basis (Fin r) ℤ W) :
    covolume W = √(Matrix.gram ℝ (fun i => ((b i : W) : F))).det := by
  have : Module.Free ℤ W := Module.Free.of_basis b
  have : Module.Finite ℤ W := Module.Finite.of_basis b
  rw [covolume, dif_pos ⟨inferInstance, inferInstance⟩]
  congr 1
  have hr : finrank ℤ W = r := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin r ≃ Fin (finrank ℤ W) := finCongr hr.symm
  rw [det_gram_basis_eq (b.reindex e) (finBasis ℤ W)]
  have : (fun i => (((b.reindex e) i : W) : F)) = (fun i => ((b i : W) : F)) ∘ e.symm := by
    funext i; simp
  rw [this]
  have h2 : Matrix.gram ℝ ((fun i => ((b i : W) : F)) ∘ e.symm) =
      (Matrix.gram ℝ (fun i => ((b i : W) : F))).submatrix e.symm e.symm := by
    ext; simp [Matrix.gram_apply]
  rw [h2, Matrix.det_submatrix_equiv_self]

lemma latticeRank_eq_of_basis {r : ℕ} {W : Submodule ℤ F} (b : Basis (Fin r) ℤ W) :
    latticeRank W = r := by
  rw [latticeRank, Module.finrank_eq_card_basis b, Fintype.card_fin]


lemma toSpace_ofLp {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : (toSpace v).ofLp i = (v i : ℝ) := by
  simp [toSpace, castPoint]

lemma toSpace_injective {n : ℕ} : Function.Injective (toSpace : (Fin n → ℚ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n)) := by
  intro x y h
  funext i
  have := congrArg (fun p : EuclideanSpace ℝ (Fin n) => p.ofLp i) h
  simpa [toSpace_ofLp] using this

lemma inner_toSpace {n : ℕ} (x y : Fin n → ℚ) :
    inner ℝ (toSpace x) (toSpace y) = ((∑ t, x t * y t : ℚ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [toSpace_ofLp, toSpace_ofLp]
  simp [mul_comm]

lemma sum_smul_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    ∑ j, z j • toSpace (B.col j) = toSpace (B.mulVec (fun j => (z j : ℚ))) := by
  simp_rw [← LinearMap.map_smul, ← map_sum]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma mem_latticeOf_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ latticeOf B ↔ ∃ z : Fin n → ℤ, x = toSpace (B.mulVec (fun j => (z j : ℚ))) := by
  rw [latticeOf, spannedLattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, sum_smul_col]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz, sum_smul_col]⟩

lemma toSpace_mem_latticeOf_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    toSpace v ∈ latticeOf B ↔ v ∈ ReaderLat4B.latticeSet B := by
  rw [mem_latticeOf_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, toSpace_injective hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]⟩

lemma det_gram_toSpace {n r : ℕ} (u : Fin r → Fin n → ℚ) :
    (Matrix.gram ℝ (fun i => toSpace (u i))).det = (((ReaderLat4B.gram u).det : ℚ) : ℝ) := by
  have : Matrix.gram ℝ (fun i => toSpace (u i)) = (ReaderLat4B.gram u).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rw [Matrix.gram_apply, inner_toSpace]
    rfl
  rw [this]
  exact ((Rat.castHom ℝ).map_det _).symm

lemma linIndep_int_iff_rat {n r : ℕ} (u : Fin r → Fin n → ℚ) :
    LinearIndependent ℤ u ↔ LinearIndependent ℚ u :=
  LinearIndependent.iff_fractionRing ℤ ℚ

lemma linIndep_toSpace_iff {n r : ℕ} (u : Fin r → Fin n → ℚ) :
    LinearIndependent ℤ (fun i => toSpace (u i)) ↔ LinearIndependent ℚ u := by
  rw [← linIndep_int_iff_rat]
  constructor
  · intro h
    exact LinearIndependent.of_comp toSpace h
  · intro h
    exact h.map' toSpace (LinearMap.ker_eq_bot.mpr toSpace_injective)


/-! ## The two sets of values -/

lemma normalizedDet_eq_ndOf {n r : ℕ} {W : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (b : Basis (Fin r) ℤ W)
    (u : Fin r → Fin n → ℚ) (hu : ∀ i, ((b i : W) : EuclideanSpace ℝ (Fin n)) = toSpace (u i)) :
    normalizedDet W = ReaderLat4B.ndOf u := by
  unfold normalizedDet
  rw [covolume_eq_of_basis b, latticeRank_eq_of_basis b]
  have : (fun i => ((b i : W) : EuclideanSpace ℝ (Fin n))) = fun i => toSpace (u i) := funext hu
  rw [this, det_gram_toSpace]
  unfold ReaderLat4B.ndOf
  rw [one_div]

lemma latticeOf_finite {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Module.Finite ℤ (latticeOf B) := by
  rw [Module.Finite.iff_fg]
  exact Submodule.fg_span (Set.finite_range _)

lemma ndSet_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    normalizedDet '' {W | W ≤ latticeOf B ∧ W ≠ ⊥} =
      {x | ∃ (r : ℕ) (u : Fin r → Fin n → ℚ), 0 < r ∧ (∀ i, u i ∈ ReaderLat4B.latticeSet B) ∧
        LinearIndependent ℚ u ∧ x = ReaderLat4B.ndOf u} := by
  ext x
  constructor
  · rintro ⟨W, ⟨hW, hne⟩, rfl⟩
    have := latticeOf_finite B
    have : IsNoetherian ℤ (latticeOf B) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
    have : Module.Finite ℤ W := Module.Finite.of_injective (Submodule.inclusion hW)
      (Submodule.inclusion_injective hW)
    have : Module.IsTorsionFree ℤ (EuclideanSpace ℝ (Fin n)) :=
      Module.IsTorsionFree.trans_faithfulSMul ℤ ℝ _
    have : Module.Free ℤ W := inferInstance
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
    let b := Module.finBasis ℤ W
    have hex : ∀ i, ∃ v, v ∈ ReaderLat4B.latticeSet B ∧
        ((b i : W) : EuclideanSpace ℝ (Fin n)) = toSpace v := by
      intro i
      obtain ⟨z, hz⟩ := (mem_latticeOf_iff B _).mp (hW (b i).2)
      exact ⟨_, ⟨z, rfl⟩, hz⟩
    choose u hu1 hu2 using hex
    refine ⟨finrank ℤ W, u, Module.finrank_pos, hu1, ?_, normalizedDet_eq_ndOf b u hu2⟩
    rw [← linIndep_toSpace_iff]
    have h := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    convert h using 1
    funext i
    exact (hu2 i).symm
  · rintro ⟨r, u, hr, hmem, hli, rfl⟩
    have hli' := (linIndep_toSpace_iff u).mpr hli
    refine ⟨span ℤ (Set.range fun i => toSpace (u i)), ⟨?_, ?_⟩, ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (toSpace_mem_latticeOf_iff B (u i)).mpr (hmem i)
    · intro h
      have h0 : toSpace (u ⟨0, hr⟩) ∈ span ℤ (Set.range fun i => toSpace (u i)) :=
        Submodule.subset_span ⟨_, rfl⟩
      rw [h, Submodule.mem_bot] at h0
      exact hli'.ne_zero ⟨0, hr⟩ h0
    · exact normalizedDet_eq_ndOf (Basis.span hli') u fun i => Basis.coe_span_apply hli' i

lemma latVec_transpose {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    ReaderLat4A.latVec (fun i j => B j i) z = B.mulVec (fun j => (z j : ℚ)) := by
  funext j
  simp [ReaderLat4A.latVec, Matrix.mulVec, dotProduct, mul_comm]

lemma ndmin_A_eq_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    ReaderLat4A.ndmin (fun i j => B j i) = ReaderLat4B.ndmin B := by
  unfold ReaderLat4A.ndmin ReaderLat4B.ndmin
  congr 1
  ext x
  constructor
  · rintro ⟨r, Z, hr, hli, rfl⟩
    exact ⟨r, fun j => ReaderLat4A.latVec (fun i j => B j i) (Z j), hr,
      fun i => ⟨Z i, latVec_transpose B (Z i)⟩, hli, rfl⟩
  · rintro ⟨r, u, hr, hmem, hli, rfl⟩
    choose Z hZ using hmem
    have hu : u = fun j => ReaderLat4A.latVec (fun i j => B j i) (Z j) := by
      funext j
      rw [hZ j, latVec_transpose]
    subst hu
    exact ⟨r, Z, hr, hli, rfl⟩

end Bridge4.NdminAux

namespace Bridge4

open Bridge4.NdminAux

theorem ndmin_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4A.ndmin (fun i j => B j i) := by
  rw [ndmin_A_eq_B]
  unfold minNormalizedDet ReaderLat4B.ndmin
  rw [ndSet_eq]

theorem ndmin_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4B.ndmin B := by
  unfold minNormalizedDet ReaderLat4B.ndmin
  rw [ndSet_eq]

end Bridge4

#print axioms Bridge4.ndmin_A
#print axioms Bridge4.ndmin_B
