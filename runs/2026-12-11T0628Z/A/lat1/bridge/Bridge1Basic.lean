import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1) bridges, writer W1: Gram matrices, isometries, duals, distances, the time bound

Run 2026-12-11T0628Z. Statements copied verbatim from `Bridge1Iface.lean`. -/

open QL QL.P01 Matrix

namespace Bridge1

/-! ## Helpers -/

/-- The quadratic form of a rational matrix, cast to `ℝ`. -/
lemma b1basic_quad_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (x : Fin m → ℚ) :
    (((x ⬝ᵥ M *ᵥ x : ℚ)) : ℝ) =
      (fun i => (x i : ℝ)) ⬝ᵥ (M.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun i => (x i : ℝ)) := by
  simp [dotProduct, mulVec]

/-- Hermitian over `ℚ` iff over `ℝ`. -/
lemma b1basic_herm_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    M.IsHermitian ↔ (M.map (Rat.cast : ℚ → ℝ)).IsHermitian := by
  simp only [IsHermitian.ext_iff, map_apply, star_trivial]
  exact forall_congr' fun i => forall_congr' fun j => Rat.cast_inj.symm

/-- Key lemma: a rational matrix is positive definite over `ℚ` iff its real cast is positive definite over `ℝ`. -/
theorem b1basic_posDef_rat_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    M.PosDef ↔ (M.map (Rat.cast : ℚ → ℝ)).PosDef := by
  constructor
  · intro hM
    have h1 := hM.isHermitian
    have h2 : ∀ x : Fin m → ℚ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x := by
      intro x hx; simpa using hM.dotProduct_mulVec_pos hx
    set MR := M.map (Rat.cast : ℚ → ℝ) with hMR
    have hherm : MR.IsHermitian := (b1basic_herm_iff M).1 h1
    have hpsd : MR.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hherm ?_
      intro x
      simp only [star_trivial]
      have hdense : DenseRange (fun (q : Fin m → ℚ) (i : Fin m) => (q i : ℝ)) :=
        DenseRange.piMap (fun _ => Rat.denseRange_cast)
      have hcont : Continuous (fun x : Fin m → ℝ => x ⬝ᵥ MR *ᵥ x) := by
        simp only [dotProduct, mulVec]
        fun_prop
      have hclosed : IsClosed {x : Fin m → ℝ | 0 ≤ x ⬝ᵥ MR *ᵥ x} :=
        isClosed_le continuous_const hcont
      refine hdense.induction_on (p := fun x : Fin m → ℝ => 0 ≤ x ⬝ᵥ MR *ᵥ x) x hclosed ?_
      intro q
      show 0 ≤ (fun i => (q i : ℝ)) ⬝ᵥ MR *ᵥ (fun i => (q i : ℝ))
      rw [hMR, ← b1basic_quad_cast]
      by_cases hq0 : q = 0
      · subst hq0; simp
      · exact_mod_cast (h2 q hq0).le
    have hunit : IsUnit MR := by
      have hU : IsUnit M := hM.isUnit
      rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
      rw [hMR, ← Rat.cast_det]
      exact hU.map (Rat.castHom ℝ)
    refine PosDef.of_dotProduct_mulVec_pos hherm ?_
    intro x hx
    rcases (hpsd.dotProduct_mulVec_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : star x ⬝ᵥ MR *ᵥ x = 0 := h.symm
      rw [hpsd.dotProduct_mulVec_zero_iff] at h0
      exact hx ((mulVec_injective_iff_isUnit.2 hunit) (by rw [h0, mulVec_zero]))
  · intro hR
    refine PosDef.of_dotProduct_mulVec_pos ((b1basic_herm_iff M).2 hR.isHermitian) ?_
    intro x hx
    have hx' : (fun i => (x i : ℝ)) ≠ 0 := by
      intro h; apply hx; funext i; have := congr_fun h i; simpa using this
    have := hR.dotProduct_mulVec_pos hx'
    simp only [star_trivial] at this ⊢
    rw [← b1basic_quad_cast] at this
    exact_mod_cast this

/-- The quadratic form as a double sum. -/
lemma b1basic_dot_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) :
    x ⬝ᵥ M *ᵥ y = ∑ i, ∑ j, x i * M i j * y j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma b1basic_GqA {m : ℕ} (G : Square m) : ReaderLat1A.Gq G = G.map (Int.cast : ℤ → ℚ) := rfl

lemma b1basic_symm {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (i j : Fin m) :
    (G.map (Int.cast : ℤ → ℚ)) i j = (G.map (Int.cast : ℤ → ℚ)) j i := by
  have := hG.isHermitian.apply j i
  simpa using this

lemma b1basic_isUnit_det {m : ℕ} (G : Square m) (hG : IsGramMatrix G) :
    IsUnit (G.map (Int.cast : ℤ → ℚ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (PosDef.isUnit hG)

lemma b1basic_mul_dualVector {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    G.map (Int.cast : ℤ → ℚ) *ᵥ dualVector G n = fun i => (n i : ℚ) := by
  unfold dualVector
  rw [mulVec_mulVec, mul_nonsing_inv _ (b1basic_isUnit_det G hG), one_mulVec]

lemma b1basic_dual_core {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    (∀ i, ∃ z : ℤ, (G.map (Int.cast : ℤ → ℚ) *ᵥ y) i = z) ↔ ∃ n, dualVector G n = y := by
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    have e : (fun i => (z i : ℚ)) = G.map (Int.cast : ℤ → ℚ) *ᵥ y := funext fun i => (hz i).symm
    unfold dualVector
    rw [e, mulVec_mulVec, nonsing_inv_mul _ (b1basic_isUnit_det G hG), one_mulVec]
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, by rw [b1basic_mul_dualVector G hG]⟩

/-- Reader A's form, for a symmetric matrix. -/
lemma b1basic_bil_eq {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y x : Fin m → ℚ) :
    ReaderLat1A.bil (ReaderLat1A.Gq G) y x = (G.map (Int.cast : ℤ → ℚ) *ᵥ y) ⬝ᵥ x := by
  rw [b1basic_GqA]
  simp only [ReaderLat1A.bil, dotProduct, mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [b1basic_symm G hG j i]
  ring

lemma b1basic_dot_eVec {m : ℕ} (w : Fin m → ℚ) (i : Fin m) : w ⬝ᵥ ReaderLat1A.eVec m i = w i := by
  simp [dotProduct, ReaderLat1A.eVec]

/-! ## 1. The Gram matrix of an integral lattice -/

theorem gram_A {m : ℕ} (G : Square m) : IsGramMatrix G ↔ ReaderLat1A.IsPosDefQ (ReaderLat1A.Gq G) := by
  rw [IsGramMatrix, posDef_iff_dotProduct_mulVec, ReaderLat1A.IsPosDefQ, b1basic_GqA, IsHermitian.ext_iff]
  simp only [star_trivial, ReaderLat1A.bil, ← b1basic_dot_eq_sum]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (h1 i j).symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (h1 i j).symm, h2⟩

theorem gram_B {m : ℕ} (G : Square m) : IsGramMatrix G ↔ ReaderLat1B.IntGram G := by
  rw [IsGramMatrix, b1basic_posDef_rat_iff, ReaderLat1B.IntGram, ReaderLat1B.Gr, Matrix.map_map]
  have : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
    funext z; simp
  rw [this]

/-! ## 2. Theorem 1.1: a lattice isometric to `ℤ^m`, and an orthonormal basis -/

theorem iso_B {m : ℕ} (G : Square m) :
    (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) ↔ ∃ V : Square m, IsUnit V ∧ Vᵀ * G * V = 1 := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
    have hBt : IsUnit Bᵀ.det := by rw [det_transpose]; exact hBd
    refine ⟨B⁻¹, isUnit_nonsing_inv_iff.2 hB, ?_⟩
    rw [transpose_nonsing_inv]
    calc (Bᵀ)⁻¹ * (Bᵀ * B) * B⁻¹ = ((Bᵀ)⁻¹ * Bᵀ) * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hBt, mul_nonsing_inv _ hBd, Matrix.one_mul]
  · rintro ⟨V, hV, h⟩
    have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
    have hVt : IsUnit Vᵀ.det := by rw [det_transpose]; exact hVd
    refine ⟨V⁻¹, isUnit_nonsing_inv_iff.2 hV, ?_⟩
    calc G = ((Vᵀ)⁻¹ * Vᵀ) * G * (V * V⁻¹) := by
          rw [nonsing_inv_mul _ hVt, mul_nonsing_inv _ hVd, Matrix.one_mul, Matrix.mul_one]
      _ = (Vᵀ)⁻¹ * (Vᵀ * G * V) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V⁻¹)ᵀ * V⁻¹ := by rw [h, Matrix.mul_one, transpose_nonsing_inv]

theorem iso_A {m : ℕ} (G : Square m) :
    (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) ↔ ∃ U : Square m, IsUnit U.det ∧ Uᵀ * G * U = 1 := by
  rw [iso_B]
  simp_rw [← Matrix.isUnit_iff_isUnit_det]

theorem isoOut_A {m : ℕ} (G U : Square m) :
    (IsUnit U ∧ Uᵀ * G * U = 1) ↔ (IsUnit U.det ∧ Uᵀ * G * U = 1) := by
  rw [← Matrix.isUnit_iff_isUnit_det]

/-! ## 3. Dual vectors, and the integers `b(y, e_i)` -/

theorem dual_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    y ∈ ReaderLat1A.dualSet (ReaderLat1A.Gq G) ↔ ∃ n, dualVector G n = y := by
  rw [← b1basic_dual_core G hG]
  simp only [ReaderLat1A.dualSet, Set.mem_setOf_eq, b1basic_bil_eq G hG]
  constructor
  · intro h i
    have hmem : ReaderLat1A.eVec m i ∈ ReaderLat1A.latSub m := by
      refine (AddMonoidHom.mem_range).2 ⟨fun j => if j = i then 1 else 0, ?_⟩
      funext j
      simp [ReaderLat1A.zqHom, ReaderLat1A.zq, ReaderLat1A.eVec]
    obtain ⟨z, hz⟩ := h _ hmem
    exact ⟨z, by rw [← hz, b1basic_dot_eVec]⟩
  · intro h x hx
    choose z hz using h
    obtain ⟨v, rfl⟩ := (AddMonoidHom.mem_range).1 hx
    refine ⟨∑ j, z j * v j, ?_⟩
    simp [ReaderLat1A.zqHom, ReaderLat1A.zq, dotProduct, hz]

theorem dual_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    ReaderLat1B.InDual G y ↔ ∃ n, dualVector G n = y :=
  b1basic_dual_core G hG y

theorem dualInj {m : ℕ} (G : Square m) (hG : IsGramMatrix G) : Function.Injective (dualVector G) := by
  intro a b h
  have h' := congrArg (fun y => G.map (Int.cast : ℤ → ℚ) *ᵥ y) h
  simp only [b1basic_mul_dualVector G hG] at h'
  funext i
  exact_mod_cast congr_fun h' i

theorem coords_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    ReaderLat1A.dualCoords (ReaderLat1A.Gq G) (dualVector G n) = n := by
  funext i
  simp only [ReaderLat1A.dualCoords, b1basic_bil_eq G hG, b1basic_dot_eVec, b1basic_mul_dualVector G hG,
    Rat.num_intCast]

theorem decPairing_B {m : ℕ} (G : Square m) (l : List ℕ) :
    ReaderLat1B.decPairing G l = (ReaderLat1B.decIntVec m l).map (dualVector G) := by
  rfl

/-! ## 5. Theorem 1.4 (b): distance less than `1/2` -/

lemma b1basic_sqrt_lt_half (s : ℚ) : s < 1 / 4 ↔ Real.sqrt (s : ℝ) < 1 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  constructor
  · intro h
    have : (s : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h
    norm_num at this ⊢; linarith
  · intro h
    have : (s : ℝ) < ((1 / 4 : ℚ) : ℝ) := by norm_num at h ⊢; linarith
    exact_mod_cast this

theorem dist_A {m : ℕ} (G : Square m) (t : Fin m → ℚ) (v : Fin m → ℤ) :
    squaredDistance G t v < 1 / 4 ↔ ReaderLat1A.nrm (ReaderLat1A.Gq G) (ReaderLat1A.zq v - t) < 1 / 2 := by
  rw [squaredDistance, form, ReaderLat1A.nrm, b1basic_sqrt_lt_half, b1basic_dot_eq_sum]
  rfl

theorem dist_B {m : ℕ} (G : Square m) (t : Fin m → ℚ) (v : Fin m → ℤ) :
    squaredDistance G t v < 1 / 4 ↔ ReaderLat1B.vnorm G ((fun i => (v i : ℚ)) - t) < 1 / 2 := by
  rw [squaredDistance, form, ReaderLat1B.vnorm, b1basic_sqrt_lt_half]
  rfl

/-! ## 9. The bound `T(m, β)` of (1.1), for `β = 64 κ` -/

theorem time_A (C m κ : ℕ) : runningTime C m κ = ReaderLat1A.TT C m (64 * κ) := by
  simp [runningTime, ReaderLat1A.TT, Real.rpow_natCast]

theorem time_B (C m κ : ℕ) : runningTime C m κ = ReaderLat1B.Tfun C m (64 * κ) := by
  simp [runningTime, ReaderLat1B.Tfun, Real.rpow_natCast]

end Bridge1

#print axioms Bridge1.gram_A
#print axioms Bridge1.gram_B
#print axioms Bridge1.iso_A
#print axioms Bridge1.iso_B
#print axioms Bridge1.isoOut_A
#print axioms Bridge1.dual_A
#print axioms Bridge1.dual_B
#print axioms Bridge1.dualInj
#print axioms Bridge1.coords_A
#print axioms Bridge1.decPairing_B
#print axioms Bridge1.dist_A
#print axioms Bridge1.dist_B
#print axioms Bridge1.time_A
#print axioms Bridge1.time_B
