import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1) bridges, writer W2: Theorem 1.4 (a), a short full-rank set in the dual lattice -/

open QL QL.P01 Matrix

namespace Bridge1

section W2

variable {m : ℕ}

/-- The rational Gram matrix is symmetric. -/
lemma short_symm (G : Square m) (hG : IsGramMatrix G) :
    (G.map (Int.cast : ℤ → ℚ))ᵀ = G.map (Int.cast : ℤ → ℚ) := by
  have h := hG.isHermitian
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- The rational Gram matrix has unit determinant. -/
lemma short_detUnit (G : Square m) (hG : IsGramMatrix G) : IsUnit (G.map (Int.cast : ℤ → ℚ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit

/-- `G (G⁻¹ n) = n`. -/
lemma short_mulVec (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    G.map (Int.cast : ℤ → ℚ) *ᵥ dualVector G n = fun i => (n i : ℚ) := by
  unfold dualVector
  rw [mulVec_mulVec, mul_nonsing_inv _ (short_detUnit G hG), one_mulVec]

/-- Reader A's form is the frozen one. -/
lemma short_bil (G : Matrix (Fin m) (Fin m) ℚ) (x y : Fin m → ℚ) :
    ReaderLat1A.bil G x y = x ⬝ᵥ G *ᵥ y := by
  simp [ReaderLat1A.bil, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- `b(G⁻¹ n, x) = n ⬝ x`. -/
lemma short_pair (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) (x : Fin m → ℚ) :
    dualVector G n ⬝ᵥ G.map (Int.cast : ℤ → ℚ) *ᵥ x = (fun i => (n i : ℚ)) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, short_symm G hG, short_mulVec G hG]

/-- The rows `G⁻¹ Xᵢ` are linearly independent iff `det X ≠ 0`. -/
lemma short_linIndep (G X : Square m) (hG : IsGramMatrix G) :
    LinearIndependent ℚ (fun i => dualVector G (X i)) ↔ X.det ≠ 0 := by
  set Gq := G.map (Int.cast : ℤ → ℚ)
  set Xq := X.map (Int.cast : ℤ → ℚ)
  have hrow : (fun i => dualVector G (X i)) = (Xq * (Gq⁻¹)ᵀ).row := by
    funext i j
    simp [dualVector, Gq, Xq, mul_apply, mulVec, dotProduct, mul_comm]
  rw [hrow, linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det, det_mul, det_transpose,
    IsUnit.mul_iff, isUnit_iff_ne_zero (a := Xq.det)]
  have hinv : IsUnit Gq⁻¹.det := isUnit_nonsing_inv_det _ (short_detUnit G hG)
  have hcast : Xq.det = ((X.det : ℤ) : ℚ) := by
    exact (RingHom.map_det (Int.castRingHom ℚ) X).symm
  rw [hcast]
  exact ⟨fun h => by exact_mod_cast h.1, fun h => ⟨by exact_mod_cast h, hinv⟩⟩

/-- Every `G⁻¹ n` is in reader A's dual set. -/
lemma short_memA (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    dualVector G n ∈ ReaderLat1A.dualSet (ReaderLat1A.Gq G) := by
  intro x hx
  obtain ⟨v, rfl⟩ := hx
  refine ⟨∑ i, n i * v i, ?_⟩
  rw [short_bil]
  change dualVector G n ⬝ᵥ G.map (Int.cast : ℤ → ℚ) *ᵥ _ = _
  rw [short_pair G hG]
  simp [dotProduct, ReaderLat1A.zqHom, ReaderLat1A.zq]

/-- Every `G⁻¹ n` is in reader B's dual. -/
lemma short_memB (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    ReaderLat1B.InDual G (dualVector G n) := by
  intro i
  refine ⟨n i, ?_⟩
  change (G.map (Int.cast : ℤ → ℚ) *ᵥ dualVector G n) i = _
  rw [short_mulVec G hG]

end W2

theorem short_A {m : ℕ} (hm : 1 ≤ m) (G X : Square m) (hG : IsGramMatrix G) :
    IsShortDualSet G X ↔
      ReaderLat1A.IsFullRankIn (ReaderLat1A.dualSet (ReaderLat1A.Gq G)) (fun i => dualVector G (X i)) ∧
        ReaderLat1A.famNorm (ReaderLat1A.Gq G) (fun i => dualVector G (X i)) ≤ 12 * m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold IsShortDualSet ReaderLat1A.IsFullRankIn ReaderLat1A.famNorm
  rw [ciSup_le_iff (Finite.bddAbove_range _), short_linIndep G X hG]
  have hnorm : ∀ i, ReaderLat1A.nrm (ReaderLat1A.Gq G) (dualVector G (X i)) ≤ 12 * m ↔
      form G (dualVector G (X i)) (dualVector G (X i)) ≤ (12 * m) ^ 2 := by
    intro i
    rw [ReaderLat1A.nrm, Real.sqrt_le_iff, short_bil]
    change (0 : ℝ) ≤ 12 * m ∧ ((form G _ _ : ℚ) : ℝ) ≤ (12 * m) ^ 2 ↔ _
    constructor
    · rintro ⟨-, h⟩
      exact_mod_cast h
    · intro h
      exact ⟨by positivity, by exact_mod_cast h⟩
  simp only [hnorm]
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨⟨fun i => short_memA G hG _, hd⟩, hb⟩
  · rintro ⟨⟨-, hd⟩, hb⟩
    exact ⟨hd, hb⟩

theorem short_B {m : ℕ} (hm : 1 ≤ m) (G X : Square m) (hG : IsGramMatrix G) :
    IsShortDualSet G X ↔
      ReaderLat1B.FullRankDual G (fun i => dualVector G (X i)) ∧
        ReaderLat1B.famNorm G (fun i => dualVector G (X i)) ≤ 12 * (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold IsShortDualSet ReaderLat1B.FullRankDual ReaderLat1B.famNorm
  rw [ciSup_le_iff (Finite.bddAbove_range _), short_linIndep G X hG]
  have hnorm : ∀ i, ReaderLat1B.vnorm G (dualVector G (X i)) ≤ 12 * m ↔
      form G (dualVector G (X i)) (dualVector G (X i)) ≤ (12 * m) ^ 2 := by
    intro i
    rw [ReaderLat1B.vnorm, Real.sqrt_le_iff]
    change (0 : ℝ) ≤ 12 * m ∧ ((form G _ _ : ℚ) : ℝ) ≤ (12 * m) ^ 2 ↔ _
    constructor
    · rintro ⟨-, h⟩
      exact_mod_cast h
    · intro h
      exact ⟨by positivity, by exact_mod_cast h⟩
  simp only [hnorm]
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨⟨hd, fun i => short_memB G hG _⟩, hb⟩
  · rintro ⟨⟨hd, -⟩, hb⟩
    exact ⟨hd, hb⟩

end Bridge1

#print axioms Bridge1.short_A
#print axioms Bridge1.short_B
