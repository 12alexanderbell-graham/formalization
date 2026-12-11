import Closure.Bridge2Defs
import Readings.Lat2D

/-! # A5 paper 2, reader D (Corollary 18.2): definitional bridges (proofs)

Run 2026-12-11T0628Z. Statements copied verbatim from `Bridge2DIface.lean`. Reader D works in
`EuclideanSpace ℝ (Fin n)` like the frozen definitions; the only real work is that `ℤ`-spans are integer
combinations and that `ℚ`-independence of `n` rational vectors in `ℚⁿ` is `ℝ`-independence of their casts
(determinants). -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2D

/-! ## Helpers -/

lemma D_toSpace_apply {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : (toSpace v) i = (v i : ℝ) := rfl

lemma D_sum_apply {n : ℕ} (B : RatMatrix n n) (c : Fin n → ℤ) (i : Fin n) :
    (∑ j, c j • toSpace (B.col j)) i = ∑ j, (B i j : ℝ) * (c j : ℝ) := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul, mul_comm]
  rfl

lemma D_colVec {n : ℕ} (V : RatMatrix n n) : ReaderLat2D.colVec V = fun j => toSpace (V.col j) := rfl

lemma D_linIndep {n : ℕ} (V : RatMatrix n n) :
    LinearIndependent ℚ V.col ↔ LinearIndependent ℝ (fun j => toSpace (V.col j)) := by
  have e : (fun j => toSpace (V.col j)) = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘
      (fun j => fun i => (Vᵀ.map (Rat.cast : ℚ → ℝ)) j i) := by
    funext j
    rfl
  rw [e, LinearMap.linearIndependent_iff _ (LinearEquiv.ker _)]
  have h1 : LinearIndependent ℚ V.col ↔ IsUnit Vᵀ := Matrix.linearIndependent_rows_iff_isUnit (A := Vᵀ)
  have h2 : LinearIndependent ℝ (fun j i => (Vᵀ.map (Rat.cast : ℚ → ℝ)) j i) ↔
      IsUnit (Vᵀ.map (Rat.cast : ℚ → ℝ)) :=
    Matrix.linearIndependent_rows_iff_isUnit (A := Vᵀ.map (Rat.cast : ℚ → ℝ))
  rw [h1, h2, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← Rat.cast_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, Rat.cast_ne_zero]

lemma D_setEq {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin n)) (P : Fin n → Prop) :
    {w | ∃ i, w = f i ∧ P i} = f '' {i | P i} := by
  ext w
  constructor
  · rintro ⟨i, rfl, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, rfl, h⟩

/-! ## The four bridges -/

theorem latD {n : ℕ} (B : RatMatrix n n) :
    ReaderLat2D.latticeOf B = (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) := by
  ext v
  simp only [ReaderLat2D.latticeOf, Set.mem_setOf_eq, SetLike.mem_coe, latticeOf,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext i
    rw [D_sum_apply, hz i]
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i => D_sum_apply B c i⟩

theorem lamD {n : ℕ} (B : RatMatrix n n) :
    ReaderLat2D.lam1 (ReaderLat2D.latticeOf B) = successiveMinimum (latticeOf B) 1 := by
  rw [ReaderLat2D.lam1, ReaderLat2D.succMin, successiveMinimum, latD]
  rfl

theorem gapD {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (d : ℚ) (hd : 0 < d) (ans : Bool) :
    (GapSVP n γ).IsSolution (B, d) ans ↔ ReaderLat2D.GapSVPCorrect γ B d ans := by
  show ((HasIndependentColumns B ∧ 0 < d ∧ successiveMinimum (latticeOf B) 1 ≤ d) → ans = true) ∧
    ((HasIndependentColumns B ∧ 0 < d ∧ γ * d < successiveMinimum (latticeOf B) 1) → ans = false) ↔ _
  rw [ReaderLat2D.GapSVPCorrect, lamD]
  simp only [hB, hd, true_and]
  cases ans <;> simp [not_le]

theorem filtD {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ : ℝ) (V : RatMatrix n n) :
    (MinimaFiltration n γ).IsSolution B V.col ↔
      ReaderLat2D.ApproxFiltration (ReaderLat2D.latticeOf B) (ReaderLat2D.colVec V) γ := by
  show (AreIndependentLatticeVectors B V.col ∧
    ∀ x ∈ latticeOf B, x ∈ Euclid.spanOfShort (fun i => toSpace (V.col i)) (γ * ‖x‖)) ↔ _
  simp only [AreIndependentLatticeVectors, Euclid.spanOfShort, ReaderLat2D.ApproxFiltration, D_colVec, latD,
    D_setEq, D_linIndep, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

end Bridge2D

#print axioms Bridge2D.latD
#print axioms Bridge2D.lamD
#print axioms Bridge2D.gapD
#print axioms Bridge2D.filtD
