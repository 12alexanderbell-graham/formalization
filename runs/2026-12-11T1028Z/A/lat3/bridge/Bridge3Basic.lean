import Closure.Bridge3Defs

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

theorem indep_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : HasIndependentColumns B ↔ B.det ≠ 0 := by
  unfold HasIndependentColumns
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem b3basic_toSpace {n : ℕ} (d : Fin n → ℚ) : toSpace d = WithLp.toLp 2 (castv d) := rfl

theorem lattice_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3A.latticeOf B := by
  unfold latticeOf spannedLattice ReaderLat3A.latticeOf
  rw [Submodule.mem_span_range_iff_exists_fun, Set.mem_setOf_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : v = (∑ i, c i • toSpace (B.col i)).ofLp := by rw [hc]
    rw [this]
    ext i
    simp [Matrix.mulVec, dotProduct, b3basic_toSpace, castv, mul_comm, ReaderLat3A.realMat, WithLp.ofLp_sum]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply WithLp.ofLp_injective
    subst hc
    ext i
    simp [Matrix.mulVec, dotProduct, b3basic_toSpace, castv, mul_comm, ReaderLat3A.realMat, WithLp.ofLp_sum]

theorem lattice_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ latticeOf B ↔ v ∈ ReaderLat3B.latticeSet B :=
  lattice_A B v

theorem b3basic_dualB {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    ReaderLat3B.dualSet B = ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) := rfl

theorem b3basic_norm {n : ℕ} (v : Fin n → ℝ) : ‖WithLp.toLp 2 v‖ = ReaderLat3A.eNorm v := by
  rw [EuclideanSpace.norm_eq]
  simp [ReaderLat3A.eNorm, Real.norm_eq_abs, sq_abs]


theorem b3basic_lattice_image {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) =
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap) '' ReaderLat3A.latticeOf B := by
  ext x
  constructor
  · intro hx
    exact ⟨x.ofLp, (lattice_A B _).1 hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (lattice_A B w).2 hw

theorem b3basic_inner {n : ℕ} (v x : Fin n → ℝ) :
    (innerₗ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 v) (WithLp.toLp 2 x) = ReaderLat3A.dot v x := by
  rw [innerₗ_apply_apply, EuclideanSpace.inner_toLp_toLp]
  simp [ReaderLat3A.dot, dotProduct, mul_comm]

theorem dual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) := by
  unfold Euclid.dual
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.BilinForm.mem_dualSubmodule]
  unfold ReaderLat3A.dualLattice
  rw [Set.mem_setOf_eq]
  apply and_congr
  · show WithLp.toLp 2 v ∈ Submodule.span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) ↔ _
    rw [b3basic_lattice_image, Submodule.span_image, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, hyv⟩
      have : y = v := congrArg WithLp.ofLp hyv
      rwa [← this]
    · intro hv
      exact ⟨v, hv, rfl⟩
  · constructor
    · intro h x hx
      obtain ⟨z, hz⟩ := Submodule.mem_one.1 (h _ ((lattice_A B x).2 hx))
      refine ⟨z, ?_⟩
      rw [← b3basic_inner, ← hz]
      simp
    · intro h y hy
      obtain ⟨z, hz⟩ := h y.ofLp ((lattice_A B _).1 hy)
      refine Submodule.mem_one.2 ⟨z, ?_⟩
      have := b3basic_inner v y.ofLp
      simp only [WithLp.toLp_ofLp] at this
      rw [this, hz]
      simp

theorem dual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℝ) :
    WithLp.toLp 2 v ∈ Euclid.dual (latticeOf B) ↔ v ∈ ReaderLat3B.dualSet B := by
  rw [b3basic_dualB]
  exact dual_A B v

theorem b3basic_ne {n : ℕ} (d : Fin n → ℚ) : d ≠ 0 ↔ castv d ≠ 0 := by
  constructor
  · intro h h'
    apply h
    funext i
    have := congrFun h' i
    simpa [castv] using this
  · intro h h'
    apply h
    subst h'
    funext i
    simp [castv]

theorem shortDual_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3A.dualLattice (ReaderLat3A.latticeOf B) ∧ castv d ≠ 0 ∧
      ReaderLat3A.eNorm (castv d) ≤ r) := by
  unfold ShortDual
  rw [b3basic_toSpace, dual_A, b3basic_norm, b3basic_ne]

theorem shortDual_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r : ℝ) (d : RatVector n) :
    ShortDual B r d ↔ (castv d ∈ ReaderLat3B.dualSet B ∧ castv d ≠ 0 ∧ ReaderLat3B.euclid (castv d) ≤ r) := by
  rw [shortDual_A, b3basic_dualB]
  exact Iff.rfl

theorem probB (n : ℕ) : (1 - 2⁻¹ ^ n : ℝ) = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

theorem boundsA (C n : ℕ) (δ τ2 : ℚ) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((C * √n * Real.log (2 * n / δ) / √τ2 : ℝ) =
        ((C : ℝ) * Real.log 2) * Real.sqrt n * Real.logb 2 (2 * n / (δ : ℝ)) / Real.sqrt (τ2 : ℝ)) ∧
      ((⌊(C * n ^ 7 / δ * Real.log (2 * n / δ) ^ 3 : ℝ)⌋₊ : ℝ) ≤
        ((C : ℝ) * Real.log 2) * (n : ℝ) ^ 7 * (δ : ℝ)⁻¹ * (Real.logb 2 (2 * n / (δ : ℝ))) ^ 3) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  have hδ1' : (δ:ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hx : 2 ≤ 2 * (n:ℝ) / (δ:ℝ) := by
    rw [le_div_iff₀ hδ']; nlinarith
  have hL : 0 ≤ Real.log (2 * n / δ) := Real.log_nonneg (by linarith)
  refine ⟨?_, ?_⟩
  · rw [← Real.log_div_log]; field_simp
  · rw [← Real.log_div_log]
    have hA : 0 ≤ (C:ℝ) * n^7 / δ * Real.log (2 * n / δ)^3 := by positivity
    calc (⌊(C * n ^ 7 / δ * Real.log (2 * n / δ) ^ 3 : ℝ)⌋₊ : ℝ)
        ≤ C * n^7 / δ * Real.log (2 * n / δ)^3 := Nat.floor_le hA
      _ ≤ _ := by
        rw [show (C:ℝ) * Real.log 2 * n^7 * (δ:ℝ)⁻¹ * (Real.log (2 * n / δ) / Real.log 2)^3
          = (C * n^7 / δ * Real.log (2 * n / δ)^3) / (Real.log 2)^2 by field_simp]
        rw [le_div_iff₀ (by positivity)]
        have : Real.log 2 ^ 2 ≤ 1 := by nlinarith
        nlinarith

theorem digits_B {n p : ℕ} (g : Fin n → ZMod (2 ^ p)) : ReaderLat3B.gridBits n p g = digits p g := by
  unfold ReaderLat3B.gridBits digits
  rw [List.ofFn_mul]
  simp only [List.flatMap, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp]
    have hj : j < p := by simpa using h1
    have hp : 0 < p := by omega
    have e1 : (↑i * p + j) / p = ↑i := by
      rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, zero_add]
    have e2 : (↑i * p + j) % p = j := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp only [Fin.divNat, Fin.modNat, e1, e2, Fin.eta]

theorem digits_A {n p : ℕ} (k : Fin n → Fin (2 ^ p)) (pos : ℕ) (h : pos < n * p) :
    ReaderLat3A.gridInput n p k pos =
      (digits p (fun i => ((k i : ℕ) : ZMod (2 ^ p)))).getD (pos / p * p + (p - 1 - pos % p)) false := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp at h
    · exact h0
  have hq : pos / p < n := by rw [Nat.div_lt_iff_lt_mul hp]; exact h
  have hr : pos % p < p := Nat.mod_lt _ hp
  have hmd : (pos / p * p + (p - 1 - pos % p)) / p = pos / p := by
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]; simp
  have hmm : (pos / p * p + (p - 1 - pos % p)) % p = p - 1 - pos % p := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hml : pos / p * p + (p - 1 - pos % p) < n * p := by
    have h1 := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at h1
    generalize pos / p * p = a at *
    omega
  unfold ReaderLat3A.gridInput digits
  rw [dif_pos hq, List.getD_eq_getElem _ _ (by simpa using hml), List.getElem_ofFn]
  simp only [Fin.divNat, Fin.modNat, hmd, hmm]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (k _).isLt]

end Bridge3

#print axioms Bridge3.indep_det
#print axioms Bridge3.lattice_A
#print axioms Bridge3.lattice_B
#print axioms Bridge3.dual_A
#print axioms Bridge3.dual_B
#print axioms Bridge3.shortDual_A
#print axioms Bridge3.shortDual_B
#print axioms Bridge3.boundsA
#print axioms Bridge3.probB
#print axioms Bridge3.digits_B
#print axioms Bridge3.digits_A
