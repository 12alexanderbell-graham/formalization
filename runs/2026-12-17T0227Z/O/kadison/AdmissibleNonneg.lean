import Mathlib
import Readings.kadison

/-! # O62 preparation (run 2026-12-17T0227Z): an admissible constant of reader B's Theorem 1.2 is `≥ 0`.

Reader B's Corollary 1.3 quantifies over every `C` with `UniformCommutatorConstant C`. OpenAI's library proves the
hyperreflexivity bound for every `C ≥ 0` with a commutator estimate (`hyperreflexivity_of_spectralSteps_and_arveson`,
`arvesonDistanceFormula`, `spectralStepApproximation`), so a closure of B's reading needs `C ≥ 0` from admissibility.
Witness, in every universe: `K = ℓ²(ULift (Fin 2))`, `P = B(K)` as a von Neumann algebra, `Y = E₀₁`, `a` a rescaled
`E₀₀` (`[E₀₁, E₀₀] = -E₀₁ ≠ 0`, so `g_P(Y) > 0`), `h = 1`, `X = 1`: then `0 = ‖[Y⁽¹⁾, 1]‖ ≤ C g_P(Y) ‖1‖`. -/

namespace TargetO.KadisonBC

universe u

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `B(K)` as a von Neumann algebra. -/
noncomputable def topVNA : VonNeumannAlgebra K :=
  { (⊤ : StarSubalgebra ℂ (K →L[ℂ] K)) with
    centralizer_centralizer' := by
      ext x
      simp only [Set.mem_centralizer_iff, StarSubalgebra.coe_toSubalgebra, Subalgebra.coe_toSubsemiring,
        Subsemiring.coe_carrier_toSubmonoid, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk,
        StarSubalgebra.coe_top, Set.mem_univ, iff_true, forall_const]
      intro m hm
      exact (hm x).symm }

theorem mem_topVNA (a : K →L[ℂ] K) : a ∈ (topVNA : VonNeumannAlgebra K) := by
  show a ∈ (⊤ : StarSubalgebra ℂ (K →L[ℂ] K))
  exact StarSubalgebra.mem_top

theorem B_gP_bddAbove (P : VonNeumannAlgebra K) (Y : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ a ∈ P, ‖a‖ ≤ 1 ∧ r = ‖Y * a - a * Y‖} := by
  refine ⟨‖Y‖ + ‖Y‖, ?_⟩
  rintro r ⟨a, -, ha, rfl⟩
  calc ‖Y * a - a * Y‖ ≤ ‖Y * a‖ + ‖a * Y‖ := norm_sub_le _ _
    _ ≤ ‖Y‖ * ‖a‖ + ‖a‖ * ‖Y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖Y‖ * 1 + 1 * ‖Y‖ := by gcongr
    _ = ‖Y‖ + ‖Y‖ := by ring

/-- If `Y` does not commute with some `a ∈ P`, then `g_P(Y) > 0`. -/
theorem B_gP_pos (P : VonNeumannAlgebra K) (Y a : K →L[ℂ] K) (ha : a ∈ P) (hne : Y * a - a * Y ≠ 0) :
    0 < ReaderB.gP P Y := by
  set t : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)⁻¹
  have hpos : (0 : ℝ) < ‖a‖ + 1 := by positivity
  have ht0 : t ≠ 0 := inv_ne_zero (by exact_mod_cast hpos.ne')
  have hta : ‖t • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [inv_mul_le_iff₀ hpos]; linarith
  have hmem : ‖Y * (t • a) - (t • a) * Y‖ ∈ {r : ℝ | ∃ a ∈ P, ‖a‖ ≤ 1 ∧ r = ‖Y * a - a * Y‖} :=
    ⟨t • a, P.toStarSubalgebra.smul_mem ha t, hta, rfl⟩
  have hval : Y * (t • a) - (t • a) * Y = t • (Y * a - a * Y) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  have h0 : 0 < ‖Y * (t • a) - (t • a) * Y‖ := by
    rw [hval, norm_pos_iff]; exact smul_ne_zero ht0 hne
  exact lt_of_lt_of_le h0 (le_csSup (B_gP_bddAbove P Y) hmem)

theorem B_amplify_one_apply {h : ℕ} (ξ : ReaderB.Pow2 K h) :
    ReaderB.amplify (1 : Matrix (Fin h) (Fin h) (K →L[ℂ] K)) ξ = ξ := by
  ext i
  simp [ReaderB.amplify, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- An admissible constant of reader B's Theorem 1.2 is nonnegative. -/
theorem admissible_nonneg {C : ℝ} (hC : ReaderB.UniformCommutatorConstant.{u} C) : 0 ≤ C := by
  classical
  let E := EuclideanSpace ℂ (ULift.{u} (Fin 2))
  let i0 : ULift.{u} (Fin 2) := ⟨0⟩
  let i1 : ULift.{u} (Fin 2) := ⟨1⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let Y : E →L[ℂ] E := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single i0 i1 (1 : ℂ))
  let a : E →L[ℂ] E := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single i0 i0 (1 : ℂ))
  have hne : Y * a - a * Y ≠ 0 := by
    simp only [Y, a, ← map_mul, ← map_sub]
    intro h
    have h' := (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective (h.trans (map_zero _).symm)
    have := congrArg (fun M => M i0 i1) h'
    simp [Matrix.mul_apply, Matrix.single_apply, h01, h01.symm] at this
  have hg := B_gP_pos (topVNA : VonNeumannAlgebra E) Y a (mem_topVNA a) hne
  have hb := hC E topVNA Y 1 le_rfl 1 (fun i j => mem_topVNA _)
  have hn : 0 < ‖ReaderB.amplify (1 : Matrix (Fin 1) (Fin 1) (E →L[ℂ] E))‖ := by
    rw [norm_pos_iff]
    intro h0
    let v : E := EuclideanSpace.single i0 1
    let ξ : ReaderB.Pow2 E 1 := (WithLp.equiv 2 _).symm (fun _ => v)
    have h1 := B_amplify_one_apply (K := E) ξ
    rw [h0, ContinuousLinearMap.zero_apply] at h1
    have := congrArg (fun z : ReaderB.Pow2 E 1 => z 0 i0) h1
    simp [ξ, v] at this
  by_contra hneg
  push Not at hneg
  have : C * ReaderB.gP topVNA Y * ‖ReaderB.amplify (1 : Matrix (Fin 1) (Fin 1) (E →L[ℂ] E))‖ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hg) hn
  exact absurd (hb.trans_lt this) (not_lt.mpr (norm_nonneg _))

end TargetO.KadisonBC

#print axioms TargetO.KadisonBC.admissible_nonneg
