import Closure.Bridge3Final

/-! Referee witnesses (run 2026-12-11T1028Z, paper 3 bridges). -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Ref3

/-- (W1) Reader A's Theorem A has no `1 ≤ n`; at `n = 0` reader A's advantage is `0` for every acceptance function,
so its success clause is vacuous (`0 < δ`), and its call bound `C · 0^7 · …` is `0`. -/
theorem advA_zero (p : ℕ) (B : Matrix (Fin 0) (Fin 0) ℚ) (τ : ℝ) (hτ : 0 < τ)
    (acc : (Fin 0 → Fin (2 ^ p)) → ℝ) : Bridge3.advA 0 p B τ acc = 0 := by
  unfold Bridge3.advA
  rw [Bridge3Final.gauss_A 0 τ hτ]
  have hs : ∀ k : Fin 0 → Fin (2 ^ p), {z : Fin 0 → ℝ | ∀ i, ReaderLat3A.gridRound p
      (Matrix.mulVec (ReaderLat3A.realMat B)⁻¹ z i) = (k i : ℕ)} = Set.univ := by
    intro k; ext z; simp
  simp only [hs, measure_univ, ENNReal.toReal_one, one_mul, zero_mul, pow_zero, inv_one, sub_self, abs_zero]

theorem callBound_zero (C δ : ℝ) : C * ((0 : ℕ) : ℝ) ^ 7 * δ⁻¹ * (Real.logb 2 (2 * ((0 : ℕ) : ℝ) / δ)) ^ 3 = 0 := by
  simp

/-- (W2) Reader A's Theorem B has no `2 ≤ q`; it follows from its other hypotheses (`ℓq = 0` makes the bound on `n`
negative). -/
theorem readerA_q_two (n k ℓq : ℕ) (C ξ L : ℝ) (hC : 0 < C) (hξ : 1 ≤ ξ) (hn : 2 ≤ n)
    (h : (n : ℝ) ≤ ξ * ((k : ℝ) * ℓq / L - C * Real.sqrt n)) : 2 ≤ 2 ^ ℓq := by
  rcases Nat.eq_zero_or_pos ℓq with h0 | hpos
  · subst h0
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
    have : ξ * ((k : ℝ) * ((0 : ℕ) : ℝ) / L - C * Real.sqrt n) < 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub]
      have : 0 < C * Real.sqrt n := mul_pos hC hsq
      nlinarith
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓq := Nat.pow_le_pow_right (by norm_num) hpos

/-- (W3) Theorem C: the frozen constant `C : ℝ` has no sign. A reader needs `0 < C`; with `C' = max |C| 1` each
hypothesis of a reader (with `C'`) gives the frozen one (with `C`). -/
theorem thmC_const (C : ℝ) :
    0 < max |C| 1 ∧ ∀ (N k q p : ℕ) (α γ L : ℝ), 2 ≤ q → 0 < α → 1 ≤ γ →
      (max |C| 1 ≤ N → C ≤ N) ∧
      (max |C| 1 * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N) → C * Real.sqrt N ≤ (q : ℝ) ^ ((k : ℝ) / N)) ∧
      (max |C| 1 * γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α →
        C * γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) ≤ 1 / α) ∧
      (max |C| 1 ≤ N → Real.logb 2 (max |C| 1 * N / α) ≤ p → Real.logb 2 (C * N / α) ≤ p) := by
  have hC1 : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  refine ⟨lt_of_lt_of_le one_pos (le_max_right _ _), fun N k q p α γ L hq hα hγ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; linarith
  · intro h
    have : C * Real.sqrt N ≤ max |C| 1 * Real.sqrt N := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
    linarith
  · intro h
    have hqpos : (0 : ℝ) < (q : ℝ) ^ ((k : ℝ) / N) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hx : 0 ≤ γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N) := by
      have := Real.sqrt_nonneg L; positivity
    have : C * (γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N)) ≤
        max |C| 1 * (γ * Real.sqrt L * (q : ℝ) ^ ((k : ℝ) / N)) := mul_le_mul_of_nonneg_right hC1 hx
    nlinarith
  · intro hN h
    by_cases hC0 : C = 0
    · subst hC0; simp
    have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
    have hpos : 0 < |C| * N / α := by
      have := abs_pos.2 hC0; positivity
    have habs : Real.logb 2 (C * N / α) = Real.logb 2 (|C| * N / α) := by
      have e : |C * N / α| = |C| * N / α := by
        rw [abs_div, abs_mul, abs_of_pos hα, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
      simp only [Real.logb]
      rw [← Real.log_abs (C * N / α), e]
    rw [habs]
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) hpos ?_) h
    have : |C| ≤ max |C| 1 := le_max_left _ _
    have hNα : 0 ≤ (N : ℝ) / α := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right this hNα

/-- (W4) Reader B's hypotheses of Theorem C (`hae`, `hci`, measurability) can all hold: `failC_B` and `condSIVP_B`
are not vacuous. Ω = (values of a) × ℝ^N, P = uniform ⊗ ν_α^N, z constant. -/
theorem readerB_hyps_satisfiable (N k q : ℕ) [NeZero q] (α : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ),
      Measurable a ∧ Measurable e ∧ Measurable z ∧
      (∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
        P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
          (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S) ∧
      (∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)), MeasurableSet S →
        P (a ⁻¹' {a0} ∩ z ⁻¹' T ∩ e ⁻¹' S) * P (a ⁻¹' {a0}) =
          P (a ⁻¹' {a0} ∩ z ⁻¹' T) * P (a ⁻¹' {a0} ∩ e ⁻¹' S)) := by
  refine ⟨(Fin N → Fin k → ZMod q) × (Fin N → ℝ), inferInstance,
    (PMF.uniformOfFintype (Fin N → Fin k → ZMod q)).toMeasure.prod
      (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α), inferInstance,
    Prod.fst, Prod.snd, fun _ => 0, measurable_fst, measurable_snd, measurable_const, ?_, ?_⟩
  · intro a0 S hS
    have : (Prod.fst ⁻¹' {a0} ∩ Prod.snd ⁻¹' S : Set ((Fin N → Fin k → ZMod q) × (Fin N → ℝ))) = {a0} ×ˢ S := by
      ext x; simp [Set.mem_prod]
    rw [this, Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    congr 2
    simp [ZMod.card]
  · intro a0 T S hS
    by_cases h0 : (0 : Fin N → Fin N → ℤ) ∈ T
    · have : ((fun _ => (0 : Fin N → Fin N → ℤ)) ⁻¹' T : Set ((Fin N → Fin k → ZMod q) × (Fin N → ℝ))) =
          Set.univ := by ext; simp [h0]
      rw [this, Set.inter_univ, mul_comm]
    · have : ((fun _ => (0 : Fin N → Fin N → ℤ)) ⁻¹' T : Set ((Fin N → Fin k → ZMod q) × (Fin N → ℝ))) =
          ∅ := by ext; simp [h0]
      rw [this]; simp

/-- (W5) Theorem A, frozen `C = 0`: `boundsA` gives the reader constant `C ln 2 = 0`, but readers need `0 < C`.
`ShortDual` is monotone in the radius, so the closure uses a larger constant. -/
theorem shortDual_mono {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (r r' : ℝ) (d : RatVector n) (h : ShortDual B r d)
    (hr : r ≤ r') : ShortDual B r' d := ⟨h.1, h.2.1, h.2.2.trans hr⟩

end Ref3

#print axioms Ref3.advA_zero
#print axioms Ref3.callBound_zero
#print axioms Ref3.readerA_q_two
#print axioms Ref3.thmC_const
#print axioms Ref3.readerB_hyps_satisfiable
#print axioms Ref3.shortDual_mono
