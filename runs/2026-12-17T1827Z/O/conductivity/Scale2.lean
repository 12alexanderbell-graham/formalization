import Closure.ConductivityScale

/-!
# O125, reader A: transport of `H¹`, `H¹₀`, energies and `GoodOn` along `x ↦ s • x + c`
(run 2026-12-17T1827Z)
-/

namespace ScaleA

open ReaderA MeasureTheory Filter Topology Set GlueA
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem preimage_inv (s : ℝ) (hs : s ≠ 0) (c : E n) (V : Set (E n)) :
    aff s⁻¹ (-(s⁻¹ • c)) ⁻¹' (aff s c ⁻¹' V) = V := by
  ext y; simp [aff_inv s c hs]

theorem meas_pre (s : ℝ) (hs : s ≠ 0) (c : E n) {V : Set (E n)} (hV : MeasurableSet V) :
    MeasurableSet (aff s c ⁻¹' V) := (me s c hs).measurable hV

theorem isH1_comp (s : ℝ) (hs : s ≠ 0) (c : E n) {V : Set (E n)} (hV : MeasurableSet V)
    {u : E n → ℝ} {G : E n → E n} (h : IsH1 V u G) :
    IsH1 (aff s c ⁻¹' V) (u ∘ aff s c) (fun x => s • G (aff s c x)) := by
  refine ⟨memLp_comp s c hs hV h.1, (memLp_comp s c hs hV h.2.1).const_smul s, fun ψ hψ v => ?_⟩
  set ψ' : E n → ℝ := ψ ∘ aff s⁻¹ (-(s⁻¹ • c)) with hψ'
  have hψ't : IsTestFn V ψ' := by
    have := test_comp s⁻¹ (-(s⁻¹ • c)) (inv_ne_zero hs) hψ
    rwa [preimage_inv s hs c V] at this
  have hψe : ψ = ψ' ∘ aff s c := by funext x; simp [hψ', inv_aff s c hs]
  have hfd : ∀ x, fderiv ℝ ψ x v = s * fderiv ℝ ψ' (aff s c x) v := by
    intro x; rw [hψe, fderiv_comp_aff s c hψ't.1]
  have hw := h.2.2 ψ' hψ't v
  have i1 := integral_comp s c hs hV (fun y => s * (u y * fderiv ℝ ψ' y v))
  have i2 := integral_comp s c hs hV (fun y => s * (inner ℝ (G y) v * ψ' y))
  try simp only at i1 i2
  have l1 : ∫ x in aff s c ⁻¹' V, (u ∘ aff s c) x * fderiv ℝ ψ x v =
      ∫ x in aff s c ⁻¹' V, s * (u (aff s c x) * fderiv ℝ ψ' (aff s c x) v) := by
    congr 1; ext x; rw [hfd]; simp only [Function.comp]; ring
  have l2 : ∫ x in aff s c ⁻¹' V, inner ℝ (s • G (aff s c x)) v * ψ x =
      ∫ x in aff s c ⁻¹' V, s * (inner ℝ (G (aff s c x)) v * ψ' (aff s c x)) := by
    congr 1; ext x; rw [real_inner_smul_left, hψe]; simp only [Function.comp]; ring
  rw [l1, l2, i1, i2, integral_const_mul, integral_const_mul, hw]
  ring

theorem isH10_comp (s : ℝ) (hs : s ≠ 0) (c : E n) {V : Set (E n)} (hV : MeasurableSet V)
    {w : E n → ℝ} {Gw : E n → E n} (h : IsH10 V w Gw) :
    IsH10 (aff s c ⁻¹' V) (w ∘ aff s c) (fun x => s • Gw (aff s c x)) := by
  obtain ⟨h1, φ, hφ, t1, t2⟩ := h
  refine ⟨isH1_comp s hs c hV h1, fun k => φ k ∘ aff s c, fun k => test_comp s c hs (hφ k), ?_, ?_⟩
  · have e : ∀ k, φ k ∘ aff s c - w ∘ aff s c = (φ k - w) ∘ aff s c := fun k => rfl
    simp_rw [e]
    exact tendsto_comp s c hs hV
      (fun k => ((memLp_test (hφ k) _).sub h1.1).aestronglyMeasurable) t1
  · have e : ∀ k, gradient (φ k ∘ aff s c) - (fun x => s • Gw (aff s c x)) =
        s • ((gradient (φ k) - Gw) ∘ aff s c) := by
      intro k; funext x
      simp [gradient_comp_aff s c (hφ k).1, smul_sub]
    simp_rw [e]
    have := tendsto_comp s c hs hV
      (fun k => ((memLp_gradient_test (hφ k) _).sub h1.2.1).aestronglyMeasurable) t2
    have h2 := ENNReal.Tendsto.const_mul this (Or.inr ENNReal.coe_ne_top) (a := ‖s‖ₑ)
    simp only [mul_zero] at h2
    refine h2.congr (fun k => ?_)
    rw [eLpNorm_const_smul]

theorem energy_comp (s : ℝ) (hs : s ≠ 0) (c : E n) {V : Set (E n)} (hV : MeasurableSet V)
    (γ : E n → ℝ) (G H : E n → E n) :
    energy (aff s c ⁻¹' V) (γ ∘ aff s c) (fun x => s • G (aff s c x))
      (fun x => s • H (aff s c x)) = s * s * (jac (n := n) s).toReal * energy V γ G H := by
  unfold energy
  have i1 := integral_comp s c hs hV (fun y => s * s * (γ y * inner ℝ (G y) (H y)))
  try simp only at i1
  have l1 : ∫ x in aff s c ⁻¹' V, (γ ∘ aff s c) x *
      inner ℝ (s • G (aff s c x)) (s • H (aff s c x)) =
      ∫ x in aff s c ⁻¹' V, s * s * (γ (aff s c x) * inner ℝ (G (aff s c x)) (H (aff s c x))) := by
    congr 1; ext x; rw [real_inner_smul_left, real_inner_smul_right]; simp only [Function.comp]
    ring
  rw [l1, i1, integral_const_mul]
  ring

theorem goodOn_comp (s : ℝ) (hs : s ≠ 0) (c : E n) {V : Set (E n)} (hV : MeasurableSet V)
    {γa γb : E n → ℝ} (h : GoodOn V γa γb) :
    GoodOn (aff s c ⁻¹' V) (γa ∘ aff s c) (γb ∘ aff s c) := by
  intro u G hsol
  have hs0 : s⁻¹ ≠ 0 := inv_ne_zero hs
  have hU := meas_pre s hs c hV
  have hset := preimage_inv s hs c V
  have hPQ : ∀ y, aff s c (aff s⁻¹ (-(s⁻¹ • c)) y) = y := aff_inv s c hs
  have hQP : ∀ x, aff s⁻¹ (-(s⁻¹ • c)) (aff s c x) = x := inv_aff s c hs
  have hγ : ∀ γ : E n → ℝ, (γ ∘ aff s c) ∘ aff s⁻¹ (-(s⁻¹ • c)) = γ := fun γ => by
    funext y; simp [hPQ]
  have hk : s⁻¹ * s⁻¹ * (jac (n := n) s⁻¹).toReal ≠ 0 := by
    have := ENNReal.toReal_pos (jac_ne_zero (n := n) s⁻¹ hs0) (jac_ne_top (n := n) s⁻¹)
    positivity
  -- the pushed-forward solution
  have hsolV : IsWeakSolution V γa (u ∘ aff s⁻¹ (-(s⁻¹ • c))) (fun y => s⁻¹ • G (aff s⁻¹ (-(s⁻¹ • c)) y)) := by
    refine ⟨?_, fun φ Gφ hφ => ?_⟩
    · have := isH1_comp s⁻¹ hs0 (-(s⁻¹ • c)) hU hsol.1
      rwa [hset] at this
    · have h0 := hsol.2 _ _ (isH10_comp s hs c hV hφ)
      have := energy_comp s⁻¹ hs0 (-(s⁻¹ • c)) hU (γa ∘ aff s c) G (fun x => s • Gφ (aff s c x))
      rw [h0, mul_zero, hset, hγ] at this
      have e : (fun y => s⁻¹ • (fun x => s • Gφ (aff s c x)) (aff s⁻¹ (-(s⁻¹ • c)) y)) = Gφ := by
        funext y; simp [hPQ, smul_smul, inv_mul_cancel₀ hs]
      rw [e] at this
      exact this
  obtain ⟨u', G', hH, hE⟩ := h _ _ hsolV
  refine ⟨u' ∘ aff s c, fun x => s • G' (aff s c x), ?_, ?_⟩
  · have := isH10_comp s hs c hV hH
    refine isH10_congr this ?_ ?_
    · funext x; simp [hQP]
    · funext x; simp [hQP, smul_sub, smul_smul, mul_inv_cancel₀ hs]
  · intro v Gv hv
    have hvV : IsH1 V (v ∘ aff s⁻¹ (-(s⁻¹ • c))) (fun y => s⁻¹ • Gv (aff s⁻¹ (-(s⁻¹ • c)) y)) := by
      have := isH1_comp s⁻¹ hs0 (-(s⁻¹ • c)) hU hv
      rwa [hset] at this
    have hE' := hE _ _ hvV
    have e1 := energy_comp s⁻¹ hs0 (-(s⁻¹ • c)) hU (γa ∘ aff s c) G Gv
    have e2 := energy_comp s⁻¹ hs0 (-(s⁻¹ • c)) hU (γb ∘ aff s c) (fun x => s • G' (aff s c x)) Gv
    rw [hset, hγ] at e1 e2
    have e3 : (fun y => s⁻¹ • (fun x => s • G' (aff s c x)) (aff s⁻¹ (-(s⁻¹ • c)) y)) = G' := by
      funext y; simp [hPQ, smul_smul, inv_mul_cancel₀ hs]
    rw [e3] at e2
    rw [e1, e2] at hE'
    exact mul_left_cancel₀ hk hE'

end ScaleA
