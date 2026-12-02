import Readings.riesz
import ComparatorChallenges.RieszQuantitative

/-! # Target O, family O82 (scope document 081): Theorem 1.3 of readers A, B, C closed against the frozen statement
`OAI.RieszRectifiability.quantitative_higher_codimension_riesz_rectifiability` (run 2026-12-02T0428Z).

Links: admissible radii are the frozen ones (`ediam` of the support); `C⁻¹ r^n = r^n / C`; the readers' Radon
conditions contain the frozen `μ.Regular`; the readers' Riesz hypotheses are the frozen one plus integrability of the
truncation integrands (a stronger hypothesis), with reader C's indicator integral equal to the set integral over the
open set `{y | ε < dist x y}` and a real `C_R` read as `C_R.toNNReal`. Conclusion: reader A's Lipschitz map on the ball
subtype is the frozen one; readers B and C ask for a map on `ℝⁿ` Lipschitz on the ball with the image of the ball, given
by extending the frozen map by `0` off the ball. Reader A's uniform form allows `C_AD < 1`, where the hypothesis is
empty. -/

open MeasureTheory Metric Set OAI.RieszRectifiability
open scoped NNReal ENNReal

namespace TargetO.Riesz

variable {d : ℕ}

theorem ad_eq (n : ℕ) (C r : ℝ) : ENNReal.ofReal (C⁻¹ * r ^ n) = ENNReal.ofReal (r ^ n / C) := by
  rw [div_eq_inv_mul]

open Classical in
/-- Extend a map on the ball by `0`. -/
noncomputable def ext {n : ℕ} {r : ℝ} (g : ball (0 : Ambient n) r → Ambient d) : Ambient n → Ambient d :=
  fun y => if h : y ∈ ball (0 : Ambient n) r then g ⟨y, h⟩ else 0

theorem ext_lip {n : ℕ} {r : ℝ} {M : ℝ≥0} {g : ball (0 : Ambient n) r → Ambient d} (hg : LipschitzWith M g) :
    LipschitzOnWith M (ext g) (ball (0 : Ambient n) r) := by
  intro x hx y hy
  simp only [ext, dif_pos hx, dif_pos hy]
  exact hg ⟨x, hx⟩ ⟨y, hy⟩

theorem ext_image {n : ℕ} {r : ℝ} (g : ball (0 : Ambient n) r → Ambient d) :
    ext g '' ball (0 : Ambient n) r = range g := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, by simp [ext, hy]⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩; exact ⟨y, hy, by simp [ext, hy]⟩

/-! ## Reader A -/

theorem riesz_A {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ} (h : ReaderA.RieszBounded n μ C) :
    RieszL2BoundedWithConstant n C.toNNReal μ := by
  intro ε hε f hf
  obtain ⟨-, h1, h2⟩ := h f hf ε hε
  have he : truncated n μ ε f = ReaderA.hardTruncation n μ ε f := by
    funext x
    simp only [truncated, ReaderA.hardTruncation, ReaderA.farRegion, kernel, ReaderA.rieszKernel, dist_eq_norm]
  rw [he]
  exact ⟨h1, h2⟩

theorem ad_A {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ} (h : ReaderA.IsADRegular n μ C) :
    ADRegularWithConstant n C μ := by
  refine ⟨h.2.1, fun x hx r hr => ?_⟩
  have := h.2.2 x hx r hr
  rwa [ad_eq] at this

theorem closure_A_uniform (hF : type_of% @quantitative_higher_codimension_riesz_rectifiability) :
    type_of% @ReaderA.reading_main_uniform := by
  intro d n hd hn hnd C_AD C_R
  by_cases hC : 1 ≤ C_AD
  · obtain ⟨θ, hθ, M, hall⟩ := hF d n hd hn hnd C_AD hC C_R.toNNReal
    exact ⟨θ, hθ, M, fun μ hAD hR => hall μ hAD.1.2 (ad_A hAD) (riesz_A hR)⟩
  · exact ⟨1, one_pos, 0, fun μ hAD _ => absurd hAD.2.1 hC⟩

theorem closure_A_main (hF : type_of% @quantitative_higher_codimension_riesz_rectifiability) :
    type_of% @ReaderA.reading_main := by
  intro d n hd hn hnd μ C_AD C_R hAD hR
  obtain ⟨θ, hθ, M, hall⟩ := closure_A_uniform hF d n hd hn hnd C_AD C_R
  exact ⟨⟨C_AD, hAD⟩, θ, hθ, M, hall μ hAD hR⟩

/-! ## Reader B -/

theorem riesz_B {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ≥0} (h : ReaderB.RieszBounded d n C μ) :
    RieszL2BoundedWithConstant n C μ := by
  intro ε hε f hf
  obtain ⟨-, h1, h2⟩ := h f hf ε hε
  have he : truncated n μ ε f = ReaderB.R n μ ε f := by
    funext x
    simp only [truncated, ReaderB.R, kernel, ReaderB.K, dist_eq_norm]
  rw [he]
  exact ⟨h1, h2⟩

theorem ad_B {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ} (h : ReaderB.IsADRegular d n C μ) :
    ADRegularWithConstant n C μ := by
  refine ⟨h.2.1, fun x hx r hr => ?_⟩
  have := h.2.2 x hx r hr
  rwa [ad_eq] at this

theorem conc_B {n : ℕ} {μ : Measure (Ambient d)} {θ : ℝ} {M : ℝ≥0} (h : BallImageConclusion n μ θ M) :
    ReaderB.URWith d n θ M μ := by
  intro x hx r hr
  obtain ⟨g, hg, hm⟩ := h x hx r hr
  exact ⟨ext g, ext_lip hg, by rw [ext_image]; exact hm⟩

theorem closure_B_quant (hF : type_of% @quantitative_higher_codimension_riesz_rectifiability) :
    type_of% @ReaderB.readingMainQuantitative := by
  intro d n hd hn hnd C_AD hC C_R
  obtain ⟨θ, hθ, M, hall⟩ := hF d n hd hn hnd C_AD hC C_R
  exact ⟨θ, hθ, M, fun μ hAD hR => conc_B (hall μ hAD.1.2 (ad_B hAD) (riesz_B hR))⟩

theorem closure_B_main (hF : type_of% @quantitative_higher_codimension_riesz_rectifiability) :
    type_of% @ReaderB.readingMain := by
  intro d n hd hn hnd μ C_AD C_R hAD hR
  obtain ⟨θ, hθ, M, hall⟩ := closure_B_quant hF d n hd hn hnd C_AD hAD.2.1 C_R
  exact ⟨⟨C_AD, hAD⟩, θ, hθ, M, hall μ hAD hR⟩

/-! ## Reader C -/

theorem riesz_C {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ} (h : ReaderC.BoundedRiesz μ n C) :
    RieszL2BoundedWithConstant n C.toNNReal μ := by
  intro ε hε f hf
  obtain ⟨-, h1, h2⟩ := h f hf ε hε
  have he : truncated n μ ε f = ReaderC.truncRiesz μ n ε f := by
    funext x
    simp only [truncated, ReaderC.truncRiesz, kernel, ReaderC.kern]
    have hm : MeasurableSet {z : Ambient d | ε < dist x z} :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
    exact (integral_indicator hm).symm
  rw [he]
  exact ⟨h1, h2⟩

theorem ad_C {n : ℕ} {μ : Measure (Ambient d)} {C : ℝ} (h : ReaderC.IsAhlforsDavid μ n C) :
    ADRegularWithConstant n C μ := by
  refine ⟨h.1, fun x hx r hr => ?_⟩
  have := h.2 x hx r hr
  rwa [ad_eq] at this

theorem closure_C (hF : type_of% @quantitative_higher_codimension_riesz_rectifiability) :
    type_of% @ReaderC.reading_theorem_1_3 := by
  intro d n C_AD C_R hd hn hnd
  by_cases hC : 1 ≤ C_AD
  · obtain ⟨θ, hθ, M, hall⟩ := hF d n hd hn hnd C_AD hC C_R.toNNReal
    refine ⟨θ, M, hθ, fun μ hreg hAD hR x hx r hr => ?_⟩
    obtain ⟨g, hg, hm⟩ := hall μ hreg (ad_C hAD) (riesz_C hR) x hx r hr
    exact ⟨ext g, ext_lip hg, by rw [ext_image]; exact hm⟩
  · exact ⟨1, 0, one_pos, fun μ _ hAD _ => absurd hAD.1 hC⟩

end TargetO.Riesz

#print axioms TargetO.Riesz.closure_A_main
#print axioms TargetO.Riesz.closure_A_uniform
#print axioms TargetO.Riesz.closure_B_main
#print axioms TargetO.Riesz.closure_B_quant
#print axioms TargetO.Riesz.closure_C
