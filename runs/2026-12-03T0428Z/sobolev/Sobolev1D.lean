import Mathlib

/-!
# The one-dimensional Sobolev embedding `H¹(ℝ) ⊂ L^∞(ℝ)`

If `u, g ∈ L²(ℝ)` and `g` is the weak derivative of `u` (tested against smooth compactly
supported functions), then `u` is essentially bounded.

Route: with `G x = ∫₀ˣ g`, absolute-continuity integration by parts (`G` is absolutely continuous,
`G' = g` a.e. by Lebesgue differentiation) shows that `G` has weak derivative `g`; so `w = u - G`
has weak derivative `0`. The du Bois-Reymond lemma (`dbr`: every mean-zero test function is the
derivative of a test function, then the fundamental lemma
`ae_eq_zero_of_integral_contDiff_smul_eq_zero`) gives `u = c + G` a.e. Finally
`|c + G x| ≤ ∫ₓ^{x+1} |u| + ∫ₓ^{x+1} |g| ≤ (1 + ‖u‖₂²) + (1 + ‖g‖₂²)` (using `|a| ≤ 1 + a²`).
The complex statement reduces to real and imaginary parts.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace LTSobolev1D

lemma ii {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma exists_R {φ : ℝ → ℝ} (h : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t, R ≤ |t| → φ t = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 h.isCompact.isBounded
  have hm : R ≤ max R 0 := le_max_left R 0
  have hm' : 0 ≤ max R 0 := le_max_right R 0
  refine ⟨max R 0 + 1, by linarith, fun t ht => ?_⟩
  by_contra hne
  have h1 := hR (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
  linarith

lemma deriv_zero_of {φ : ℝ → ℝ} {R : ℝ} (hR : ∀ t, R ≤ |t| → φ t = 0) {t : ℝ}
    (ht : R < |t|) : deriv φ t = 0 := by
  have h : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
    exact hR s (le_of_lt hs)
  rw [h.deriv_eq]
  simp

lemma lt_abs_of_not_mem {R x : ℝ} (hn : x ∉ Ioc (-(R + 1)) (R + 1)) : R < |x| := by
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hn
  rw [lt_abs]
  rcases hn with h | h
  · right; linarith
  · left; linarith

/-- The primitive `G x = ∫₀ˣ g` of a locally integrable `g` has weak derivative `g`. -/
lemma primitive_weak {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR0 : 0 < R) (hR : ∀ t, R ≤ |t| → φ t = 0) :
    ∫ x, (∫ t in (0 : ℝ)..x, g t) * deriv φ x = -∫ x, g x * φ x := by
  have e1 : ∫ x, (∫ t in (0 : ℝ)..x, g t) * deriv φ x =
      ∫ x in (-(R + 1))..(R + 1), (∫ t in (0 : ℝ)..x, g t) * deriv φ x := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    intro x hx
    by_contra hn
    exact hx (by simp only [deriv_zero_of hR (lt_abs_of_not_mem hn), mul_zero])
  have e2 : ∫ x, g x * φ x = ∫ x in (-(R + 1))..(R + 1), g x * φ x := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    intro x hx
    by_contra hn
    exact hx (by simp only [hR x (le_of_lt (lt_abs_of_not_mem hn)), mul_zero])
  have hGac : AbsolutelyContinuousOnInterval (fun x => ∫ t in (0 : ℝ)..x, g t) (-(R + 1)) (R + 1) :=
    (ii hg _ _).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [mem_uIcc]; left; constructor <;> linarith)
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hφac : AbsolutelyContinuousOnInterval φ (-(R + 1)) (R + 1) :=
    h1.contDiffOn.absolutelyContinuousOnInterval
  have ibp := hGac.integral_mul_deriv_eq_deriv_mul hφac
  have hRp : φ (R + 1) = 0 := hR _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hRm : φ (-(R + 1)) = 0 := hR _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hRp, hRm, mul_zero, mul_zero, sub_zero, zero_sub] at ibp
  rw [e1, e2, ibp]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg] with x hx _
  rw [(hx 0).deriv]

/-- du Bois-Reymond: a locally integrable function with weak derivative `0` is a.e. constant. -/
lemma dbr {w : ℝ → ℝ} (hw : LocallyIntegrable w volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, w x * deriv φ x = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, w x = c := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hρc : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
  have hρs : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  have hρ1 : ∫ x, b.normed volume x = 1 := b.integral_normed
  have hρi : Integrable (b.normed volume) volume := b.integrable_normed
  refine ⟨∫ x, w x * b.normed volume x, ?_⟩
  set c := ∫ x, w x * b.normed volume x with hcdef
  have hl : LocallyIntegrable (fun x => w x - c) volume := hw.sub (locallyIntegrable_const c)
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
  · filter_upwards [key] with x hx
    exact sub_eq_zero.1 hx
  intro ψ hψ hψs
  have hψi : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψs
  have hc : ContDiff ℝ ∞ (fun x => ψ x - (∫ y, ψ y) * b.normed volume x) :=
    hψ.sub (contDiff_const.mul hρc)
  have hs : HasCompactSupport (fun x => ψ x - (∫ y, ψ y) * b.normed volume x) :=
    hψs.sub hρs.mul_left
  have hint : ∫ x, (ψ x - (∫ y, ψ y) * b.normed volume x) = 0 := by
    rw [integral_sub hψi (hρi.const_mul _), integral_const_mul, hρ1, mul_one, sub_self]
  obtain ⟨R, hR0, hR⟩ := exists_R hs
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t))
      (ψ x - (∫ y, ψ y) * b.normed volume x) x :=
    fun x => (hc.continuous.integral_hasStrictDerivAt (-R) x).hasDerivAt
  have hdφ : deriv (fun x => ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t)) =
      fun x => ψ x - (∫ y, ψ y) * b.normed volume x := funext fun x => (hd x).deriv
  have hφc : ContDiff ℝ ∞ (fun x => ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t)) :=
    contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by rw [hdφ]; exact hc⟩
  have hφs : HasCompactSupport
      (fun x => ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t)) := by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R))
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · show ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t) = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro t ht
      rw [mem_uIcc] at ht
      apply hR
      rw [le_abs]
      right
      rcases ht with ht | ht
      · linarith [ht.1, ht.2]
      · linarith [ht.1, ht.2]
    · show ∫ t in (-R)..x, (ψ t - (∫ y, ψ y) * b.normed volume t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hint]
      intro t ht
      by_contra hn
      apply ht
      apply hR
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hn
      rw [le_abs]
      rcases hn with hn | hn
      · right; linarith
      · left; linarith
  have h1 : ∫ x, w x * (ψ x - (∫ y, ψ y) * b.normed volume x) = 0 := by
    have := h _ hφc hφs
    rw [hdφ] at this
    exact this
  have iwψ : Integrable (fun x => w x * ψ x) volume := by
    simpa only [smul_eq_mul] using hw.integrable_smul_right_of_hasCompactSupport hψ.continuous hψs
  have iwρ : Integrable (fun x => w x * b.normed volume x) volume := by
    simpa only [smul_eq_mul] using
      hw.integrable_smul_right_of_hasCompactSupport hρc.continuous hρs
  have e : ∫ x, w x * (ψ x - (∫ y, ψ y) * b.normed volume x) =
      (∫ x, w x * ψ x) - (∫ y, ψ y) * c := by
    have : (fun x => w x * (ψ x - (∫ y, ψ y) * b.normed volume x)) =
        fun x => w x * ψ x - (∫ y, ψ y) * (w x * b.normed volume x) := by
      funext x; ring
    rw [this, integral_sub iwψ (iwρ.const_mul _), integral_const_mul]
  have e2 : ∫ x, ψ x • (w x - c) = (∫ x, w x * ψ x) - c * ∫ y, ψ y := by
    have : (fun x => ψ x • (w x - c)) = fun x => w x * ψ x - c * ψ x := by
      funext x; rw [smul_eq_mul]; ring
    rw [this, integral_sub iwψ (hψi.const_mul _), integral_const_mul]
  rw [e2]
  rw [e] at h1
  linarith

/-- `∫ₓ^{x+1} |f| ≤ 1 + ‖f‖₂²`. -/
lemma int_abs_le {f : ℝ → ℝ} (hf : MemLp f 2 volume) (x : ℝ) :
    ∫ t in x..x + 1, |f t| ≤ 1 + ∫ t, f t ^ 2 := by
  have hf2 : Integrable (fun t => f t ^ 2) volume := hf.integrable_sq
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  calc ∫ t in x..x + 1, |f t| ≤ ∫ t in x..x + 1, (1 + f t ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) (ii hfl x (x + 1)).abs
          (intervalIntegrable_const.add hf2.intervalIntegrable)
          (fun t _ => by nlinarith [abs_nonneg (f t), sq_abs (f t), sq_nonneg (|f t| - 1)])
    _ = 1 + ∫ t in x..x + 1, f t ^ 2 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hf2.intervalIntegrable,
          intervalIntegral.integral_const]
        simp
    _ ≤ 1 + ∫ t, f t ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have := setIntegral_le_integral (s := Ioc x (x + 1)) hf2
          (Eventually.of_forall fun t => sq_nonneg (f t))
        linarith

/-- **Sobolev embedding, real form**, with the explicit bound `(1 + ‖u‖₂²) + (1 + ‖g‖₂²)`. -/
theorem ae_bounded_real {u g : ℝ → ℝ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, u x * deriv φ x = -∫ x, g x * φ x) :
    ∀ᵐ x ∂volume, |u x| ≤ (1 + ∫ t, u t ^ 2) + (1 + ∫ t, g t ^ 2) := by
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hGc : Continuous (fun x => ∫ t in (0 : ℝ)..x, g t) :=
    intervalIntegral.continuous_primitive (fun a b => ii hgl a b) 0
  obtain ⟨c, hc⟩ := dbr (w := fun x => u x - ∫ t in (0 : ℝ)..x, g t)
    (hul.sub hGc.locallyIntegrable) (by
      intro φ hφ hs
      have hd : Continuous (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2.continuous
      obtain ⟨R, hR0, hR⟩ := exists_R hs
      have i1 : Integrable (fun x => u x * deriv φ x) volume := by
        simpa only [smul_eq_mul] using hul.integrable_smul_right_of_hasCompactSupport hd hs.deriv
      have i2 : Integrable (fun x => (∫ t in (0 : ℝ)..x, g t) * deriv φ x) volume := by
        simpa only [smul_eq_mul] using
          hGc.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hd hs.deriv
      have e : (fun x => (u x - ∫ t in (0 : ℝ)..x, g t) * deriv φ x) =
          fun x => u x * deriv φ x - (∫ t in (0 : ℝ)..x, g t) * deriv φ x := by
        funext x; ring
      rw [e, integral_sub i1 i2, hw φ hφ hs, primitive_weak hgl hφ hR0 hR, sub_self])
  have bound : ∀ x, |c + ∫ t in (0 : ℝ)..x, g t| ≤ (1 + ∫ t, u t ^ 2) + (1 + ∫ t, g t ^ 2) := by
    intro x
    have hK : ∀ y ∈ Icc x (x + 1), |c + ∫ t in (0 : ℝ)..x, g t| ≤
        |c + ∫ t in (0 : ℝ)..y, g t| + ∫ t in x..x + 1, |g t| := by
      intro y hy
      have e : (∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t) = ∫ t in x..y, g t :=
        intervalIntegral.integral_interval_sub_left (ii hgl 0 y) (ii hgl 0 x)
      have h1 : |∫ t in x..y, g t| ≤ ∫ t in x..y, |g t| :=
        intervalIntegral.abs_integral_le_integral_abs hy.1
      have h2 : ∫ t in x..y, |g t| ≤ ∫ t in x..x + 1, |g t| :=
        intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
          (Eventually.of_forall fun t => abs_nonneg (g t)) (ii hgl x (x + 1)).abs
      rw [← e] at h1
      have a1 := le_abs_self (c + ∫ t in (0 : ℝ)..y, g t)
      have a2 := neg_abs_le (c + ∫ t in (0 : ℝ)..y, g t)
      have a3 := le_abs_self ((∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t))
      have a4 := neg_abs_le ((∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t))
      rw [abs_le]
      constructor <;> linarith
    have hFc : Continuous fun y => |c + ∫ t in (0 : ℝ)..y, g t| :=
      (continuous_const.add hGc).abs
    have hFi : IntervalIntegrable (fun y => |c + ∫ t in (0 : ℝ)..y, g t|) volume x (x + 1) :=
      hFc.intervalIntegrable x (x + 1)
    have hKi : IntervalIntegrable (fun _ => ∫ t in x..x + 1, |g t|) volume x (x + 1) :=
      intervalIntegrable_const
    have hA := intervalIntegral.integral_mono_on (by linarith : x ≤ x + 1)
      (intervalIntegrable_const (c := |c + ∫ t in (0 : ℝ)..x, g t|)) (hFi.add hKi) hK
    rw [intervalIntegral.integral_add hFi hKi,
      intervalIntegral.integral_const, intervalIntegral.integral_const] at hA
    have hcongr : ∫ y in x..x + 1, |c + ∫ t in (0 : ℝ)..y, g t| = ∫ y in x..x + 1, |u y| := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hc] with y hy _
      have hy' : u y - ∫ t in (0 : ℝ)..y, g t = c := hy
      rw [show c + ∫ t in (0 : ℝ)..y, g t = u y by linarith]
    rw [hcongr] at hA
    have hu1 := int_abs_le hu x
    have hg1 := int_abs_le hg x
    simp only [add_sub_cancel_left, one_smul] at hA
    linarith
  filter_upwards [hc] with x hx
  have hx' : u x - ∫ t in (0 : ℝ)..x, g t = c := hx
  rw [show u x = c + ∫ t in (0 : ℝ)..x, g t by linarith]
  exact bound x

/-- Real and imaginary parts of a complex weak derivative pair. -/
lemma re_im_weak {u g : ℝ → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : ∀ φ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      (∫ x, u x * deriv φ x) = -(∫ x, g x * φ x))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x, (u x).re * deriv φ x = -∫ x, (g x).re * φ x) ∧
      (∫ x, (u x).im * deriv φ x = -∫ x, (g x).im * φ x) := by
  have hφc : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := by
    simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hφ
  have hsc : HasCompactSupport (fun x => (φ x : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hdiff : Differentiable ℝ φ := (contDiff_infty_iff_deriv.1 hφ).1
  have hd : ∀ x, deriv (fun x => (φ x : ℂ)) x = ((deriv φ x : ℝ) : ℂ) :=
    fun x => ((hdiff x).hasDerivAt.ofReal_comp).deriv
  have key := hw _ hφc hsc
  simp only [hd] at key
  have hdc : Continuous (fun x => ((deriv φ x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (contDiff_infty_iff_deriv.1 hφ).2.continuous
  have i1 : Integrable (fun x => u x * ((deriv φ x : ℝ) : ℂ)) volume :=
    hu.integrable_mul (q := 2) (hdc.memLp_of_hasCompactSupport
      (hs.deriv.comp_left Complex.ofReal_zero))
  have i2 : Integrable (fun x => g x * ((φ x : ℝ) : ℂ)) volume :=
    hg.integrable_mul (q := 2) ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport hsc)
  have r1 := integral_re i1
  have r2 := integral_re i2
  have m1 := integral_im i1
  have m2 := integral_im i2
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_mul_ofReal,
    Complex.im_mul_ofReal] at r1 r2 m1 m2
  constructor
  · rw [r1, r2, key, Complex.neg_re]
  · rw [m1, m2, key, Complex.neg_im]

/-- **Sobolev embedding `H¹(ℝ) ⊂ L^∞(ℝ)`**, in the test-function form of the frozen `H1`. -/
theorem ae_bounded_of_weakDeriv {u g : ℝ → ℂ} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hw : ∀ φ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      (∫ x, u x * deriv φ x) = -(∫ x, g x * φ x)) :
    ∃ C : ℝ, ∀ᵐ x ∂volume, ‖u x‖ ≤ C := by
  have hr := ae_bounded_real (u := fun x => (u x).re) (g := fun x => (g x).re) hu.re hg.re
    (fun φ hφ hs => (re_im_weak hu hg hw φ hφ hs).1)
  have hi := ae_bounded_real (u := fun x => (u x).im) (g := fun x => (g x).im) hu.im hg.im
    (fun φ hφ hs => (re_im_weak hu hg hw φ hφ hs).2)
  refine ⟨((1 + ∫ t, (u t).re ^ 2) + (1 + ∫ t, (g t).re ^ 2)) +
    ((1 + ∫ t, (u t).im ^ 2) + (1 + ∫ t, (g t).im ^ 2)), ?_⟩
  filter_upwards [hr, hi] with x h1 h2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h1 h2)

end LTSobolev1D

#print axioms LTSobolev1D.ae_bounded_real
#print axioms LTSobolev1D.ae_bounded_of_weakDeriv
