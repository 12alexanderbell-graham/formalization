import Closure.ElasticityH10Density

/-!
# Local inward translation at a smooth boundary point, and the approximation of one localized piece
(run 2026-12-19T2227Z, O140)

* `local_inward`: if near `p` the open set `Ω` is `{g < 0}` for a `C¹` function `g` with nonvanishing derivative,
  there are `r > 0` and a vector `v` such that, for every `t ∈ (0, 1]`, translating `S = closure Ω ∩ closedBall p r`
  by `-t v` and thickening by some `δ(t) > 0` stays inside `Ω`.
* `piece_approx`: a field `f ∈ L²(ℝ³)` with weak gradient `F ∈ L²` on `ℝ³`, vanishing off a compact `S` that has
  such inward translates, is the `H¹` limit of `C_c^∞` functions with `tsupport ⊆ Ω` (`T φ a f`).
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap Set
open scoped ENNReal Convolution

noncomputable section

set_option linter.unusedSectionVars false

namespace H10Density

/-- Inward translation at a boundary point given by a local defining function. -/
theorem local_inward {Ω : Set E3} {p : E3} {U : Set E3} (hU : U ∈ 𝓝 p) {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : fderiv ℝ g p ≠ 0) (hΩ : ∀ x ∈ U, x ∈ Ω ↔ g x < 0) :
    ∃ r > 0, ∃ v : E3, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ δ > 0,
      (fun x => x + t • v) ⁻¹' cthickening δ (closure Ω ∩ closedBall p r) ⊆ Ω := by
  -- the gradient direction
  set n : E3 := (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ g p) with hn
  have hnval : fderiv ℝ g p n = ‖n‖ ^ 2 := by
    have : fderiv ℝ g p = InnerProductSpace.toDual ℝ E3 n := by simp [hn]
    rw [this, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hn0 : n ≠ 0 := by
    intro h0
    apply hg0
    have : fderiv ℝ g p = InnerProductSpace.toDual ℝ E3 n := by simp [hn]
    rw [this, h0, map_zero]
  have hnpos : 0 < ‖n‖ ^ 2 := by positivity
  set c : ℝ := ‖n‖ ^ 2 / 2 with hc
  have hcpos : 0 < c := by positivity
  -- continuity of the directional derivative
  have hcont : Continuous fun x => fderiv ℝ g x n :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hev : ∀ᶠ x in 𝓝 p, c < fderiv ℝ g x n := by
    apply hcont.continuousAt.eventually (lt_mem_nhds _)
    show c < fderiv ℝ g p n
    rw [hnval]; linarith
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hU)
  -- a Lipschitz bound on the closed ball
  set ρ : ℝ := ρ0 / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρsub : closedBall p ρ ⊆ ball p ρ0 := closedBall_subset_ball (by linarith)
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
    ((hg.continuous_fderiv (by norm_num)).continuousOn (s := closedBall p ρ))
  set L : ℝ := max L0 0 + 1 with hL
  have hLpos : 0 < L := by positivity
  have hLb : ∀ x ∈ closedBall p ρ, ‖fderiv ℝ g x‖ ≤ L := fun x hx =>
    (hL0 x hx).trans (by rw [hL]; linarith [le_max_left L0 0])
  have hdiff : ∀ x, DifferentiableAt ℝ g x := fun x => (hg.differentiable (by norm_num)) x
  set s : ℝ := ρ / (4 * (‖n‖ + 1)) with hs
  have hspos : 0 < s := by positivity
  have hsn : s * ‖n‖ ≤ ρ / 4 := by
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg n]
  refine ⟨ρ / 4, by positivity, s • n, fun t ht => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  set δ : ℝ := min (ρ / 4) (t * s * c / (2 * L)) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, fun x hx => ?_⟩
  simp only [mem_preimage] at hx
  have hcpt : IsCompact (closure Ω ∩ closedBall p (ρ / 4)) :=
    (isCompact_closedBall p _).inter_left isClosed_closure
  rw [hcpt.cthickening_eq_biUnion_closedBall hδpos.le] at hx
  simp only [mem_iUnion, mem_closedBall, exists_prop] at hx
  obtain ⟨z, ⟨hzcl, hzp⟩, hxz⟩ := hx
  -- z is in the closure of Ω inside the good ball, so g z ≤ 0
  have hzball : z ∈ ball p ρ0 := hρsub (closedBall_subset_closedBall (by linarith) hzp)
  have hgz : g z ≤ 0 := by
    have hcl : z ∈ closure (ball p ρ0 ∩ Ω) := isOpen_ball.inter_closure ⟨hzball, hzcl⟩
    have hsub : ball p ρ0 ∩ Ω ⊆ {y | g y ≤ 0} := fun y ⟨hyb, hyΩ⟩ =>
      le_of_lt ((hΩ y (hball y hyb).2).1 hyΩ)
    exact closure_minimal hsub (isClosed_le hg.continuous continuous_const) hcl
  -- the segment from z - t s n to z stays in the closed ball of radius ρ
  have hnorm_tv : ‖t • s • n‖ ≤ ρ / 4 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos hspos,
      ← mul_assoc]
    calc t * s * ‖n‖ ≤ 1 * (s * ‖n‖) := by rw [mul_assoc]; gcongr
      _ ≤ ρ / 4 := by linarith
  set y : E3 := z - t • s • n with hy
  -- decrease of g along -n
  have hdec : g y ≤ g z - t * s * c := by
    let φ : ℝ → ℝ := fun τ => g (z - τ • s • n)
    have hφd : ∀ τ, HasDerivAt φ (-(fderiv ℝ g (z - τ • s • n) (s • n))) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => z - τ • s • n) (-(s • n)) τ := by
        simpa using ((hasDerivAt_id τ).smul_const (s • n)).const_sub z
      have := (hdiff (z - τ • s • n)).hasFDerivAt.comp_hasDerivAt τ h1
      simp only [map_neg] at this
      exact this
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, z - τ • s • n ∈ ball p ρ0 := by
      intro τ hτ
      apply hρsub
      rw [mem_closedBall]
      calc dist (z - τ • s • n) p ≤ dist z p + ‖τ • s • n‖ := by
            rw [dist_eq_norm, dist_eq_norm, sub_right_comm]; exact norm_sub_le _ _
        _ ≤ ρ / 4 + ρ / 4 := by
            gcongr
            · exact hzp
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
              calc τ * ‖s • n‖ ≤ 1 * ‖s • n‖ := by gcongr; exact hτ.2
                _ ≤ ρ / 4 := by
                    rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hspos]; exact hsn
        _ ≤ ρ := by linarith
    have hder : ∀ τ ∈ interior (Icc (0 : ℝ) 1), deriv φ τ ≤ -(s * c) := by
      intro τ hτ
      rw [interior_Icc] at hτ
      rw [(hφd τ).deriv, map_smul, smul_eq_mul]
      have := (hball _ (hmem τ (Ioo_subset_Icc_self hτ))).1
      nlinarith
    have hmv := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      (fun τ _ => (hφd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hφd τ).differentiableAt.differentiableWithinAt) hder 0 ⟨le_rfl, zero_le_one⟩ t
      ⟨ht0.le, ht1⟩ ht0.le
    simp only [φ, zero_smul, sub_zero] at hmv
    have : g y = φ t := rfl
    simp only [φ] at this
    rw [hy]; nlinarith
  -- x is within δ of y
  have hxy : dist x y ≤ δ := by
    have : x - y = x + t • s • n - z := by rw [hy]; abel
    rw [dist_eq_norm, this, ← dist_eq_norm]; exact hxz
  have hyball : y ∈ closedBall p ρ := by
    rw [mem_closedBall, hy, dist_eq_norm, sub_right_comm]
    calc ‖z - p - t • s • n‖ ≤ ‖z - p‖ + ‖t • s • n‖ := norm_sub_le _ _
      _ ≤ ρ / 4 + ρ / 4 := by rw [← dist_eq_norm]; gcongr; exact hzp
      _ ≤ ρ := by linarith
  have hxball : x ∈ closedBall p ρ := by
    rw [mem_closedBall]
    calc dist x p ≤ dist x y + dist y p := dist_triangle _ _ _
      _ ≤ ρ / 4 + (ρ / 4 + ρ / 4) := by
          gcongr
          · exact hxy.trans (min_le_left _ _)
          · rw [hy, dist_eq_norm, sub_right_comm]
            calc ‖z - p - t • s • n‖ ≤ ‖z - p‖ + ‖t • s • n‖ := norm_sub_le _ _
              _ ≤ ρ / 4 + ρ / 4 := by rw [← dist_eq_norm]; gcongr; exact hzp
      _ ≤ ρ := by linarith
  -- Lipschitz step
  have hlip : ‖g x - g y‖ ≤ L * ‖x - y‖ :=
    (convex_closedBall p ρ).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hdiff w) hLb hyball hxball
  have hxyn : ‖x - y‖ ≤ t * s * c / (2 * L) := by
    rw [← dist_eq_norm]; exact hxy.trans (min_le_right _ _)
  have hgx : g x < 0 := by
    have h1 : g x ≤ g y + L * ‖x - y‖ := by
      have := (abs_le.1 (show |g x - g y| ≤ L * ‖x - y‖ by simpa [Real.norm_eq_abs] using hlip)).2
      linarith
    have h2 : L * ‖x - y‖ ≤ t * s * c / 2 := by
      calc L * ‖x - y‖ ≤ L * (t * s * c / (2 * L)) := by gcongr
        _ = t * s * c / 2 := by field_simp
    have h3 : 0 < t * s * c := by positivity
    linarith
  exact (hΩ x (hball x (hρsub hxball)).2).2 hgx

/-- Bumps of radius `r > 0`. -/
def bumpR (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E3) where
  rIn := r / 2
  rOut := r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- `T φ a f` vanishes off the translate of the `rOut`-thickening of a set off which `f` vanishes. -/
theorem support_T_subset (φ : ContDiffBump (0 : E3)) (a : E3) {f : E3 → ℝ} {S : Set E3}
    (hS0 : ∀ x ∉ S, f x = 0) :
    Function.support (T φ a f) ⊆ (fun x => x + a) ⁻¹' cthickening φ.rOut S := by
  intro x hx
  by_contra hc
  apply hx
  apply T_eq_zero φ a
  intro z hz
  apply hS0
  intro hzS
  apply hc
  simp only [mem_preimage]
  exact mem_cthickening_of_dist_le _ z _ _ hzS (by rw [dist_comm]; exact hz.le)

/-- **One localized piece.** -/
theorem piece_approx {Ω : Set E3} {S : Set E3} (hS : IsCompact S) {v : E3}
    (hδ : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, (fun x => x + t • v) ⁻¹' cthickening δ S ⊆ Ω)
    {f : E3 → ℝ} {F : Fin 3 → E3 → ℝ} (hf : StronglyMeasurable f) (hf2 : MemLp f 2 volume)
    (hF : ∀ i, StronglyMeasurable (F i)) (hF2 : ∀ i, MemLp (F i) 2 volume)
    (hw : ∀ i, WG f (EuclideanSpace.single i 1) (F i)) (hS0 : ∀ x ∉ S, f x = 0) :
    ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧ tsupport (ψ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (ψ n - f) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) - F i x) 2
        volume) atTop (𝓝 0) := by
  set tt : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with htt
  have htt_mem : ∀ n, tt n ∈ Ioc (0 : ℝ) 1 := by
    intro n
    refine ⟨by positivity, ?_⟩
    rw [htt, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htt0 : Tendsto tt atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1) |>.congr
        (fun n => by simp)
    refine h2.congr (fun n => ?_)
    simp only [htt]; ring_nf
  choose δ hδpos hδsub using fun n => hδ (tt n) (htt_mem n)
  set r : ℕ → ℝ := fun n => min (1 / ((n : ℝ) + 1)) (δ n) with hr
  have hrpos : ∀ n, 0 < r n := fun n => lt_min (by positivity) (hδpos n)
  set φ : ℕ → ContDiffBump (0 : E3) := fun n => bumpR (r n) (hrpos n) with hφ
  have hφr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hrpos n).le) (fun n => min_le_left _ _)
  set a : ℕ → E3 := fun n => tt n • v with ha
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have := htt0.smul_const v
    simpa using this
  have hloc : LocallyIntegrable f volume := hf2.locallyIntegrable (by norm_num)
  refine ⟨fun n => T (φ n) (a n) f, fun n => ⟨contDiff_T (φ n) (a n) hloc, ?_, ?_⟩,
    tendsto_T φ a hφr ha0 hf hf2, fun i => ?_⟩
  · -- compact support
    have hsub := support_T_subset (φ n) (a n) hS0
    have hK : IsCompact ((fun x => x + a n) ⁻¹' cthickening (φ n).rOut S) := by
      exact (Homeomorph.addRight (a n)).isCompact_preimage.2 (hS.cthickening (r := (φ n).rOut))
    exact HasCompactSupport.intro hK (fun x hx => Function.notMem_support.1 (fun h => hx (hsub h)))
  · -- tsupport inside Ω
    have hsub := support_T_subset (φ n) (a n) hS0
    have hcl : IsClosed ((fun x => x + a n) ⁻¹' cthickening (φ n).rOut S) :=
      isClosed_cthickening.preimage (continuous_id.add continuous_const)
    refine (closure_minimal hsub hcl).trans ?_
    refine (preimage_mono (cthickening_mono (min_le_right _ _) S)).trans ?_
    exact hδsub n
  · -- derivatives
    have hd : ∀ n, (fun x => fderiv ℝ (T (φ n) (a n) f) x (EuclideanSpace.single i 1) - F i x) =
        T (φ n) (a n) (F i) - F i :=
      fun n => funext (fun x => by rw [fderiv_T (φ n) (a n) hloc (hw i) x]; rfl)
    simp_rw [hd]
    exact tendsto_T φ a hφr ha0 (hF i) (hF2 i)

end H10Density
