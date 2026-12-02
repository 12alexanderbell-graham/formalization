import Checked.Quantum.RegularUnique
import Checked.Quantum.H2Events
/-!
# H₂⁺ route step 4 (iii): comparison in the separation constant, positivity from the end values (run 2026-12-02T0228Z)

The radial events of `H2PlusConditional.freeze_of_certificate` are asked for every A of the angular bracket [a, b].
A certificate with A an interval cannot hold them: the start state at ξ = 2 moves with A, and the step to ξ = 15
amplifies that motion by about 10⁸ while the true end value moves by less (`runs/2026-12-02T0228Z/scripts/emul2.py`:
width 7·10⁻⁶ against a margin of 3·10⁻⁸ with eight pieces). The events are monotone in A, so the certificate is
needed at one A each:

* `W_deriv`: for two regular solutions at the same k, W = L₁ P₂ − L₂ P₁ (P = (ξ² − 1)L′) has derivative
  (A₁ − A₂) L₁ L₂ and vanishes at ξ = 1 (`W_one`);
* `underAll_mono`: "every regular solution goes negative" at A = a gives it for every A ≥ a (a larger A is more
  oscillatory; the first zero of L_a forces a zero of L_A before it);
* `overAll_mono`: "positive on [1, c] with positive slope at c" at A = b gives it for every A ≤ b;
* `pos_of_ends`: where 4ξ − kξ² + A ≤ 0 on [2, ∞), a regular solution positive at ξ = 2 and at ξ = c is positive on
  [2, c] (Q = L P is non-decreasing there, `H2Tail.Q_monotone`; a double zero is excluded by `no_double_zero`);
* `overAll_of_end`: so the certificate's "over" needs the state at one point only: L(c) > 0 and P(c) > 0.

No numerics.
Promoted from `Work/Quantum/RadialCompare.lean` (run 2026-12-02T1028Z).
-/

namespace Checked.Quantum.RadialCompare
open Set Filter Topology
open Checked.Quantum.RegularUnique (Sol)
open Checked.Quantum.H2PlusConditional (UnderAll OverAll)
open Checked.Quantum.RadialGlobal (vf)
open Checked.Quantum.RadialStart (RL RLd)

variable {k : ℝ}

/-- The Wronskian of two radial solutions in flux form. -/
noncomputable def W (L₁ L₁' L₂ L₂' : ℝ → ℝ) (x : ℝ) : ℝ :=
  L₁ x * ((x ^ 2 - 1) * L₂' x) - L₂ x * ((x ^ 2 - 1) * L₁' x)

theorem W_deriv {A₁ A₂ : ℝ} {L₁ L₁' L₂ L₂' : ℝ → ℝ} (h₁ : Sol k A₁ L₁ L₁') (h₂ : Sol k A₂ L₂ L₂') {x : ℝ}
    (hx : -(1 / 4 : ℝ) < x) : HasDerivAt (W L₁ L₁' L₂ L₂') ((A₁ - A₂) * (L₁ x * L₂ x)) x := by
  obtain ⟨d1, p1⟩ := h₁ x hx
  obtain ⟨d2, p2⟩ := h₂ x hx
  have := (d1.mul p2).sub (d2.mul p1)
  unfold W
  convert this using 1
  ring

theorem W_one (L₁ L₁' L₂ L₂' : ℝ → ℝ) : W L₁ L₁' L₂ L₂' 1 = 0 := by
  simp [W]

theorem sol_continuousOn {A : ℝ} {L L' : ℝ → ℝ} (hs : Sol k A L L') {a b : ℝ} (ha : -(1 / 4 : ℝ) < a) :
    ContinuousOn L (Icc a b) :=
  fun x hx => ((hs x (by linarith [hx.1])).1).continuousAt.continuousWithinAt

/-- The first zero of a continuous function that starts positive and ends non-positive. -/
theorem first_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (hb : f b ≤ 0) : ∃ z ∈ Ioc a b, f z = 0 ∧ ∀ x ∈ Ico a z, 0 < f x := by
  set S := Icc a b ∩ f ⁻¹' {0} with hS
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : S.Nonempty := by
    obtain ⟨c, hc', hfc⟩ := intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
    exact ⟨c, hc', hfc⟩
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set z := sInf S
  have hzS : z ∈ S := hSc.csInf_mem hne hbdd
  have hz0 : f z = 0 := hzS.2
  have hza : a < z := by
    rcases hzS.1.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hz0; linarith
  refine ⟨z, ⟨hza, hzS.1.2⟩, hz0, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxb : x ≤ b := le_trans hx.2.le hzS.1.2
  obtain ⟨c, hc', hfc⟩ := intermediate_value_Icc' hx.1 (hc.mono (Icc_subset_Icc le_rfl hxb)) ⟨hcon, ha.le⟩
  have hcS : c ∈ S := ⟨⟨hc'.1, le_trans hc'.2 hxb⟩, hfc⟩
  have := csInf_le hbdd hcS
  linarith [hc'.2, hx.2]

/-- At the first zero of a function positive before it, the derivative is not positive. -/
theorem deriv_nonpos_of_first_zero {f : ℝ → ℝ} {d a z : ℝ} (hd : HasDerivAt f d z) (hz : f z = 0) (haz : a < z)
    (hpos : ∀ x ∈ Ico a z, 0 < f x) : d ≤ 0 := by
  by_contra hd0
  push Not at hd0
  have ht : Tendsto (slope f z) (𝓝[<] z) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  have h1 : ∀ᶠ y in 𝓝[<] z, 0 < slope f z y := ht.eventually (lt_mem_nhds hd0)
  have h2 : ∀ᶠ y in 𝓝[<] z, y ∈ Ioo a z := Ioo_mem_nhdsLT haz
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  have hyz : y - z < 0 := by linarith [hy2.2]
  rw [slope_def_field, hz, sub_zero] at hy1
  have : f y < 0 := by
    by_contra hc
    push Not at hc
    have := div_nonpos_of_nonneg_of_nonpos hc hyz.le
    linarith
  linarith [hpos y ⟨hy2.1.le, hy2.2⟩]

/-- A function with non-negative derivative on (1, z), positive derivative near 1 and value 0 at 1 is positive at z. -/
theorem pos_at_of_deriv {F F' : ℝ → ℝ} {z δ : ℝ} (hz : 1 < z) (hδ : 0 < δ)
    (hF : ∀ x ∈ Icc 1 z, HasDerivAt F (F' x) x) (hnn : ∀ x ∈ Ioo 1 z, 0 ≤ F' x)
    (hpos : ∀ x ∈ Ioo 1 (1 + δ), 0 < F' x) (h1 : F 1 = 0) : 0 < F z := by
  set m := min z (1 + δ)
  have hm1 : 1 < m := lt_min hz (by linarith)
  have hmz : m ≤ z := min_le_left _ _
  have hcont : ContinuousOn F (Icc 1 z) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hsm : StrictMonoOn F (Icc 1 m) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 m) (hcont.mono (Icc_subset_Icc le_rfl hmz)) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hF x ⟨hx.1.le, hx.2.le.trans hmz⟩).deriv]
    exact hpos x ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
  have hmo : MonotoneOn F (Icc 1 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 z) hcont (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hF x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hF x ⟨hx.1.le, hx.2.le⟩).deriv]
      exact hnn x hx
  have e1 : F 1 < F m := hsm ⟨le_rfl, hm1.le⟩ ⟨hm1.le, le_rfl⟩ hm1
  have e2 : F m ≤ F z := hmo ⟨hm1.le, hmz⟩ ⟨hz.le, le_rfl⟩ hmz
  linarith

/-- A solution with L(1) = 1 is positive on (1, 1 + δ) for some δ > 0. -/
theorem pos_near_one {A : ℝ} {L L' : ℝ → ℝ} (hs : Sol k A L L') (h1 : L 1 = 1) :
    ∃ δ > 0, ∀ x ∈ Ioo 1 (1 + δ), 0 < L x := by
  have hc : ContinuousAt L 1 := (hs 1 (by norm_num)).1.continuousAt
  have hev : ∀ᶠ x in 𝓝 1, 0 < L x := hc.eventually (lt_mem_nhds (by rw [h1]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun x hx => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- **Comparison, under.** If the solution at A = a goes negative, so does every solution at A > a. -/
theorem under_mono {a A : ℝ} {L₁ L₁' L₂ L₂' : ℝ → ℝ} (h₁ : Sol k a L₁ L₁') (h11 : L₁ 1 = 1)
    (hneg : ∃ ξ, 1 ≤ ξ ∧ L₁ ξ < 0) (haA : a < A) (h₂ : Sol k A L₂ L₂') (h21 : L₂ 1 = 1) :
    ∃ ξ, 1 ≤ ξ ∧ L₂ ξ < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ξ₁, hξ₁, hL⟩ := hneg
  obtain ⟨z, hz, hz0, hpos⟩ := first_zero hξ₁ (sol_continuousOn h₁ (by norm_num)) (by rw [h11]; norm_num) hL.le
  have hd := deriv_nonpos_of_first_zero (h₁ z (by linarith [hz.1])).1 hz0 hz.1 hpos
  have hWz : 0 ≤ W L₁ L₁' L₂ L₂' z := by
    unfold W
    rw [hz0, zero_mul, zero_sub]
    have h2z := hcon z (by linarith [hz.1])
    have hz2 : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
    have : (z ^ 2 - 1) * L₁' z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz2 hd
    nlinarith
  obtain ⟨δ, hδ, hnear⟩ := pos_near_one h₂ h21
  have hpos' := pos_at_of_deriv (F := fun x => -W L₁ L₁' L₂ L₂' x) (F' := fun x => (A - a) * (L₁ x * L₂ x))
    (z := z) (δ := min δ (z - 1)) hz.1 (lt_min hδ (by linarith [hz.1]))
    (fun x hx => by
      have := (W_deriv h₁ h₂ (x := x) (by linarith [hx.1])).neg
      convert this using 1; ring)
    (fun x hx => by
      have := hpos x ⟨hx.1.le, hx.2⟩
      have := hcon x hx.1.le
      have : 0 < A - a := by linarith
      positivity)
    (fun x hx => by
      have hx1 : x < z := by linarith [hx.2, min_le_right δ (z - 1)]
      have := hpos x ⟨hx.1.le, hx1⟩
      have := hnear x ⟨hx.1, by linarith [hx.2, min_le_left δ (z - 1)]⟩
      have : 0 < A - a := by linarith
      positivity)
    (by simp [W_one])
  linarith

/-- **Comparison, over.** If the solution at A = b is positive on [1, c] with positive slope at c, so is every
solution at A < b. -/
theorem over_mono {b A : ℝ} {L₁ L₁' L₂ L₂' : ℝ → ℝ} (h₁ : Sol k b L₁ L₁') (_h11 : L₁ 1 = 1)
    (hover : ∃ c, 5 / 2 ≤ c ∧ (∀ ξ ∈ Icc 1 c, 0 < L₁ ξ) ∧ 0 < L₁' c) (hAb : A < b) (h₂ : Sol k A L₂ L₂')
    (h21 : L₂ 1 = 1) : ∃ c, 5 / 2 ≤ c ∧ (∀ ξ ∈ Icc 1 c, 0 < L₂ ξ) ∧ 0 < L₂' c := by
  obtain ⟨c, hc, hpos₁, hd₁⟩ := hover
  obtain ⟨δ, hδ, hnear⟩ := pos_near_one h₂ h21
  -- W > 0 at every z ∈ (1, c] up to which L₂ ≥ 0
  have key : ∀ z, 1 < z → z ≤ c → (∀ x ∈ Ioo 1 z, 0 ≤ L₂ x) → 0 < W L₁ L₁' L₂ L₂' z := by
    intro z hz1 hzc hnn
    exact pos_at_of_deriv (F' := fun x => (b - A) * (L₁ x * L₂ x)) (δ := min δ (z - 1)) hz1
      (lt_min hδ (by linarith))
      (fun x hx => W_deriv h₁ h₂ (by linarith [hx.1]))
      (fun x hx => by
        have := hpos₁ x ⟨hx.1.le, by linarith [hx.2]⟩
        have := hnn x hx
        have : 0 < b - A := by linarith
        positivity)
      (fun x hx => by
        have := hpos₁ x ⟨hx.1.le, by linarith [hx.2, min_le_right δ (z - 1)]⟩
        have := hnear x ⟨hx.1, by linarith [hx.2, min_le_left δ (z - 1)]⟩
        have : 0 < b - A := by linarith
        positivity)
      (W_one _ _ _ _)
  have hpos₂ : ∀ ξ ∈ Icc 1 c, 0 < L₂ ξ := by
    intro ξ hξ
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz, hz0, hpos⟩ := first_zero hξ.1 (sol_continuousOn h₂ (by norm_num)) (by rw [h21]; norm_num) hcon
    have hd := deriv_nonpos_of_first_zero (h₂ z (by linarith [hz.1])).1 hz0 hz.1 hpos
    have hW := key z hz.1 (hz.2.trans hξ.2) (fun x hx => (hpos x ⟨hx.1.le, hx.2⟩).le)
    unfold W at hW
    rw [hz0, zero_mul, sub_zero] at hW
    have hL1 := hpos₁ z ⟨hz.1.le, hz.2.trans hξ.2⟩
    have hz2 : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
    have : (z ^ 2 - 1) * L₂' z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz2 hd
    nlinarith
  refine ⟨c, hc, hpos₂, ?_⟩
  have hW := key c (by linarith) le_rfl (fun x hx => (hpos₂ x ⟨hx.1.le, hx.2.le⟩).le)
  unfold W at hW
  have hL1 := hpos₁ c ⟨by linarith, le_rfl⟩
  have hL2 := hpos₂ c ⟨by linarith, le_rfl⟩
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hP1 : 0 < (c ^ 2 - 1) * L₁' c := mul_pos hc2 hd₁
  have hP2 : 0 < (c ^ 2 - 1) * L₂' c := by
    have : 0 < L₁ c * ((c ^ 2 - 1) * L₂' c) := by nlinarith [mul_pos hL2 hP1]
    exact pos_of_mul_pos_right this hL1.le
  exact pos_of_mul_pos_right hP2 hc2.le

/-- A regular solution through ξ = 1 at given (k, A). -/
theorem exists_sol {A : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (hA : A ∈ Icc (0 : ℝ) 3) :
    ∃ L L' : ℝ → ℝ, L 1 = 1 ∧ Sol k A L L' := by
  obtain ⟨L, L', h, -, -⟩ := RadialGlobal.radial_global (k₁ := k) (k₂ := k) hk.1 hk.2 (R := fun _ => A)
    continuousOn_const (fun _ _ => hA)
  obtain ⟨h1, hd⟩ := h k ⟨le_rfl, le_rfl⟩
  exact ⟨L k, L' k, h1, hd⟩

theorem underAll_mono {a A : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (ha : a ∈ Icc (0 : ℝ) 3) (haA : a ≤ A)
    (hU : UnderAll k a) : UnderAll k A := by
  intro L₂ L₂' h21 h₂
  rcases haA.lt_or_eq with hlt | heq
  · obtain ⟨L₁, L₁', h11, h₁⟩ := exists_sol hk ha
    exact under_mono h₁ h11 (hU L₁ L₁' h11 h₁) hlt h₂ h21
  · subst heq
    exact hU L₂ L₂' h21 h₂

theorem overAll_mono {b A : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (hb : b ∈ Icc (0 : ℝ) 3) (hAb : A ≤ b)
    (hO : OverAll k b) : OverAll k A := by
  intro L₂ L₂' h21 h₂
  rcases hAb.lt_or_eq with hlt | heq
  · obtain ⟨L₁, L₁', h11, h₁⟩ := exists_sol hk hb
    exact over_mono h₁ h11 (hO L₁ L₁' h11 h₁) hlt h₂ h21
  · subst heq
    exact hO L₂ L₂' h21 h₂

/-- No regular solution with L(1) = 1 has a double zero past ξ = 1 (backward uniqueness, as
`H2Events.no_double_zero`). -/
theorem no_double_zero {A : ℝ} {L L' : ℝ → ℝ} (hk3 : |k| ≤ 3) (hA3 : |A| ≤ 3) (hs : Sol k A L L') (h1 : L 1 = 1)
    {ξ₀ : ℝ} (hξ : 1 < ξ₀) (hz : L ξ₀ = 0) (hd0 : L' ξ₀ = 0) : False := by
  set f : ℝ → ℝ × ℝ := fun t => (L t, (t ^ 2 - 1) * L' t) with hf
  have hfd : ∀ t, 1 < t → HasDerivAt f (vf k A t (f t)) t := by
    intro t ht
    have hne : t ^ 2 - 1 ≠ 0 := by nlinarith
    have := (hs t (by linarith)).1.prodMk (hs t (by linarith)).2
    refine this.congr_deriv ?_
    simp only [vf, hf]
    congr 1
    field_simp
  have hzero : ∀ c, 1 < c → c ≤ ξ₀ → L c = 0 := by
    intro c hc hcξ
    have heq := ODE_solution_unique_of_mem_Icc_left (v := vf k A) (s := fun _ => univ)
      (K := Real.toNNReal (1 / (c ^ 2 - 1) + (4 * ξ₀ + 3 * ξ₀ ^ 2 + 3))) (f := f) (g := fun _ => (0, 0))
      (a := c) (b := ξ₀)
      (fun t ht => (H2Events.lip_sys hk3 hA3 hc (Ioc_subset_Icc_self ht)).lipschitzOnWith)
      (fun t ht => (hfd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => (hfd t (by linarith [ht.1])).hasDerivWithinAt) (fun _ _ => mem_univ _)
      continuousOn_const (fun t _ => by
        have : vf k A t ((fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) t) = (0, 0) := by simp [vf]
        rw [this]
        exact (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).hasDerivWithinAt.congr_deriv Prod.mk_zero_zero.symm)
      (fun _ _ => mem_univ _) (by simp [hf, hz, hd0])
    have := heq ⟨le_rfl, hcξ⟩
    simp only [hf, Prod.mk.injEq] at this
    exact this.1
  have hcont : ContinuousAt L 1 := (hs 1 (by norm_num)).1.continuousAt
  have ht1 : Tendsto L (𝓝[>] 1) (𝓝 (L 1)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto L (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hξ] with c hc
    exact (hzero c hc.1 hc.2.le).symm
  have := tendsto_nhds_unique ht1 ht0
  rw [h1] at this
  norm_num at this

/-- **Positivity from the end values.** Where 4ξ − kξ² + A ≤ 0 on [2, ∞), a regular solution with L(1) = 1 that is
positive at ξ = 2 and at ξ = c is positive on [2, c]. -/
theorem pos_of_ends {A c : ℝ} {L L' : ℝ → ℝ} (hk3 : |k| ≤ 3) (hA3 : |A| ≤ 3) (hs : Sol k A L L') (h1 : L 1 = 1)
    (hN : ∀ x, 2 ≤ x → 4 * x - k * x ^ 2 + A ≤ 0) (h2 : 0 < L 2) (hc : 0 < L c) :
    ∀ x ∈ Icc 2 c, 0 < L x := by
  intro x hx
  have h2c : (2 : ℝ) ≤ c := hx.1.trans hx.2
  have hcont : ContinuousOn L (Icc 2 c) := sol_continuousOn hs (by norm_num)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h2c) hcont
  by_contra hcon
  push Not at hcon
  have hLm : L m ≤ 0 := (hmin hx).trans hcon
  have hm2 : 2 < m := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hLm; linarith
  have hmc : m < c := by
    rcases hm.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hLm; linarith
  have hloc : IsLocalMin L m := by
    filter_upwards [Icc_mem_nhds hm2 hmc] with y hy
    exact hmin hy
  have hd0 : L' m = 0 := hloc.hasDerivAt_eq_zero (hs m (by linarith)).1
  rcases hLm.lt_or_eq with hneg | heq
  · -- the first zero after m, then the mean value theorem against the monotone Q = L P
    obtain ⟨z, hz, hz0, hneg'⟩ := first_zero (f := fun y => -L y) hmc.le
      (by
        have := (sol_continuousOn hs (a := m) (b := c) (by linarith)).neg
        exact this)
      (by simpa using hneg) (by simp; linarith)
    simp only [neg_eq_zero] at hz0
    obtain ⟨s, hs', hslope⟩ := exists_hasDerivAt_eq_slope L L' hz.1 (sol_continuousOn hs (by linarith))
      (fun y hy => (hs y (by linarith [hy.1])).1)
    have hLs : L s < 0 := by
      have := hneg' s ⟨hs'.1.le, hs'.2⟩
      linarith
    have hL's : 0 < L' s := by
      rw [hslope, hz0, zero_sub]
      exact div_pos (by linarith) (by linarith [hz.1])
    have hmono := H2Tail.Q_monotone (L := L) (L' := L') (N := fun x => 4 * x - k * x ^ 2 + A) (a := 2)
      (by norm_num) (fun y hy => (hs y (by linarith [mem_Ici.mp hy])).1)
      (fun y hy => (hs y (by linarith [mem_Ici.mp hy])).2) (fun y hy => hN y hy)
    have hQ := hmono (mem_Ici.mpr hm2.le) (mem_Ici.mpr (by linarith [hs'.1])) hs'.1.le
    simp only at hQ
    rw [hd0, mul_zero, mul_zero] at hQ
    have hs2 : 0 < s ^ 2 - 1 := by nlinarith [hs'.1]
    have : L s * ((s ^ 2 - 1) * L' s) < 0 := mul_neg_of_neg_of_pos hLs (mul_pos hs2 hL's)
    linarith
  · exact no_double_zero hk3 hA3 hs h1 (by linarith) heq hd0

/-- **The certificate's "over" from one point.** At (k, A) with 4ξ − kξ² + A ≤ 0 on [2, ∞) and the Frobenius piece
positive on [1, 2], it suffices that every solution of the regular system from the Frobenius state at ξ = 2 has
L(T) > 0 and P(T) > 0 at one T ≥ 5/2. -/
theorem overAll_of_end {A T : ℝ} (hk : k ∈ Icc (0 : ℝ) 3) (hA : A ∈ Icc (0 : ℝ) 3) (hT : 5 / 2 ≤ T)
    (hN : ∀ x, 2 ≤ x → 4 * x - k * x ^ 2 + A ≤ 0) (hfro : ∀ ξ ∈ Icc (1 : ℝ) 2, 0 < RL k A (ξ - 1))
    (hcert : ∀ f : ℝ → ℝ × ℝ, f 2 = (RL k A 1, 3 * RLd k A 1) →
      (∀ t ∈ Icc (2 : ℝ) T, HasDerivWithinAt f (vf k A t (f t)) (Icc 2 T) t) → 0 < (f T).1 ∧ 0 < (f T).2) :
    OverAll k A := by
  intro L L' h1 hs
  have hk3 : |k| ≤ 3 := abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
  have hA3 : |A| ≤ 3 := abs_le.mpr ⟨by linarith [hA.1], hA.2⟩
  obtain ⟨he, -⟩ := RegularUnique.regular_eq hk hA h1 hs
  obtain ⟨h2, hd⟩ := RegularUnique.ivp_of_sol (T := T) hk hA h1 hs
  obtain ⟨hLT, hPT⟩ := hcert _ h2 hd
  simp only at hLT hPT
  have hL2 : 0 < L 2 := by
    rw [he 2 ⟨by norm_num, le_rfl⟩]
    exact hfro 2 ⟨by norm_num, le_rfl⟩
  have hpos := pos_of_ends hk3 hA3 hs h1 hN hL2 hLT
  refine ⟨T, hT, fun ξ hξ => ?_, ?_⟩
  · by_cases hξ2 : ξ ≤ 2
    · rw [he ξ ⟨hξ.1, hξ2⟩]
      exact hfro ξ ⟨hξ.1, hξ2⟩
    · push Not at hξ2
      exact hpos ξ ⟨hξ2.le, hξ.2⟩
  · have hT2 : 0 < T ^ 2 - 1 := by nlinarith
    exact pos_of_mul_pos_right hPT hT2.le

end Checked.Quantum.RadialCompare
