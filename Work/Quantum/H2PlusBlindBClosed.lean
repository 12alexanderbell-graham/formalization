import Mathlib
import Work.Quantum.H2PlusBlindClosed
/-!
Closure of the second blind restatement (reader B, Opus, run 2026-12-02T1028Z;
`runs/2026-12-02T1028Z/blindB/H2PlusBlindB.lean`, brief committed alone before it) of the H₂⁺ claim against the
frozen statement `H2PlusBlindClosed.Freeze` of run 2026-11-26T1628Z.

`BlindB` is the reader's theorem statement verbatim (as a proposition; its two operator definitions copied
verbatim into this namespace). Its separation constant is the opposite of the freeze's (A_B = −A), its equations
use `deriv`, and it differs from the freeze in four conjuncts:
* regularity: C² up to the ends (`ContDiffOn ℝ 2` on [1, ∞) and [−1, 1]); the freeze asks continuity on the closed
  ranges and derivatives on the open ones;
* decay: the reader states no limit of L at infinity; the freeze asks L → 0;
* normalizability on (1, ∞) instead of [1, ∞) (the same integral);
* gerade symmetry M(−η) = M(η), which the freeze does not state.

Proved here: `blindB_to_freeze : BlindB → Freeze` (the reader's reading implies the frozen statement; the decay
follows from the equation, positivity and normalizability: past the point where the radial coefficient is
positive the flux (ξ² − 1)L′ is strictly increasing, so either L eventually increases, contradicting
normalizability, or L decreases, and then it tends to zero, again by normalizability), and
`freeze_to_blindB_of_regular`: the freeze with C² regularity up to the ends in place of continuity implies the
reader's reading (the symmetry by replacing M with its even part, which solves the same equation). Not proved
here: that the freeze's continuity at the ends already gives C² regularity there (the regular-singular-point
theory of the two equations); see the run README.
-/

namespace Work.Quantum.H2PlusBlindBClosed
open Set Filter Topology MeasureTheory

/-- Reader B's left-hand side of the ξ equation at R = 2 (verbatim). -/
noncomputable def xiOp (ε A : ℝ) (L : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv (fun x => (x ^ 2 - 1) * deriv L x) ξ + (2 * ε * ξ ^ 2 + 4 * ξ - A) * L ξ

/-- Reader B's left-hand side of the η equation at R = 2 (verbatim). -/
noncomputable def etaOp (ε A : ℝ) (M : ℝ → ℝ) (η : ℝ) : ℝ :=
  deriv (fun y => (1 - y ^ 2) * deriv M y) η + (A - 2 * ε * η ^ 2) * M η

/-- Reader B's statement (verbatim, as a proposition). -/
def BlindB : Prop :=
      ∃ (E ε A : ℝ) (L M : ℝ → ℝ),
        E ∈ Set.Icc (-0.6026342144950 : ℝ) (-0.6026342144949) ∧
        E = ε + 1 / 2 ∧
        ContDiffOn ℝ 2 L (Set.Ici 1) ∧
        ContDiffOn ℝ 2 M (Set.Icc (-1) 1) ∧
        (∀ ξ ∈ Set.Ioi (1 : ℝ), xiOp ε A L ξ = 0) ∧
        (∀ η ∈ Set.Ioo (-1 : ℝ) 1, etaOp ε A M η = 0) ∧
        MeasureTheory.IntegrableOn (fun ξ => ξ ^ 2 * L ξ ^ 2) (Set.Ioi 1) ∧
        (∀ ξ ∈ Set.Ici (1 : ℝ), 0 < L ξ) ∧
        (∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 < M η) ∧
        (∀ η ∈ Set.Icc (-1 : ℝ) 1, M (-η) = M η)

/-- A function bounded below by a positive constant on a half-line is not integrable there. -/
lemma not_integrable_of_ge {f : ℝ → ℝ} {a m : ℝ} (hm : 0 < m) (hf : IntegrableOn f (Ioi a))
    (hge : ∀ x ∈ Ioi a, m ≤ f x) : False := by
  have hc : IntegrableOn (fun _ : ℝ => m) (Ioi a) := by
    refine Integrable.mono' hf aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hm]
    exact hge x hx
  rw [integrableOn_const_iff] at hc
  rcases hc with h | h
  · exact hm.ne' (enorm_eq_zero.1 h)
  · rw [Real.volume_Ioi] at h
    exact lt_irrefl _ h

/-- Decay at infinity from the equation, positivity and normalizability (the radial coefficient
−(2εx² + 4x − A) is positive for x ≥ 3 + |A| when ε ≤ −1). -/
lemma decay {ε A : ℝ} {L : ℝ → ℝ} (hε : ε ≤ -1) (hL2 : ContDiffOn ℝ 2 L (Ici 1))
    (hxi : ∀ ξ ∈ Ioi (1 : ℝ), xiOp ε A L ξ = 0)
    (hint : IntegrableOn (fun ξ => ξ ^ 2 * L ξ ^ 2) (Ioi 1)) (hpos : ∀ ξ ∈ Ici (1 : ℝ), 0 < L ξ) :
    Tendsto L atTop (𝓝 0) := by
  have hLo : ContDiffOn ℝ 2 L (Ioi 1) := hL2.mono Ioi_subset_Ici_self
  have hLd : ∀ x ∈ Ioi (1 : ℝ), DifferentiableAt ℝ L x := fun x hx =>
    (hLo.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hdL : ContDiffOn ℝ 1 (deriv L) (Ioi 1) := hLo.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdLd : ∀ x ∈ Ioi (1 : ℝ), DifferentiableAt ℝ (deriv L) x := fun x hx =>
    (hdL.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  set F : ℝ → ℝ := fun x => (x ^ 2 - 1) * deriv L x with hFdef
  have hFd : ∀ x ∈ Ioi (1 : ℝ), DifferentiableAt ℝ F x := fun x hx =>
    ((differentiableAt_id.pow 2).sub_const 1).mul (hdLd x hx)
  have hFderiv : ∀ x ∈ Ioi (1 : ℝ), deriv F x = -(2 * ε * x ^ 2 + 4 * x - A) * L x := by
    intro x hx
    have := hxi x hx
    unfold xiOp at this
    rw [hFdef]; linarith
  set x₀ : ℝ := 3 + |A| with hx₀
  have hx₀1 : 1 < x₀ := by have := abs_nonneg A; linarith
  have hcoef : ∀ x, x₀ ≤ x → 0 < -(2 * ε * x ^ 2 + 4 * x - A) := by
    intro x hx
    have hA : -A ≤ |A| := neg_le_abs A
    have hx2 : 1 + |A| ≤ x - 2 := by linarith
    have hxx : 0 ≤ x := by linarith [abs_nonneg A]
    have h1 : 2 * x ^ 2 ≤ -(2 * ε) * x ^ 2 := by
      have : (2 : ℝ) ≤ -(2 * ε) := by linarith
      nlinarith [sq_nonneg x]
    nlinarith [abs_nonneg A]
  -- F is strictly increasing on [x₀, ∞)
  have hFmono : StrictMonoOn F (Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) ?_ ?_
    · intro x hx
      exact (hFd x (lt_of_lt_of_le hx₀1 hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (1 : ℝ) < x := lt_trans hx₀1 hx
      rw [hFderiv x hx']
      exact mul_pos (hcoef x (le_of_lt hx)) (hpos x (le_of_lt hx'))
  -- the normalizability contradiction for a positive lower bound on a half-line
  have hbad : ∀ b m, x₀ ≤ b → 0 < m → (∀ x ∈ Ioi b, m ≤ L x) → False := by
    intro b m hb hm hge
    have hsub : Ioi b ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi (by linarith)
    refine not_integrable_of_ge (mul_pos hm hm) (hint.mono_set hsub) ?_
    intro x hx
    have hx1 : (1 : ℝ) < x := hsub hx
    have hLx := hge x hx
    have h1 : m * m ≤ L x ^ 2 := by nlinarith
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : 0 ≤ L x ^ 2 := sq_nonneg _
    nlinarith
  -- case: F ≥ 0 somewhere past x₀ gives L increasing afterwards
  by_cases hcase : ∃ x₁, x₀ ≤ x₁ ∧ 0 ≤ F x₁
  · exfalso
    obtain ⟨x₁, hx₁, hF₁⟩ := hcase
    have hx₁1 : (1 : ℝ) < x₁ := lt_of_lt_of_le hx₀1 hx₁
    have hmono : MonotoneOn L (Ici x₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici x₁) ?_ ?_ ?_
      · intro x hx
        exact (hLd x (lt_of_lt_of_le hx₁1 hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hLd x (lt_trans hx₁1 hx)).differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx1 : (1 : ℝ) < x := lt_trans hx₁1 hx
        have hFx : F x₁ < F x := hFmono hx₁ (le_trans hx₁ (le_of_lt hx)) hx
        have hw : 0 < x ^ 2 - 1 := by nlinarith
        have : 0 < (x ^ 2 - 1) * deriv L x := by
          have := lt_of_le_of_lt hF₁ hFx; simpa [hFdef] using this
        exact le_of_lt (pos_of_mul_pos_right this hw.le)
    exact hbad x₁ (L x₁) hx₁ (hpos x₁ hx₁1.le) (fun x hx => hmono (mem_Ici.2 le_rfl)
      (mem_Ici.2 (le_of_lt hx)) (le_of_lt hx))
  · push Not at hcase
    have hanti : AntitoneOn L (Ici x₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
      · intro x hx
        exact (hLd x (lt_of_lt_of_le hx₀1 hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hLd x (lt_trans hx₀1 hx)).differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx1 : (1 : ℝ) < x := lt_trans hx₀1 hx
        have hw : 0 < x ^ 2 - 1 := by nlinarith
        have hF : (x ^ 2 - 1) * deriv L x < 0 := by
          have := hcase x (le_of_lt hx); simpa [hFdef] using this
        by_contra hc
        push Not at hc
        exact absurd hF (not_lt.2 (mul_nonneg hw.le hc.le))
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact lt_trans ha (hpos x hx)
    · by_contra hne
      rw [Filter.not_eventually] at hne
      -- L x ≥ a for arbitrarily large x, hence (antitone) for every x ≥ x₀
      have hall : ∀ x ∈ Ioi x₀, a ≤ L x := by
        intro x hx
        obtain ⟨y, hy1, hy2⟩ := (hne.and_eventually (eventually_ge_atTop x)).exists
        exact le_trans (not_lt.1 hy1) (hanti (mem_Ici.2 (le_of_lt hx))
          (mem_Ici.2 (le_trans (le_of_lt hx) hy2)) hy2)
      exact hbad x₀ a le_rfl ha hall

theorem blindB_to_freeze : BlindB → H2PlusBlindClosed.Freeze := by
  rintro ⟨E, ε, A, L, M, hE, hEε, hL2, hM2, hxi, heta, hint, hLpos, hMpos, -⟩
  have hε : ε = E - 1 / 2 := by linarith
  have hεle : ε ≤ -1 := by rw [hε]; linarith [hE.2]
  -- radial derivatives
  have hLo : ContDiffOn ℝ 2 L (Ioi 1) := hL2.mono Ioi_subset_Ici_self
  have hLd : ∀ x ∈ Ioi (1 : ℝ), DifferentiableAt ℝ L x := fun x hx =>
    (hLo.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hdL : ContDiffOn ℝ 1 (deriv L) (Ioi 1) := hLo.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdLd : ∀ x ∈ Ioi (1 : ℝ), DifferentiableAt ℝ (deriv L) x := fun x hx =>
    (hdL.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)
  -- angular derivatives
  have hMo : ContDiffOn ℝ 2 M (Ioo (-1) 1) := hM2.mono Ioo_subset_Icc_self
  have hMd : ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ M x := fun x hx =>
    (hMo.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hdM : ContDiffOn ℝ 1 (deriv M) (Ioo (-1) 1) := hMo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdMd : ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv M) x := fun x hx =>
    (hdM.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  refine ⟨E, hE, -A, L, deriv L, M, deriv M, hL2.continuousOn, fun ξ hξ => (hLd ξ hξ).hasDerivAt, ?_,
    hLpos, decay hεle hL2 hxi hint hLpos, ?_, hM2.continuousOn, fun η hη => (hMd η hη).hasDerivAt, ?_, hMpos⟩
  · intro ξ hξ
    have hd : DifferentiableAt ℝ (fun x => (x ^ 2 - 1) * deriv L x) ξ :=
      ((differentiableAt_id.pow 2).sub_const 1).mul (hdLd ξ hξ)
    have h := hxi ξ hξ
    unfold xiOp at h
    convert hd.hasDerivAt using 1
    rw [← hε]; linarith
  · have h : IntegrableOn (fun ξ => L ξ ^ 2 * ξ ^ 2) (Ioi 1) := by
      refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
      ring
    exact (integrableOn_Ici_iff_integrableOn_Ioi).2 h
  · intro η hη
    have hd : DifferentiableAt ℝ (fun x => (1 - x ^ 2) * deriv M x) η :=
      ((differentiableAt_id.pow 2).const_sub 1).mul (hdMd η hη)
    have h := heta η hη
    unfold etaOp at h
    convert hd.hasDerivAt using 1
    rw [← hε]; linarith

/-- The freeze with regularity C² up to the ends in place of continuity (the one conjunct of the reader's reading
the freeze does not state as such). -/
def FreezeRegular : Prop :=
    ∃ E ∈ Icc (-0.6026342144950 : ℝ) (-0.6026342144949), ∃ A : ℝ, ∃ L L' M M' : ℝ → ℝ,
      ContDiffOn ℝ 2 L (Ici 1) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt L (L' ξ) ξ) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt (fun x => (x ^ 2 - 1) * L' x)
        (-((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)) ξ) ∧
      (∀ ξ ∈ Ici (1 : ℝ), 0 < L ξ) ∧
      Tendsto L atTop (𝓝 0) ∧
      MeasureTheory.IntegrableOn (fun ξ => L ξ ^ 2 * ξ ^ 2) (Ici 1) ∧
      ContDiffOn ℝ 2 M (Icc (-1) 1) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt M (M' η) η) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => (1 - x ^ 2) * M' x)
        ((2 * (E - 1 / 2) * η ^ 2 + A) * M η) η) ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, 0 < M η)

theorem freezeRegular_to_freeze : FreezeRegular → H2PlusBlindClosed.Freeze := by
  rintro ⟨E, hE, A, L, L', M, M', hL, a1, a2, a3, a4, a5, hM, a6, a7, a8⟩
  exact ⟨E, hE, A, L, L', M, M', hL.continuousOn, a1, a2, a3, a4, a5, hM.continuousOn, a6, a7, a8⟩

theorem freezeRegular_to_blindB : FreezeRegular → BlindB := by
  rintro ⟨E, hE, A, L, L', M, M', hL2, hL, hLf, hLpos, -, hLint, hM2, hM, hMf, hMpos⟩
  set ε := E - 1 / 2 with hε
  -- the even part of M solves the same equation
  set N : ℝ → ℝ := fun x => (M x + M (-x)) / 2 with hNdef
  have hneg : ContDiffOn ℝ 2 (fun x => M (-x)) (Icc (-1) 1) := by
    refine hM2.comp contDiff_neg.contDiffOn ?_
    intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hN2 : ContDiffOn ℝ 2 N (Icc (-1) 1) := (hM2.add hneg).div_const 2
  have hderivM : ∀ η ∈ Ioo (-1 : ℝ) 1, deriv M η = M' η := fun η hη => (hM η hη).deriv
  have hnegI : ∀ η ∈ Ioo (-1 : ℝ) 1, -η ∈ Ioo (-1 : ℝ) 1 := fun η hη =>
    ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hNder : ∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt N ((M' η - M' (-η)) / 2) η := by
    intro η hη
    have h1 := hM η hη
    have h2 : HasDerivAt (fun x => M (-x)) (M' (-η) * (-1)) η := by
      exact (hM (-η) (hnegI η hη)).comp η (hasDerivAt_neg η)
    convert (h1.add h2).div_const 2 using 1
    ring
  have hevN : ∀ η ∈ Ioo (-1 : ℝ) 1, deriv N =ᶠ[𝓝 η] fun x => (M' x - M' (-x)) / 2 := by
    intro η hη
    filter_upwards [isOpen_Ioo.mem_nhds hη] with x hx
    exact (hNder x hx).deriv
  have hevM : ∀ η ∈ Ioo (-1 : ℝ) 1, deriv M =ᶠ[𝓝 η] M' := by
    intro η hη
    filter_upwards [isOpen_Ioo.mem_nhds hη] with x hx
    exact hderivM x hx
  have hevL : ∀ ξ ∈ Ioi (1 : ℝ), deriv L =ᶠ[𝓝 ξ] L' := by
    intro ξ hξ
    filter_upwards [isOpen_Ioi.mem_nhds hξ] with x hx
    exact (hL x hx).deriv
  refine ⟨E, ε, -A, L, N, hE, by rw [hε]; ring, hL2, hN2, ?_, ?_, ?_, hLpos, ?_, ?_⟩
  · intro ξ hξ
    unfold xiOp
    have hcongr : (fun x => (x ^ 2 - 1) * deriv L x) =ᶠ[𝓝 ξ] fun x => (x ^ 2 - 1) * L' x := by
      filter_upwards [hevL ξ hξ] with x hx
      rw [hx]
    rw [hcongr.deriv_eq, (hLf ξ hξ).deriv]
    ring
  · intro η hη
    unfold etaOp
    have hcongr : (fun y => (1 - y ^ 2) * deriv N y) =ᶠ[𝓝 η]
        fun y => ((1 - y ^ 2) * M' y + (1 - (-y) ^ 2) * M' (-y) * (-1)) / 2 := by
      filter_upwards [hevN η hη] with x hx
      rw [hx]; ring
    have h1 := hMf η hη
    have h2 : HasDerivAt (fun y => (1 - (-y) ^ 2) * M' (-y))
        ((2 * (E - 1 / 2) * (-η) ^ 2 + A) * M (-η) * (-1)) η := by
      exact (hMf (-η) (hnegI η hη)).comp η (hasDerivAt_neg η)
    have h3 : HasDerivAt (fun y => ((1 - y ^ 2) * M' y + (1 - (-y) ^ 2) * M' (-y) * (-1)) / 2)
        (((2 * (E - 1 / 2) * η ^ 2 + A) * M η + (2 * (E - 1 / 2) * (-η) ^ 2 + A) * M (-η) * (-1) * (-1)) / 2)
        η := (h1.add (h2.mul_const (-1))).div_const 2
    rw [hcongr.deriv_eq, h3.deriv]
    simp only [hNdef, hε]
    ring
  · have h := (integrableOn_Ici_iff_integrableOn_Ioi).1 hLint
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    ring
  · intro η hη
    have hη' : -η ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
    simp only [hNdef]
    linarith [hMpos η hη, hMpos (-η) hη']
  · intro η _
    simp only [hNdef, neg_neg]
    ring

end Work.Quantum.H2PlusBlindBClosed
