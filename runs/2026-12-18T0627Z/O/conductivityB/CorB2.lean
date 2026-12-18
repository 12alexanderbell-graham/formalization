import Closure.ConductivityCorB

/-!
# O125, reader B, Corollary 1.2 (run 2026-12-18T0627Z)

`closure_B_reading_cor12 : type_of% @ReaderB.reading_cor12`, proved outright: for **every** `c, C` and every pair
`γ₀, γ₁` satisfying reader B's `Thm11At c C` (bounds, `1` near the boundary, differing on positive measure, the same
DN map in reader B's trace-free sense on `B(0,3)`), the paper's construction "copies of the pair in the balls"
gives the `2^m` conductivities on any bounded connected Lipschitz `Ω`. It uses no frozen statement (reader B's
corollary is conditional on `Thm11At`, so OpenAI's theorem is not needed), only:

* `ExistB.goodOn_of_sameDtoN`: the partner of a solution exists on `B(0,3)` (Lax–Milgram + Poincaré), which
  `Thm11At`'s `SameDN` does not assert (the 2026-12-12 adjudication's reason for "not CLOSABLE");
* run 2026-12-17T1827Z's gluing (`GlueA.sameDtoN_of_glue`), scaling (`ScaleA.goodOn_comp`) and `CorA.P`;
* the translation of reader B's notions (`CorB.sameDN_iff`, …).

Reader B's `γ₀, γ₁` are only a.e. strongly measurable on `B(0,3)`; the construction uses measurable
modifications (`AEStronglyMeasurable.mk`), which changes nothing reader B's statement sees on `B(0,3)` up to null
sets, and the glued `γ_ε` equal `1` at every point of `Ω` off the balls, as reader B requires.
-/

namespace CorB

open MeasureTheory Filter Topology Set GlueA ScaleA
open scoped ENNReal

theorem closure_B_reading_cor12 : type_of% @ReaderB.reading_cor12 := by
  intro c C hT Ω hΩ m _ a ρ hρ hcl hdisj
  classical
  obtain ⟨γ₀, γ₁, ha₀, ha₁, hone₀, _, hdiff, hS⟩ := hT
  have hc : 0 < c := ha₀.1
  have hcC : c < C := ha₀.2.1
  set μ3 := volume.restrict ReaderA.Ω₃ with hμ3
  -- measurable modifications on `B(0,3)`
  let Γ : Bool → ReaderA.E 3 → ℝ := fun e =>
    if e then ha₁.2.2.1.mk γ₁ else ha₀.2.2.1.mk γ₀
  have hΓm : ∀ e, Measurable (Γ e) := by
    intro e; cases e
    · exact ha₀.2.2.1.stronglyMeasurable_mk.measurable
    · exact ha₁.2.2.1.stronglyMeasurable_mk.measurable
  have hΓ0 : Γ false =ᵐ[μ3] γ₀ := ha₀.2.2.1.ae_eq_mk.symm
  have hΓ1 : Γ true =ᵐ[μ3] γ₁ := ha₁.2.2.1.ae_eq_mk.symm
  have hΓb : ∀ e, ∀ᵐ x ∂μ3, c ≤ Γ e x ∧ Γ e x ≤ C := by
    intro e; cases e
    · filter_upwards [hΓ0, ha₀.2.2.2] with x h1 h2; rw [h1]; exact h2
    · filter_upwards [hΓ1, ha₁.2.2.2] with x h1 h2; rw [h1]; exact h2
  have h1C : c ≤ 1 ∧ 1 ≤ C := c_le_one_le_C ha₀.2.2.2 hone₀
  -- the DN maps of the modifications agree
  have hSA : ReaderA.SameDtoN ReaderA.Ω₃ (Γ false) (Γ true) :=
    sameDtoN_congr_ae hΓ0.symm hΓ1.symm (sameDN_iff.1 hS)
  have hcondΓ : ∀ e, ReaderA.IsConductivity ReaderA.Ω₃ c C (Γ e) := fun e =>
    ⟨(hΓm e).aestronglyMeasurable, hΓb e⟩
  have hbR : ReaderA.Ω₃ ⊆ Metric.closedBall 0 3 := Metric.ball_subset_closedBall
  have hgoodΓ : ∀ e e', GoodOn ReaderA.Ω₃ (Γ e) (Γ e') := by
    intro e e'
    cases e <;> cases e'
    · exact ExistB.goodOn_self
    · exact ExistB.goodOn_of_sameDtoN (by norm_num) hbR hc hcC.le (hcondΓ true) hSA
    · exact ExistB.goodOn_of_sameDtoN (by norm_num) hbR hc hcC.le (hcondΓ false)
        (ExistB.sameDtoN_symm hSA)
    · exact ExistB.goodOn_self
  -- the modifications differ on a set of positive measure
  have hΓpos : ∀ e e' : Bool, e ≠ e' →
      0 < volume ({y | Γ e y ≠ Γ e' y} ∩ ReaderA.Ω₃) := by
    have hb : MeasurableSet ReaderA.Ω₃ := Metric.isOpen_ball.measurableSet
    have h01 : 0 < volume ({y | Γ false y ≠ Γ true y} ∩ ReaderA.Ω₃) := by
      have hset : ({y | Γ false y ≠ Γ true y} ∩ ReaderA.Ω₃ : Set (ReaderA.E 3)) =ᵐ[volume]
          {x | x ∈ ReaderB.ball3 ∧ γ₀ x ≠ γ₁ x} := by
        have h0' := (ae_restrict_iff' hb).1 hΓ0
        have h1' := (ae_restrict_iff' hb).1 hΓ1
        filter_upwards [h0', h1'] with x hx0 hx1
        apply propext
        constructor
        · rintro ⟨hne, hxb⟩
          refine ⟨hxb, ?_⟩
          have hne' : Γ false x ≠ Γ true x := hne
          rwa [hx0 hxb, hx1 hxb] at hne'
        · rintro ⟨hxb, hne⟩
          refine ⟨?_, hxb⟩
          show Γ false x ≠ Γ true x
          rw [hx0 hxb, hx1 hxb]; exact hne
      rw [measure_congr hset]
      exact hdiff
    intro e e' hne
    cases e <;> cases e'
    · exact absurd rfl hne
    · exact h01
    · have : ({y | Γ true y ≠ Γ false y} ∩ ReaderA.Ω₃ : Set (ReaderA.E 3)) =
          {y | Γ false y ≠ Γ true y} ∩ ReaderA.Ω₃ := by
        ext y; simp only [mem_inter_iff, mem_setOf_eq, ne_comm]
      rw [this]; exact h01
    · exact absurd rfl hne
  -- the glued conductivities (run 2026-12-17T1827Z's construction, `CorA.closure_A_reading_cor_1_2`)
  let B : Fin m → Set (ReaderA.E 3) := fun i => Metric.ball (a i) (ρ i)
  let γ : (Fin m → Bool) → ReaderA.E 3 → ℝ := fun ε x =>
    1 + ∑ i, (B i).indicator (fun y => Γ (ε i) (CorA.P (a i) (ρ i) y) - 1) x
  have hval : ∀ ε i, ∀ x ∈ B i, γ ε x = Γ (ε i) (CorA.P (a i) (ρ i) x) := by
    intro ε i x hx
    simp only [γ]
    rw [Finset.sum_eq_single i]
    · simp [hx]
    · intro j _ hji
      have hxj : x ∉ B j := fun hxj => Set.disjoint_left.1 (hdisj hji) hxj hx
      simp [hxj]
    · simp
  have hout : ∀ ε, ∀ x, (∀ i, x ∉ B i) → γ ε x = 1 := by
    intro ε x hx
    simp only [γ]
    rw [Finset.sum_eq_zero (fun i _ => by simp [hx i]), add_zero]
  have hPm : ∀ i, Measurable (CorA.P (a i) (ρ i)) := fun i =>
    (me (3 / ρ i) (-((3 / ρ i) • a i)) (by have := hρ i; positivity)).measurable
  have hγm : ∀ ε, Measurable (γ ε) := by
    intro ε
    refine measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)
    exact (((hΓm _).comp (hPm i)).sub measurable_const).indicator Metric.isOpen_ball.measurableSet
  have hΩo : IsOpen Ω := hΩ.2.1
  have hBΩ : ∀ i, B i ⊆ Ω := fun i => Metric.ball_subset_closedBall.trans (hcl i)
  have hbounds : ∀ ε, ∀ᵐ x ∂(volume.restrict Ω), c ≤ γ ε x ∧ γ ε x ≤ C := by
    intro ε
    have hi : ∀ i, ∀ᵐ x ∂volume, x ∈ B i → c ≤ γ ε x ∧ γ ε x ≤ C := by
      intro i
      have h0 : ∀ᵐ y ∂volume, y ∈ ReaderA.Ω₃ → c ≤ Γ (ε i) y ∧ Γ (ε i) y ≤ C :=
        (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 (hΓb (ε i))
      have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
      have h0' : ∀ᵐ y ∂(Measure.map (CorA.P (a i) (ρ i)) volume),
          y ∈ ReaderA.Ω₃ → c ≤ Γ (ε i) y ∧ Γ (ε i) y ≤ C := by
        show ∀ᵐ y ∂(Measure.map (aff (3 / ρ i) (-((3 / ρ i) • a i))) volume), _
        rw [map_vol _ _ hs]
        exact Measure.ae_smul_measure h0 _
      filter_upwards [ae_of_ae_map (hPm i).aemeasurable h0'] with x hx hxB
      rw [hval ε i x hxB]
      have e := CorA.pre_ball (a i) (hρ i)
      rw [Set.ext_iff] at e
      exact hx ((e x).2 hxB)
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_all_iff.2 hi] with x hx
    by_cases hxB : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := hxB; exact hx i hi
    · push Not at hxB; rw [hout ε x hxB]; exact h1C
  have hcond : ∀ ε, ReaderA.IsConductivity Ω c C (γ ε) := fun ε =>
    ⟨(hγm ε).aestronglyMeasurable, hbounds ε⟩
  have houtΩ : ∀ ε, ∀ x ∈ Ω \ ⋃ i, B i, γ ε x = 1 := by
    intro ε x hx
    exact hout ε x (fun i hi => hx.2 (mem_iUnion.2 ⟨i, hi⟩))
  refine ⟨γ, fun ε => ⟨hc, hcC, hcond ε⟩, houtΩ, fun ε ε' => ?_, fun ε ε' hne => ?_⟩
  · rw [sameDN_iff]
    refine sameDtoN_of_glue hΩo.measurableSet (fun i => Metric.isOpen_ball.measurableSet) hBΩ
      hdisj hc (hcond ε) (hcond ε') (fun x hx => by rw [houtΩ ε x hx, houtΩ ε' x hx])
      (fun i => ?_)
    have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
    have hg : GoodOn (CorA.P (a i) (ρ i) ⁻¹' ReaderA.Ω₃)
        (fun x => Γ (ε i) (CorA.P (a i) (ρ i) x)) (fun x => Γ (ε' i) (CorA.P (a i) (ρ i) x)) :=
      goodOn_comp (3 / ρ i) hs (-((3 / ρ i) • a i)) Metric.isOpen_ball.measurableSet
        (hgoodΓ _ _)
    rw [CorA.pre_ball _ (hρ i)] at hg
    exact CorA.goodOn_congr Metric.isOpen_ball.measurableSet (fun x hx => hval ε i x hx)
      (fun x hx => hval ε' i x hx) hg
  · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
      by_contra h; push Not at h; exact hne (funext h)
    have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
    set S : Set (ReaderA.E 3) := {y | Γ (ε i) y ≠ Γ (ε' i) y} ∩ ReaderA.Ω₃ with hS
    have hSm : MeasurableSet S :=
      (measurableSet_eq_fun (hΓm _) (hΓm _)).compl.inter Metric.isOpen_ball.measurableSet
    have hSpos : 0 < volume S := hΓpos _ _ hi
    have hpre : volume (CorA.P (a i) (ρ i) ⁻¹' S) = jac (n := 3) (3 / ρ i) * volume S := by
      rw [← Measure.map_apply (hPm i) hSm]
      show Measure.map (aff (3 / ρ i) (-((3 / ρ i) • a i))) volume S = _
      rw [map_vol _ _ hs]
      rfl
    have hsub : CorA.P (a i) (ρ i) ⁻¹' S ⊆ {x | x ∈ Ω ∧ γ ε x ≠ γ ε' x} := by
      intro x hx
      have hxB : x ∈ B i := by
        have : x ∈ CorA.P (a i) (ρ i) ⁻¹' ReaderA.Ω₃ := hx.2
        rwa [CorA.pre_ball _ (hρ i)] at this
      refine ⟨hBΩ i hxB, ?_⟩
      rw [hval ε i x hxB, hval ε' i x hxB]
      exact hx.1
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [hpre]
    exact ENNReal.mul_pos (jac_ne_zero _ hs) hSpos.ne'

end CorB
