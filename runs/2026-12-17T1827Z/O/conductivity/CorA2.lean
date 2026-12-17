import Closure.ConductivityCorA

/-!
# O125, reader A, Corollary 1.2: the assembly (run 2026-12-17T1827Z)

`closure_A_reading_cor_1_2 : type_of% @ReaderA.reading_cor_1_2`, from the frozen
`main_nonuniqueness` (through `ConductivityClosure.frozen_reps`), with no named facts.
-/

namespace CorA

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA ScaleA
open scoped ENNReal

theorem c_le_one_le_C {γ₀ γ₀' : R3 → ℝ} {c C r : ℝ} (hr3 : r < 3)
    (hb₀ : ∀ᵐ x ∂ballMeasure, c ≤ γ₀ x ∧ γ₀ x ≤ C) (hae₀ : γ₀' =ᵐ[ballMeasure] γ₀)
    (hone : ∀ x : R3, r < ‖x‖ → γ₀' x = 1) : c ≤ 1 ∧ 1 ≤ C := by
  by_contra h
  have hae : ∀ᵐ x ∂ballMeasure, x ∉ {x : R3 | r < ‖x‖} := by
    filter_upwards [hb₀, hae₀] with x hb he hx
    apply h
    rw [← hone x hx, he]
    exact hb
  have h0 : ballMeasure {x : R3 | r < ‖x‖} = 0 := measure_eq_zero_iff_ae_notMem.2 hae
  rw [ballMeasure, Measure.restrict_apply (measurableSet_lt measurable_const measurable_norm)] at h0
  have hopen : IsOpen ({x : R3 | r < ‖x‖} ∩ ball) :=
    (isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball
  set t : ℝ := (max r 0 + 3) / 2
  have ht0 : 0 ≤ t := by have := le_max_right r 0; positivity
  obtain ⟨x₀, hn⟩ := exists_norm_eq R3 ht0
  have hx0 : x₀ ∈ {x : R3 | r < ‖x‖} ∩ ball := by
    refine ⟨?_, ?_⟩
    · show r < _; rw [hn]; have := le_max_left r 0; have := max_lt hr3 (by norm_num : (0:ℝ) < 3)
      simp only [t]; linarith
    · show _ ∈ Metric.ball (0 : R3) 3
      rw [Metric.mem_ball, dist_zero_right, hn]
      have := max_lt hr3 (by norm_num : (0:ℝ) < 3)
      simp only [t]; linarith
  exact hopen.measure_ne_zero volume ⟨_, hx0⟩ h0

theorem closure_A_reading_cor_1_2 : type_of% @ReaderA.reading_cor_1_2 := by
  obtain ⟨γ₀, γ₁, γ₀', γ₁', c, C, r, Λ, hc, hcC, hr3, hm₀, hm₁, hm₀', hm₁', hb₀, hb₁, hae₀, hae₁,
    hone, hpos, hD₀, hD₁⟩ := frozen_reps
  have h1C : c ≤ 1 ∧ 1 ≤ C := c_le_one_le_C hr3 hb₀ hae₀ (fun x hx => (hone x hx).1)
  refine ⟨c, C, hc, hcC, ?_, ?_⟩
  · -- Theorem 1.1 at the same constants (as in `ConductivityDensity.closure_A_reading_thm_1_1`)
    refine ⟨γ₀', γ₁', ⟨hm₀'.aestronglyMeasurable, ae_bounds_congr hae₀ hb₀⟩,
      ⟨hm₁'.aestronglyMeasurable, ae_bounds_congr hae₁ hb₁⟩, ?_, ballMeasure_set_pos hae₀ hae₁ hpos, ?_⟩
    · refine ⟨{x | r < ‖x‖}, isOpen_lt continuous_const continuous_norm, ?_,
        fun x hx => hone x hx.1⟩
      rw [ReaderA.Ω₃, frontier_ball _ (by norm_num)]
      intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      show r < ‖x‖
      rw [hx]
      exact hr3
    · intro u₀ G₀ u₁ G₁ hs₀ hs₁ hd v Gv hv
      obtain ⟨φ, hφ, hl1, hl2⟩ := hd.2
      exact transfer ConductivityDensity.densityBridge hD₀ hD₁ hm₀ hm₁ (abs_le_of_bounds hc hb₀)
        (abs_le_of_bounds hc hb₁) hae₀ hae₁
        hs₀.1.1 hs₀.1.2.1 hs₁.1.1 hs₁.1.2.1 hv.1 hv.2.1 (weakGrad_coord hs₀.1.2.2)
        (weakGrad_coord hs₁.1.2.2) (weakGrad_coord hv.2.2)
        (fun f hf => hs₀.2 f (gradient f) (readerA_isH10_test hf))
        (fun f hf => hs₁.2 f (gradient f) (readerA_isH10_test hf))
        φ hφ (tendsto_jet hφ (hs₀.1.1.sub hs₁.1.1) (hs₀.1.2.1.sub hs₁.1.2.1) hl1 hl2)
  · intro Ω hΩ m _ a ρ hρ hdisj hcl
    classical
    let Γ : Fin 2 → R3 → ℝ := fun e => if e = 0 then γ₀ else γ₁
    have hΓm : ∀ e, Measurable (Γ e) := by
      intro e; by_cases he : e = 0 <;> simp [Γ, he, hm₀, hm₁]
    have hΓb : ∀ e, ∀ᵐ x ∂ballMeasure, c ≤ Γ e x ∧ Γ e x ≤ C := by
      intro e; by_cases he : e = 0 <;> simp [Γ, he, hb₀, hb₁]
    have hΓD : ∀ e, IsDirichletToNeumann (Γ e) Λ := by
      intro e; by_cases he : e = 0 <;> simp [Γ, he, hD₀, hD₁]
    have hΓpos : ∀ e e' : Fin 2, e ≠ e' → 0 < ballMeasure {y | Γ e y ≠ Γ e' y} := by
      intro e e' hee
      fin_cases e <;> fin_cases e' <;> simp_all [Γ, ne_comm]
    let B : Fin m → Set (ReaderA.E 3) := fun i => Metric.ball (a i) (ρ i)
    let γ : (Fin m → Fin 2) → ReaderA.E 3 → ℝ := fun ε x =>
      1 + ∑ i, (B i).indicator (fun y => Γ (ε i) (P (a i) (ρ i) y) - 1) x
    have hval : ∀ ε i, ∀ x ∈ B i, γ ε x = Γ (ε i) (P (a i) (ρ i) x) := by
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
    have hPm : ∀ i, Measurable (P (a i) (ρ i)) := fun i =>
      (me (3 / ρ i) (-((3 / ρ i) • a i)) (by have := hρ i; positivity)).measurable
    have hγm : ∀ ε, Measurable (γ ε) := by
      intro ε
      refine measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)
      exact (((hΓm _).comp (hPm i)).sub measurable_const).indicator Metric.isOpen_ball.measurableSet
    have hΩo : IsOpen Ω := hΩ.2.2.1
    have hBΩ : ∀ i, B i ⊆ Ω := fun i => subset_closure.trans (hcl i).2
    have hbounds : ∀ ε, ∀ᵐ x ∂(volume.restrict Ω), c ≤ γ ε x ∧ γ ε x ≤ C := by
      intro ε
      have hi : ∀ i, ∀ᵐ x ∂volume, x ∈ B i → c ≤ γ ε x ∧ γ ε x ≤ C := by
        intro i
        have h0 : ∀ᵐ y ∂volume, y ∈ ReaderA.Ω₃ → c ≤ Γ (ε i) y ∧ Γ (ε i) y ≤ C :=
          (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 (hΓb (ε i))
        have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
        have h0' : ∀ᵐ y ∂(Measure.map (P (a i) (ρ i)) volume),
            y ∈ ReaderA.Ω₃ → c ≤ Γ (ε i) y ∧ Γ (ε i) y ≤ C := by
          show ∀ᵐ y ∂(Measure.map (aff (3 / ρ i) (-((3 / ρ i) • a i))) volume), _
          rw [map_vol _ _ hs]
          exact Measure.ae_smul_measure h0 _
        filter_upwards [ae_of_ae_map (hPm i).aemeasurable h0'] with x hx hxB
        rw [hval ε i x hxB]
        have e := pre_ball (a i) (hρ i)
        rw [Set.ext_iff] at e
        exact hx ((e x).2 hxB)
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_all_iff.2 hi] with x hx
      by_cases hxB : ∃ i, x ∈ B i
      · obtain ⟨i, hi⟩ := hxB; exact hx i hi
      · push_neg at hxB; rw [hout ε x hxB]; exact h1C
    have hcond : ∀ ε, ReaderA.IsConductivity Ω c C (γ ε) := fun ε =>
      ⟨(hγm ε).aestronglyMeasurable, hbounds ε⟩
    have houtΩ : ∀ ε, ∀ x ∈ Ω \ ⋃ i, B i, γ ε x = 1 := by
      intro ε x hx
      exact hout ε x (fun i hi => hx.2 (mem_iUnion.2 ⟨i, hi⟩))
    refine ⟨γ, hcond, houtΩ, fun ε ε' => ?_, fun ε ε' hne => ?_⟩
    · refine sameDtoN_of_glue hΩo.measurableSet (fun i => Metric.isOpen_ball.measurableSet) hBΩ
        hdisj hc (hcond ε) (hcond ε') (fun x hx => by rw [houtΩ ε x hx, houtΩ ε' x hx])
        (fun i => ?_)
      have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
      have hg : GoodOn (P (a i) (ρ i) ⁻¹' ReaderA.Ω₃) (fun x => Γ (ε i) (P (a i) (ρ i) x))
          (fun x => Γ (ε' i) (P (a i) (ρ i) x)) :=
        goodOn_comp (3 / ρ i) hs (-((3 / ρ i) • a i)) Metric.isOpen_ball.measurableSet
          (BallA.goodOn_ball (hΓD _) (hΓD _) (hΓm _) (abs_le_of_bounds hc (hΓb _)))
      rw [pre_ball _ (hρ i)] at hg
      exact goodOn_congr Metric.isOpen_ball.measurableSet (fun x hx => hval ε i x hx)
        (fun x hx => hval ε' i x hx) hg
    · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
        by_contra h; push_neg at h; exact hne (funext h)
      have hs : (3 / ρ i) ≠ 0 := by have := hρ i; positivity
      set S : Set R3 := {y | Γ (ε i) y ≠ Γ (ε' i) y} ∩ ball with hS
      have hSm : MeasurableSet S :=
        (measurableSet_eq_fun (hΓm _) (hΓm _)).compl.inter Metric.isOpen_ball.measurableSet
      have hSpos : 0 < volume S := by
        have := hΓpos _ _ hi
        rwa [ballMeasure, Measure.restrict_apply'
          (show MeasurableSet ball from Metric.isOpen_ball.measurableSet)] at this
      have hpre : volume (P (a i) (ρ i) ⁻¹' S) = jac (n := 3) (3 / ρ i) * volume S := by
        rw [← Measure.map_apply (hPm i) hSm]
        show Measure.map (aff (3 / ρ i) (-((3 / ρ i) • a i))) volume S = _
        rw [map_vol _ _ hs]
        rfl
      have hsub : P (a i) (ρ i) ⁻¹' S ⊆ {x | x ∈ Ω ∧ γ ε x ≠ γ ε' x} := by
        intro x hx
        have hxB : x ∈ B i := by
          have : x ∈ P (a i) (ρ i) ⁻¹' ReaderA.Ω₃ := hx.2
          rwa [pre_ball _ (hρ i)] at this
        refine ⟨hBΩ i hxB, ?_⟩
        rw [hval ε i x hxB, hval ε' i x hxB]
        exact hx.1
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [hpre]
      exact ENNReal.mul_pos (jac_ne_zero _ hs) hSpos.ne'

end CorA
