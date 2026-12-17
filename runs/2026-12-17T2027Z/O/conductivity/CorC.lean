import Closure.ConductivityCorA2

/-!
# O125, reader C, Corollary 1.2, part 1: reader A's gluing on any open set (run 2026-12-17T2027Z)

`localized_open` is the second half of `CorA.closure_A_reading_cor_1_2` (run 2026-12-17T1827Z) with the domain
hypothesis reduced to `IsOpen Ω` (that proof used nothing else about `Ω`) and two facts exposed that reader C needs:
every glued conductivity is `Measurable`, and it is `1` at every point outside the balls (in or out of `Ω`).
The proof is that run's, unchanged apart from the hypotheses it starts from.
-/

namespace CorC

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA ScaleA CorA
open scoped ENNReal

theorem localized_open : ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ Ω : Set R3, IsOpen Ω → ∀ m : ℕ, ∀ a : Fin m → R3, ∀ ρ : Fin m → ℝ, (∀ i, 0 < ρ i) →
      Pairwise (fun i j => Disjoint (Metric.ball (a i) (ρ i)) (Metric.ball (a j) (ρ j))) →
      (∀ i, Metric.ball (a i) (ρ i) ⊆ Ω) →
      ∃ γ : (Fin m → Fin 2) → R3 → ℝ, (∀ ε, Measurable (γ ε)) ∧
        (∀ ε, ReaderA.IsConductivity Ω c C (γ ε)) ∧
        (∀ ε x, (∀ i, x ∉ Metric.ball (a i) (ρ i)) → γ ε x = 1) ∧
        (∀ ε ε', ReaderA.SameDtoN Ω (γ ε) (γ ε')) ∧
        (∀ ε ε', ε ≠ ε' → 0 < volume {x | x ∈ Ω ∧ γ ε x ≠ γ ε' x}) := by
  obtain ⟨γ₀, γ₁, γ₀', γ₁', c, C, r, Λ, hc, hcC, hr3, hm₀, hm₁, hm₀', hm₁', hb₀, hb₁, hae₀, hae₁,
    hone, hpos, hD₀, hD₁⟩ := frozen_reps
  have h1C : c ≤ 1 ∧ 1 ≤ C := c_le_one_le_C hr3 hb₀ hae₀ (fun x hx => (hone x hx).1)
  refine ⟨c, C, hc, hcC, ?_⟩
  intro Ω hΩo m a ρ hρ hdisj hBΩ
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
  refine ⟨γ, hγm, hcond, hout, fun ε ε' => ?_, fun ε ε' hne => ?_⟩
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


end CorC
