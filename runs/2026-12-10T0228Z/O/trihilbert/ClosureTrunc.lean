import Readings.trihilbert
import OAI.Analysis.TriangularHilbert.Main
import OAI.Analysis.TriangularHilbert.EndpointContinuity

/-! # Target O, family O90: the Finite truncations lemma, first part (a.e. absolute convergence of every truncation and
continuity in `(ε, R)` on `0 < ε < R`), closed from OpenAI's LIBRARY (run 2026-12-10T0228Z).

Row O90 recorded the lemma's continuity as not closed (no frozen statement). The solution's library proves its core
inside the solution's import closure: at a point `z` whose reflected cyclic slices are good
(`ae_cubicSliceGood`, almost every point after `measurePreserving_reflect`) every truncation is integrable
(`CubicSliceGood.integrableOn_annulus`), the truncation is the cyclic hard-kernel output
(`cyclicHard_coordinate_output`, `hardIntegrand_eq_indicator_ae`), and that output is continuous in the endpoints
(`Heat.continuousAt_cyclicHard`). This module imports the library (never the challenge, which restates the same
names). Readers A and B write the integrand `/ (t : ℂ)` and their regions are the library's `annulus` by
definition; reader C writes `* t⁻¹`, the real inverse cast (`div_eq_mul_inv`, `Complex.ofReal_inv`). -/

open OAI.TriangularHilbert MeasureTheory Filter
open scoped Topology

namespace TargetO.TriHilbertTrunc

theorem trunc_eq (F G : Plane → ℂ) (z : Plane) {ε R : ℝ} (h : ε ≤ R) :
    ∫ t in annulus ε R, integrand F G z t =
      Heat.cyclicKernelOutput (cyclicB F) (cyclicC G) (Heat.hardKernel ε R) (-z) := by
  rw [cyclicHard_coordinate_output, integral_congr_ae (hardIntegrand_eq_indicator_ae F G z h),
    integral_indicator (measurableSet_annulus ε R)]

theorem key {F G : Plane → ℂ} {z : Plane} (hz : Heat.CubicSliceGood (cyclicB F) (cyclicC G) (-z)) :
    (∀ ε R : ℝ, 0 < ε → ε < R → IntegrableOn (integrand F G z) (annulus ε R)) ∧
      ContinuousOn (fun e : ℝ × ℝ => ∫ t in annulus e.1 e.2, integrand F G z t)
        {e : ℝ × ℝ | 0 < e.1 ∧ e.1 < e.2} := by
  refine ⟨fun ε R hε hR => hz.integrableOn_annulus hε hR.le, fun e he => ?_⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ =>
      Heat.cyclicKernelOutput (cyclicB F) (cyclicC G) (Heat.hardKernel p.1 p.2) (-z)) e :=
    Heat.continuousAt_cyclicHard hz he.1 he.2
  have hopen : IsOpen {e : ℝ × ℝ | 0 < e.1 ∧ e.1 < e.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [hopen.mem_nhds he] with p hp
  exact trunc_eq F G z hp.2.le

theorem ae_key {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ᵐ z : Plane, (∀ ε R : ℝ, 0 < ε → ε < R → IntegrableOn (integrand F G z) (annulus ε R)) ∧
      ContinuousOn (fun e : ℝ × ℝ => ∫ t in annulus e.1 e.2, integrand F G z t)
        {e : ℝ × ℝ | 0 < e.1 ∧ e.1 < e.2} := by
  filter_upwards [measurePreserving_reflect.quasiMeasurePreserving.ae
    (Heat.ae_cubicSliceGood (cyclicB F) (cyclicC G) (memLp_cyclicB hF) (memLp_cyclicC hG))] with z hz
  exact key hz

/-- An almost-everywhere statement as an explicit null set. -/
theorem null_set {P : Plane → Prop} (h : ∀ᵐ z : Plane, P z) :
    ∃ N : Set Plane, volume N = 0 ∧ ∀ z, z ∉ N → P z :=
  ⟨{z | ¬ P z}, ae_iff.1 h, fun z hz => not_not.1 hz⟩

theorem closure_A_trunc : type_of% @ReaderA.reading_finite_truncations_continuous := by
  intro F G hF hG
  exact ae_key hF hG

theorem closure_B_trunc : type_of% @ReaderB.readingFiniteTruncations := by
  intro F G hF hG
  exact null_set (ae_key hF hG)

theorem closure_C_trunc : type_of% @ReaderC.reading_trihilbert_finite_trunc_a := by
  intro F G hF hG
  have hfun : ∀ p : Plane, (fun t : ℝ => F (p.1 + t, p.2) * G (p.1, p.2 + t) * ((t⁻¹ : ℝ) : ℂ)) = integrand F G p := by
    intro p; funext t; rw [integrand, div_eq_mul_inv, Complex.ofReal_inv]
  obtain ⟨N, hN, h⟩ := null_set (ae_key hF hG)
  refine ⟨N, hN, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp
  refine ⟨fun ε R hε hR => ?_, ?_⟩
  · rw [hfun p]; exact h1 ε R hε hR
  · unfold ReaderC.B ReaderC.truncSet
    simp only [hfun p]
    exact h2

end TargetO.TriHilbertTrunc

#print axioms TargetO.TriHilbertTrunc.closure_A_trunc
#print axioms TargetO.TriHilbertTrunc.closure_B_trunc
#print axioms TargetO.TriHilbertTrunc.closure_C_trunc
