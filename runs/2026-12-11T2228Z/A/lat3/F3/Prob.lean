import F3.Defs
import Closure.Bridge3Final

/-! # R3: reader F's probability space and SIVP condition in reader B's form (run 2026-12-11T2228Z), so that run
1028Z's `Bridge3.failC_B` and `Bridge3.condSIVP_B` apply. Statements fixed. -/

namespace F3

open MeasureTheory
open scoped ENNReal

theorem contGauss_eq (α : ℝ) (hα : 0 < α) : ReaderLat3F.contGauss α = ReaderLat3B.noiseMeasure α := by
  sorry

theorem hyps_B {N k q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Ω → Matrix (Fin k) (Fin N) (ZMod q)) (e : Ω → Fin N → ℝ)
    (Z : Ω → Fin N → Fin N → ℤ)
    (hAm : ∀ A₀, MeasurableSet {ω | A ω = A₀}) (he : Measurable e) (hZm : ∀ Z₀, MeasurableSet {ω | Z ω = Z₀})
    (hlaw : ∀ A₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
      P {ω | A ω = A₀ ∧ e ω ∈ S} =
        ((q : ENNReal) ^ (k * N))⁻¹ * Measure.pi (fun _ : Fin N => ReaderLat3F.contGauss α) S)
    (hCI : ∀ A₀ Z₀ (S : Set (Fin N → ℝ)), MeasurableSet S →
      P {ω | A ω = A₀ ∧ Z ω = Z₀ ∧ e ω ∈ S} * P {ω | A ω = A₀} =
        P {ω | A ω = A₀ ∧ Z ω = Z₀} * P {ω | A ω = A₀ ∧ e ω ∈ S}) :
    Measurable (fun ω => colsF (A ω)) ∧ Measurable Z ∧
    (∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S) ∧
    (∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ Z ⁻¹' T ∩ e ⁻¹' S) * P ((fun ω => colsF (A ω)) ⁻¹' {a0}) =
        P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ Z ⁻¹' T) * P ((fun ω => colsF (A ω)) ⁻¹' {a0} ∩ e ⁻¹' S)) := by
  sorry

theorem sivp_B {N k q : ℕ} (γ : ℝ) (A₀ : Matrix (Fin k) (Fin N) (ZMod q)) (z : Fin N → Fin N → ℤ)
    (h : ReaderLat3F.IsSIVPSolution γ A₀ z) :
    ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => colsF A₀ j r)) γ
      (fun i j => ((z i j : ℤ) : ℝ)) := by
  sorry

end F3
