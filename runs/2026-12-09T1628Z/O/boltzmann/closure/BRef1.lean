import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Readings.BoltzmannB
import Readings.BoltzmannC

open MeasureTheory Set Filter

namespace BRef1

/-- Frozen: the body of `relativeEntropy` is the whole `F log(F/M) - F + M` (parse check). -/
example (f : OAI.BoltzmannNonuniqueness.Density) :
    OAI.BoltzmannNonuniqueness.relativeEntropy f =
      ∫ z, (f z * Real.log (f z / OAI.BoltzmannNonuniqueness.maxwellian z.2) - f z +
        OAI.BoltzmannNonuniqueness.maxwellian z.2) := rfl

/-- Frozen: distinctness and the initial condition are a.e. on the uncurried phase space. -/
example (F G : OAI.BoltzmannNonuniqueness.Evolution) (t : ℝ) :
    (F t =ᵐ[volume] G t) = ∀ᵐ z : OAI.BoltzmannNonuniqueness.Phase, F t z = G t z := rfl

/-- Reader B: `F₁ t =ᵐ[volume] F₂ t` is a.e. in the torus variable only, with equality of whole
velocity profiles. -/
example (F₁ F₂ : ReaderBzB.Dens) (t : ℝ) :
    (F₁ t =ᵐ[volume] F₂ t) = ∀ᵐ x : ReaderBzB.Tor, F₁ t x = F₂ t x := rfl

/-- Reader C: the local mass clause only admits the zero test (a velocity-independent test that
vanishes for large `|v|` vanishes everywhere). -/
theorem readerC_mass_test_zero (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ)
    (hφ : ReaderBzC.IsTest φ) (hv : ∀ t x v w, φ t x v = φ t x w) : ∀ t x v, φ t x v = 0 := by
  obtain ⟨-, -, R, hR⟩ := hφ
  intro t x v
  obtain ⟨w, hw⟩ : ∃ w : ReaderBzC.Vel, R < ‖w‖ := by
    obtain ⟨u, hu⟩ := exists_norm_eq ReaderBzC.Vel (by positivity : (0 : ℝ) ≤ |R| + 1)
    exact ⟨u, by rw [hu]; linarith [le_abs_self R]⟩
  rw [hv t x v w]
  exact hR t x w (Or.inr hw)

end BRef1
