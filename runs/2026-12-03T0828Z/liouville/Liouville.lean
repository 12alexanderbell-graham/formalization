import Closure.LiouGradient
import Closure.LiouPolyIntegrate

/-!
# Liouville's theorem for harmonic functions of polynomial growth on `ℝⁿ` (run 2026-12-03T0828Z)

General tool, absent from Mathlib (which has the mean value property and Liouville only in the
plane): a `C²` function on `ℝⁿ` with zero coordinate Laplacian and `|u(x)| ≤ C (1 + ‖x‖)^k` is a
polynomial of total degree `≤ k`. Induction on `k`: the mean value property (`Closure.LiouMeanValue`) gives
smoothness and the gradient estimate `|∂ᵢu(x)| ≤ K R⁻¹ sup_{B(x,R)} |u|` (`Closure.LiouGradient`), so each
`∂ᵢu` is harmonic of growth `k - 1` (and zero for `k = 0`); a function whose partials are
polynomials of degree `≤ k - 1` is a polynomial of degree `≤ k` (`Closure.LiouPolyIntegrate`).
-/

namespace HarmonicMV

theorem liouville_poly : ∀ (k n : ℕ) (u : E n → ℝ), Harm u → Growth k u →
    ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ k ∧ u = HarmonicPI.fP q := by
  intro k
  induction k with
  | zero =>
    intro n u h hg
    have hd : Differentiable ℝ u := (harm_contDiff_top h).differentiable (by simp)
    obtain ⟨q, hq, rfl⟩ := HarmonicPI.const_of_pd_zero hd fun i => pd_eq_zero_of_bounded h hg i
    exact ⟨q, hq, rfl⟩
  | succ k ih =>
    intro n u h hg
    have hd : Differentiable ℝ u := (harm_contDiff_top h).differentiable (by simp)
    have hp : ∀ i : Fin n, ∃ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ k ∧
        pd i u = HarmonicPI.fP q := fun i => ih n (pd i u) (harm_pd h i) (growth_pd h hg i)
    choose p hpd hpe using hp
    exact HarmonicPI.poly_of_pd_poly hd p hpd hpe

end HarmonicMV

#print axioms HarmonicMV.liouville_poly
