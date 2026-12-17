import Closure.ConductivityBallA2
import Closure.ConductivityScale2

/-!
# O125, reader A, Corollary 1.2 closed from the frozen `main_nonuniqueness` (run 2026-12-17T1827Z)
-/

namespace CorA

open MeasureTheory Filter Topology Set
open OAI.ScalarConductivity ConductivityClosure GlueA ScaleA
open scoped ENNReal

/-- `GoodOn B` depends only on the conductivities' values on `B`. -/
theorem goodOn_congr {n : ℕ} {B : Set (ReaderA.E n)} (hB : MeasurableSet B)
    {γ γ' δ δ' : ReaderA.E n → ℝ} (h1 : ∀ x ∈ B, γ x = δ x) (h2 : ∀ x ∈ B, γ' x = δ' x)
    (h : GoodOn B δ δ') : GoodOn B γ γ' := by
  have en : ∀ {γ δ : ReaderA.E n → ℝ}, (∀ x ∈ B, γ x = δ x) → ∀ G H,
      ReaderA.energy B γ G H = ReaderA.energy B δ G H := by
    intro γ δ hγ G H
    exact setIntegral_congr_fun hB (fun x hx => by rw [hγ x hx])
  intro u G hs
  have hs' : ReaderA.IsWeakSolution B δ u G :=
    ⟨hs.1, fun φ Gφ hφ => by rw [← en h1]; exact hs.2 φ Gφ hφ⟩
  obtain ⟨u', G', hH, hE⟩ := h u G hs'
  exact ⟨u', G', hH, fun v Gv hv => by rw [en h1, en h2]; exact hE v Gv hv⟩

/-- The affine map sending `B(a, ρ)` onto `B(0, 3)`. -/
noncomputable def P (a : ReaderA.E 3) (ρ : ℝ) : ReaderA.E 3 → ReaderA.E 3 :=
  aff (3 / ρ) (-((3 / ρ) • a))

theorem pre_ball (a : ReaderA.E 3) {ρ : ℝ} (hρ : 0 < ρ) :
    P a ρ ⁻¹' ReaderA.Ω₃ = Metric.ball a ρ := by
  ext x
  simp only [P, aff, mem_preimage, ReaderA.Ω₃, Metric.mem_ball, dist_zero_right]
  rw [← sub_eq_add_neg, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    dist_eq_norm]
  constructor
  · intro h
    have : (3 / ρ) * ‖x - a‖ < (3 / ρ) * ρ := by rw [div_mul_cancel₀ _ hρ.ne']; exact h
    exact lt_of_mul_lt_mul_left this (by positivity)
  · intro h
    calc 3 / ρ * ‖x - a‖ < 3 / ρ * ρ := mul_lt_mul_of_pos_left h (by positivity)
      _ = 3 := div_mul_cancel₀ _ hρ.ne'

end CorA
