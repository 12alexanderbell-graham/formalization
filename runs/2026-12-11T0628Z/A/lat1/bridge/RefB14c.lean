import Closure.Bridge1Defs

open QL QL.P01
open scoped ENNReal

namespace ScratchRef1

/-- Reader B's 1.4(c) distance accepts a law with failure mass `ε` (crash / undecodable output, `none`) and otherwise
exactly the target: its `tvd` is `≤ ε`. No `pushB G p` has mass on `none`, and the frozen `Samples` needs
`probability univ = 1`. -/
theorem tvd_failure_mixture {β : Type} (q : Option β → ℝ≥0∞) (hq0 : q none = 0)
    (hq1 : ∑' y, q (some y) = 1) (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    ReaderLat1B.tvd (fun a => Option.elim a ε fun y => (1 - ε) * q (some y)) q ≤ ε := by
  unfold ReaderLat1B.tvd
  set L : Option β → ℝ≥0∞ := fun a => Option.elim a ε fun y => (1 - ε) * q (some y) with hL
  have hpt : ∀ a, (L a - q a) + (q a - L a) ≤ Option.elim a ε fun y => ε * q (some y) := by
    intro a
    cases a with
    | none => simp [L, hq0]
    | some y =>
      simp only [L, Option.elim]
      have h1 : (1 - ε) * q (some y) - q (some y) = 0 := by
        apply tsub_eq_zero_of_le
        calc (1 - ε) * q (some y) ≤ 1 * q (some y) := by gcongr; exact tsub_le_self
          _ = q (some y) := one_mul _
      rw [h1, zero_add, tsub_le_iff_right]
      calc q (some y) = 1 * q (some y) := (one_mul _).symm
        _ ≤ (ε + (1 - ε)) * q (some y) := by gcongr; exact le_add_tsub
        _ = ε * q (some y) + (1 - ε) * q (some y) := add_mul _ _ _
  have hsum : ∑' a, (Option.elim a ε fun y => ε * q (some y)) = 2 * ε := by
    rw [ENNReal.tsum_eq_add_tsum_ite none]
    have h2 : ∑' a : Option β, (if a = none then 0 else Option.elim a ε fun y => ε * q (some y)) =
        ∑' y, ε * q (some y) := by
      rw [← (Option.some_injective β).tsum_eq]
      · simp
      · intro a ha
        cases a with
        | none => simp at ha
        | some y => exact ⟨y, rfl⟩
    calc _ = ε + ∑' y, ε * q (some y) := by
          congr 1
          convert h2
      _ = 2 * ε := by rw [ENNReal.tsum_mul_left, hq1]; simp [two_mul]
  calc (∑' a, ((L a - q a) + (q a - L a))) / 2 ≤ (2 * ε) / 2 := by
        gcongr
        rw [← hsum]
        exact ENNReal.tsum_le_tsum hpt
    _ = ε := by
        rw [mul_comm]
        exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)

/-- `pushB` never puts mass on `none`. -/
example {m : ℕ} (G : Square m) (p : (Fin m → ℤ) → ENNReal) : Bridge1.pushB G p none = 0 := rfl

/-- A set function with total mass `< 1` never `Samples`, whatever the target. -/
example {β : Type} (D : Set β → ℝ) (ε : ℚ) (P : Set β → ℝ) (h : P .univ ≠ 1) : ¬ Samples D ε P :=
  fun hS => h hS.1

end ScratchRef1

#print axioms ScratchRef1.tvd_failure_mixture
