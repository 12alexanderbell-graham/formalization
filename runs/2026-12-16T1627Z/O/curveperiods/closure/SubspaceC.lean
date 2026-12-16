import Mathlib
import Readings.CurveC
import Closure.CurveCBridgeSub

/-!
Closure for reader C's `reading_subspace_integer` (run 2026-12-16T1227Z, target O, curve periods)
against OpenAI's frozen statement `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`:
frozen ⇒ reading. The field inclusion is `TargetO.CurveCBridgeSub.fieldF_le`; `det ≠ 0` gives the
linear independence of the rows; the reading's strict `<` gives the frozen `≤`.
-/

namespace TargetO.CurveSubspaceC

/-- The sup norm of an integer vector is the sup norm of its real image. -/
lemma norm_eq_norm_cast {n : ℕ} (x : Fin n → ℤ) : ‖x‖ = ‖fun j => (x j : ℝ)‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have := norm_le_pi_norm (fun j => (x j : ℝ)) i
    rwa [Int.norm_cast_real] at this
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm x i

theorem subint_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
    type_of% @ReaderCurveC.reading_subspace_integer := by
  intro n hn A hAF hA T B hB ε hε
  obtain ⟨U, hU, hx⟩ := h T (Fin n) (by simpa using hn) A (fun p => B p.val)
    (Matrix.linearIndependent_rows_of_det_ne_zero hA)
    (fun p => Matrix.linearIndependent_rows_of_det_ne_zero (hB p.val p.2).1)
    (fun i j => TargetO.CurveCBridgeSub.fieldF_le (hAF i j))
    (fun p i j => (hB p.val p.2).2 i j) ε hε
  refine ⟨U, hU, fun x hx0 hlt => hx x hx0 ?_⟩
  rw [norm_eq_norm_cast x]
  refine le_of_eq_of_le ?_ hlt.le
  congr 1
  exact Finset.prod_coe_sort T
    (fun p => ∏ i, ReaderCurveC.padicAbs p (∑ j, B p i j * ((x j : ℤ) : PadicAlgCl p.1)))

end TargetO.CurveSubspaceC

#print axioms TargetO.CurveSubspaceC.subint_closes_C
