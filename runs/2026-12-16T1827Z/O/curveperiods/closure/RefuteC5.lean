import Mathlib
import Readings.CurveC
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Reader C's claim 5 is false as read (run 2026-12-16T1827Z, row O175)

Reader C (`runs/2026-12-16T1227Z/O/curveperiods/C/reading.lean`, `reading_subspace_projective`) takes the selected
finite places as a `Finset (SelectedFinitePlace K)`; a selection is a place `v` together with an embedding
`ι : K →+* ℚ̄_p` inducing it, so one place can be selected twice through two different embeddings, with a system
of forms each time. The subspace theorem (and OpenAI's frozen `projective_subspace`) takes one system per place.
Counted twice, the place makes the left side the square of its factor, and the statement fails:

`K` quadratic, `v` a ramified place (`NumberField.exists_not_isUnramifiedAt_int`: `e ≥ 2`, so `deg v ≥ 2`), two
different embeddings `ι₁ ≠ ι₂` inducing `v` (OpenAI's `PPlace.card_fiber`: there are `deg v` of them), all forms
the identity, `ε = 1/2`, `x_k = (1, p^k)`. Left side `p^{-2k} · (p^{-k·deg v})² ≤ p^{-6k}`, height `p^{2k}`, right
side `p^{-5k}`: every `x_k` (`k ≥ 1`) is a solution, and no two of them lie in one proper subspace of `K²`.
-/

namespace TargetO.CurveRefuteC5

theorem reading_C5_false : ¬ (type_of% @ReaderCurveC.reading_subspace_projective) := by
  sorry

end TargetO.CurveRefuteC5

#print axioms TargetO.CurveRefuteC5.reading_C5_false
