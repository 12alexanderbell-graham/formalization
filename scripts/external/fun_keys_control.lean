import Mathlib
import FunKeys

/-! Controls for `#fun_keys`'s UNIVSPLIT report (run 2026-12-17T0427Z). Elaborate with `FunKeys` built (as
`compile_closure.sh` builds it): exactly ONE hit is expected, `FKControl.split`; `same` and `explicit` must not be
reported. The shape is O62 reader C's: a universe-polymorphic predicate used in a hypothesis without a universe. -/

namespace FKControl

universe u

def Good (C : ℝ) : Prop := ∀ (K : Type u) [NormedAddCommGroup K], ∀ x : K, ‖x‖ * C ≥ 0

/-- Hit: `Good C` gets its own universe, the conclusion is at `u`. -/
theorem split (C : ℝ) (hC : Good C) : ∀ (H : Type u) [NormedAddCommGroup H] (x : H), 0 ≤ ‖x‖ := sorry

/-- No hit: the universe is given. -/
theorem explicit (C : ℝ) (hC : Good.{u} C) : ∀ (H : Type u) [NormedAddCommGroup H] (x : H), 0 ≤ ‖x‖ := sorry

/-- No hit: the hypothesis universe also occurs in the conclusion. -/
theorem same (C : ℝ) : Good.{u} C → Good.{u} C := sorry

end FKControl

#fun_keys FKControl
