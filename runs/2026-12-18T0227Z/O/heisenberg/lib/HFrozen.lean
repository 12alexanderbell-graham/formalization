import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main

/-! O157: the frozen statement of `OAI.Heisenberg.spontaneous_magnetization` as a proposition, copied character
for character from `ComparatorChallenges/Heisenberg.lean` (OpenAI pin 3344da5), so that closures can state
implications with it without applying the frozen theorem. -/

namespace ClosureH

open OAI.Heisenberg

open scoped Classical BigOperators ComplexConjugate
open Filter Topology

def FrozenMain : Prop := ∀ (d ℓ : ℕ), 3 ≤ d → 1 ≤ ℓ →
    DynamicsConverges d ℓ ∧
      ∃ β₀ : ℝ,0<β₀ ∧ ∀ β : ℝ,β₀≤β →
        ∃ ω : State d ℓ,TranslationInvariant ω ∧ IsKMS β ω ∧
          (ω.functional (spinZ d ℓ 0)).im=0 ∧
          (ℓ:ℝ)/8≤(ω.functional (spinZ d ℓ 0)).re

/-- `FrozenMain` is exactly the type of the frozen theorem (its type is read with `type_of%`; its proof is not
used). -/
example : FrozenMain = type_of% @OAI.Heisenberg.spontaneous_magnetization := rfl

end ClosureH
