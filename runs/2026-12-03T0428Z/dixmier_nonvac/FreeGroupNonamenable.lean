import ComparatorChallenges.DixmierAllDiscrete
import Closure.DixmierAll
import Closure.FreeGroupParadox

/-!
# `FreeGroup (Fin 2)` is not amenable in the frozen sense of `DixmierAllDiscrete`

Discharges the named Prop `DixmierClosureAll.FreeGroupNonamenable` (audit 3): the witness clauses of
the closures are not vacuous. The combinatorics (paradoxical decomposition by first letters of
reduced words) and the mean argument are in `Closure.FreeGroupParadox`
(`FreeGroupParadox.not_exists_invariant_mean`); `OAI.Dixmier.leftTranslate g f` is by definition
`f.compContinuous ⟨fun x => g⁻¹ * x, _⟩`, so the frozen `Amenable` unfolds to its hypothesis.
-/

namespace DixmierFreeGroup

theorem not_amenable_freeGroup [TopologicalSpace (FreeGroup (Fin 2))]
    [DiscreteTopology (FreeGroup (Fin 2))] : ¬ OAI.Dixmier.Amenable (FreeGroup (Fin 2)) :=
  fun ⟨m, h1, hpos, hinv⟩ => FreeGroupParadox.not_exists_invariant_mean ⟨m, h1, hpos, hinv⟩

theorem freeGroupNonamenable : DixmierClosureAll.FreeGroupNonamenable :=
  fun {_} {_} => not_amenable_freeGroup

end DixmierFreeGroup

#print axioms DixmierFreeGroup.not_amenable_freeGroup
#print axioms DixmierFreeGroup.freeGroupNonamenable
