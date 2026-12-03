import ComparatorChallenges.Dixmier
import Closure.FreeGroupParadox

/-!
# `FreeGroup (Fin 2)` is not amenable in the frozen sense of the challenge `Dixmier`

Same statement and proof as `Closure.DixmierFreeGroup`, for the (identical) definitions of
`ComparatorChallenges/Dixmier.lean`, which cannot be imported together with `DixmierAllDiscrete`.
-/

namespace DixmierFreeGroupSep

theorem not_amenable_freeGroup [TopologicalSpace (FreeGroup (Fin 2))]
    [DiscreteTopology (FreeGroup (Fin 2))] : ¬ OAI.Dixmier.Amenable (FreeGroup (Fin 2)) :=
  fun ⟨m, h1, hpos, hinv⟩ => FreeGroupParadox.not_exists_invariant_mean ⟨m, h1, hpos, hinv⟩

/-- The statement of `DixmierClosureAll.FreeGroupNonamenable`, for this challenge's `Amenable`. -/
theorem freeGroupNonamenable :
    ∀ [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))],
      ¬ OAI.Dixmier.Amenable (FreeGroup (Fin 2)) :=
  fun {_} {_} => not_amenable_freeGroup

end DixmierFreeGroupSep

#print axioms DixmierFreeGroupSep.not_amenable_freeGroup
#print axioms DixmierFreeGroupSep.freeGroupNonamenable
