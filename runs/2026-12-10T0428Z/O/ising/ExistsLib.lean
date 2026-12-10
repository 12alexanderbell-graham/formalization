import Closure.IsingLib
import Closure.IsingTreeCoreLib

/-!
# O122 (`FreeIsing`): reader B's `readingFreeIsingExists` for every `β` (run 2026-12-10T0428Z)

Closed outright. Earlier runs had it only below the threshold (the frozen positive direction
exhibited the law). Existence for every `β` now comes from OpenAI's library:
`OAI.Problem367.freeIsingMeasure_hasFreeIsingLaw` (`θ = tanh β ∈ [-1, 1]`), pulled back to reader
B's graph along the tree isomorphism (`bridgeB`, copied from `Closure.IsingTree`) with
`B_isFreeIsing_iff`; uniqueness is `B_unique` (both in `Closure.IsingLib`, a verbatim copy of
`Closure.Ising` against the library).
-/

namespace ClosureIsingTree

open SimpleGraph OAI.Problem367 ClosureIsing MeasureTheory

/-- An equivalence carrying `treeAdj` to `G.Adj` is a graph isomorphism `G ≃g W d`
(copied from `Closure.IsingTree`). -/
def isoOfEquiv {V : Type*} {G : SimpleGraph V} {d : ℕ} (e : TreeVertex d ≃ V)
    (he : ∀ u v, G.Adj (e u) (e v) ↔ treeAdj u v) : G ≃g W d where
  toEquiv := e.symm
  map_rel_iff' := by
    intro a b
    change treeAdj (e.symm a) (e.symm b) ↔ G.Adj a b
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Copied from `Closure.IsingTree`. -/
theorem bridgeB : BridgeB := by
  intro d _ V G hG
  have E : ∀ v, Fin d ≃ G.neighborSet v := fun v =>
    (IsingTree.equiv_of_mk (hG.2 v)).some
  obtain ⟨e, he⟩ := IsingTree.exists_equiv hG.1 E
  exact ⟨isoOfEquiv e he⟩

end ClosureIsingTree

namespace ClosureIsing

open MeasureTheory OAI.Problem367

theorem closure_B_readingFreeIsingExists_lib : type_of% @ReaderB.readingFreeIsingExists := by
  intro d hd β _ V G hG
  obtain ⟨e⟩ := ClosureIsingTree.bridgeB d hd V G hG
  have hθ := tanh_abs_lt β
  have hlaw := freeIsingMeasure_hasFreeIsingLaw d hθ.1.le hθ.2.le
  have hμ : ReaderB.IsFreeIsing G (Real.tanh β) ((freeIsingMeasure d (Real.tanh β)).map
      (TSinv e spB)) := by
    rw [B_isFreeIsing_iff e β, Measure.map_map (measurable_TS e spB) (measurable_TSinv e spB),
      show TS e spB ∘ TSinv e spB = id from funext (TS_TSinv e spB), Measure.map_id]
    exact hlaw
  exact ⟨_, hμ, fun ν hν => B_unique hG.1.connected _ _ _ hν hμ⟩

end ClosureIsing

#print axioms ClosureIsingTree.bridgeB
#print axioms ClosureIsing.closure_B_readingFreeIsingExists_lib
