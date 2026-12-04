import Readings.ugames

/-!
# O155 reader defect: "simple" in readers A and C is distinctness of ORDERED pairs (`Sym2.mk` is curried)

In this Mathlib (and at OpenAI's pin) `Sym2.mk : α → α → Sym2 α`. Reader A's `SGraph.simple :
(edges.map Sym2.mk).Nodup` and reader C's `VGraph.WF` therefore map each edge `e` to the FUNCTION
`Sym2.mk e : ℕ × ℕ → Sym2 (ℕ × ℕ)`; the list of functions is duplicate-free as soon as the ordered pairs are.
So both readers' "finite simple graphs" include a graph listing the same unordered edge twice, `(0,1)` and `(1,0)`,
which `cutSize`/`cross` then count twice. Readers A's and B's Unique Games `IsSimple`/`SimpleBipartite`
(`Sym2.mk (e.1, e.2.1)`) have the same defect. Classification: Translation (reader), not a defect of OpenAI's
frozen statements (`ClosureUniqueGamesTheorem.simpleBipartite_unordered`, frozen `Graph` is an adjacency table).
-/

namespace Sym2Defect

theorem fun_ne : (Sym2.mk ((0 : ℕ), (1 : ℕ)) : ℕ × ℕ → Sym2 (ℕ × ℕ)) ≠ Sym2.mk ((1 : ℕ), (0 : ℕ)) := by
  intro h
  have := congrFun h ((0 : ℕ), (0 : ℕ))
  simp at this

theorem nodup_double : (([(0, 1), (1, 0)] : List (ℕ × ℕ)).map Sym2.mk).Nodup := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true]
  exact ⟨fun_ne, not_false⟩

/-- Reader A's "simple graph" with the edge `{0, 1}` listed twice. -/
def doubleA : ReaderA.SGraph where
  n := 2
  edges := [(0, 1), (1, 0)]
  valid e he := by simp at he; rcases he with rfl | rfl <;> simp
  simple := nodup_double

/-- **Reader A's `SGraph` admits a doubled edge**, and its cut counts it twice. -/
theorem readerA_double_edge :
    (0, 1) ∈ doubleA.edges ∧ (1, 0) ∈ doubleA.edges ∧ doubleA.cutSize {0} = 2 := by
  refine ⟨by simp [doubleA], by simp [doubleA], ?_⟩
  decide

/-- **Reader C's `VGraph.WF` admits a doubled edge.** -/
theorem readerC_double_edge : (ReaderC.VGraph.mk 2 [(0, 1), (1, 0)]).WF := by
  refine ⟨fun e he => ?_, nodup_double⟩
  simp at he; rcases he with rfl | rfl <;> simp

end Sym2Defect

#print axioms Sym2Defect.readerA_double_edge
#print axioms Sym2Defect.readerC_double_edge
