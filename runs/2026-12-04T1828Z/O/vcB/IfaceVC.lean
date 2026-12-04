import Readings.ugames
import ComparatorChallenges.VertexCover

/-!
# O155 reader B, `reading_vc_gap`: the fixed interfaces (run 2026-12-04T1828Z)

Reader B's thm:gap of the vertex-cover paper: for every `m ≥ 4` a polynomial-time `f` with `f (encCNF3 φ) = encGraph G`,
satisfiable ⇒ `τ(G) < (1/2 + 1/m) n`, unsatisfiable ⇒ `(1 - 1/m) n < τ(G)`. Closure plan:
`f = conv ∘ bits ∘ construct ∘ InB.T`, with reader B's input bridge `InB.T` (run 2026-12-04T1628Z; the frozen
`construct` is polynomial on every word, so no totality is needed), OpenAI's frozen `GapReduction m`, and `ConvVC`
below: the frozen edge-list word `ExplicitGraph.bits` to reader B's upper-triangle adjacency word of the same graph.
-/

open OAI

namespace VCB

/-- The frozen explicit graph as reader B's graph: `i ~ j` iff `(i, j)` or `(j, i)` is listed. -/
def toG (G : VertexCover.ExplicitGraph) : ReaderB.Graph where
  n := G.n
  adj i j := decide ((i, j) ∈ G.edges ∨ (j, i) ∈ G.edges)
  symm i j := by simp [or_comm]
  loopless i := by
    simp only [or_self, decide_eq_false_iff_not]
    intro h
    exact lt_irrefl _ (G.increasing _ h)

/-- **Converter interface**: frozen `ExplicitGraph.bits` to reader B's `encGraph` of the same graph, polynomial on
every word. -/
structure ConvVC where
  F : List Bool → List Bool
  spec : ∀ G : VertexCover.ExplicitGraph, F G.bits = ReaderB.encGraph (toG G)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end VCB
