import Closure.UGAIface
import Closure.UGBGlue
import Closure.VertexCover

/-!
# O155 reader A, `reading_vc_gap`: the fixed interfaces (run 2026-12-05T0028Z)

Closure plan (as reader B's `VCB.closure_B_vc_gap`, run 2026-12-04T1828Z): `f = conv ∘ (bits ∘ R.construct) ∘ inA`,
with reader A's input bridge `UGA.inA` (this run), OpenAI's frozen `GapReduction m` (`explicit_cover_gap`) and
`ConvVCA`: the frozen edge-list word `ExplicitGraph.bits` (binary names: `n`, the names `0 … n-1`, the edge count,
the endpoints) to reader A's `encSGraph` of the same graph (`n`, then the flagged edge list).
-/

open OAI

namespace VCA

/-- The frozen explicit graph as reader A's graph (same vertices, same edge list). -/
def toSA (G : VertexCover.ExplicitGraph) : ReaderA.SGraph where
  n := G.n
  edges := G.edges.map fun e => (e.1.val, e.2.val)
  valid e he := by
    simp only [List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact ⟨d.1.isLt, d.2.isLt, fun h => absurd (Fin.ext h ▸ G.increasing d hd) (lt_irrefl _)⟩
  simple := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ G.nodup
    intro x _ y _ h
    have := UGB.sym2_inj h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

/-- **Converter interface**: frozen `ExplicitGraph.bits` to reader A's `encSGraph` of the same graph, polynomial on
every word. -/
structure ConvVCA where
  F : List Bool → List Bool
  spec : ∀ G : VertexCover.ExplicitGraph, F G.bits = ReaderA.encSGraph (toSA G)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end VCA
