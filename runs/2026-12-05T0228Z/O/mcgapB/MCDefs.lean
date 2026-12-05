import OAI.Computability.MaxCut.Main

/-!
# O155 `reading_maxcut_gap`: shared definitions on OpenAI's own graphs (run 2026-12-05T0228Z)

Imports OpenAI's library (`OAI.Computability.MaxCut.Main`), never the comparator challenge (both define
`OAI.OptimalMaxCut.*`; the replay line targets `OAI.OptimalMaxCut.main` in this library).
-/

namespace OAI.MCGap

open OptimalMaxCut

/-- Number of edges of a graph (each unordered pair `u < v` once). -/
def edgeCount (G : Graph) : ℕ :=
  ∑ u : Fin G.vertices, ∑ v : Fin G.vertices, if u < v ∧ G.adj u v = true then 1 else 0

/-- The adjacency table as printed by `ScaledGraph.bits` (row-major). -/
def table (G : Graph) : List Bool :=
  (List.finRange G.vertices).flatMap (fun u => (List.finRange G.vertices).map (fun v => G.adj u v))

theorem bits_eq (S : ScaledGraph) :
    S.bits = MaxCutGames.BinaryEncoding.nameBits S.graph.vertices ++
      MaxCutGames.BinaryEncoding.nameBits S.scale ++ table S.graph := rfl

end OAI.MCGap
