import Readings.ugames
import ComparatorChallenges.OptimalMaxCut
import Closure.TM2Keep

/-!
# O155 reader A, bridge (ii) of `reading_maxcut_main`: the fixed interfaces

As reader B's (`runs/2026-12-04T1428Z/O/maxcutB/`), for reader A, whose graphs are edge lists
(`encSGraph G = encNat n ++ encList (encNat u ++ encNat v) edges`) and whose algorithm returns an arbitrary
`List Bool` read as a side set (`sideSet`: entry `v`, missing entries `false`). Decider on a 3SAT word `w`:
`chk (norm (kf (a ∘ conv) (dup (bits (construct w)))))`, with `chk` reader B's cut checker `MaxCutB.chk`
(it reads a sign list of length `n`), and

* `ConvA`: frozen `G.bits` to reader A's `encSGraph (toS G.graph)`, an edge list of the same graph;
* `NormA`: reader A's answer `encList encBool l` (pair-coded, before the kept `G.bits`) to the sign vector
  `v ↦ l.getD v false` of length `n`.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutA

/-- **Converter interface**: an edge-list translation `toS` of the frozen graph, with the same vertices and the
same cuts, and a polynomial-time word function from the frozen encoding to reader A's. -/
structure ConvA where
  toS : Graph → ReaderA.SGraph
  n_eq : ∀ G, (toS G).n = G.vertices
  cut_eq : ∀ (G : Graph) (S : Finset ℕ), (toS G).cutSize S = G.cutSize (fun v => decide (v.val ∈ S))
  F : List Bool → List Bool
  spec : ∀ G : ScaledGraph, F G.bits = ReaderA.encSGraph (toS G.graph)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Normalizer interface**: reader A's answer, pair-coded in front of the kept frozen encoding, becomes the
sign vector of length `n` that `sideSet` reads off it. -/
structure NormA where
  F : List Bool → List Bool
  spec : ∀ (G : ScaledGraph) (l : List Bool),
    F (TM2Keep.enc (ReaderA.encList ReaderA.encBool l) ++ [false, false] ++ G.bits) =
      TM2Keep.enc (List.ofFn (fun v : Fin G.graph.vertices => l.getD v.val false)) ++ [false, false] ++ G.bits
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end MaxCutA
