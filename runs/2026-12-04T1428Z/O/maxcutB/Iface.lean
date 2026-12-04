import Readings.ugames
import ComparatorChallenges.OptimalMaxCut
import Closure.TM2Keep

/-!
# O155 reader B, bridge (ii) of `reading_maxcut_main`: the fixed interfaces

Reader B's "an α-approximation in polynomial time implies P = NP" is decided, on a 3SAT word `w`, by
`w ↦ chk (kf (f ∘ conv) (dup (bits (construct w))))`:

1. the frozen reduction `construct` (OpenAI's machine, output `ScaledGraph.bits`);
2. `dup` (`TM2Dup`): `u ↦ enc u ++ [false, false] ++ u`;
3. `keep` (`TM2Keep`) of reader B's algorithm `f` after the converter `conv`, which turns the frozen output
   `G.bits` into reader B's encoding `encWGraph (toWB G.graph)` of the same graph (interface `Conv`);
4. the cut checker `chk` (interface `Chk a b`): on `enc (List.ofFn S) ++ [false, false] ++ G.bits` it answers
   whether `a · scale ≤ b · cutSize S`.

This file fixes the graph translation `toWB` and the two machine interfaces; `Glue.lean` proves reader B's reading
from them, `Conv.lean` and `Chk.lean` build the machines.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutB

/-- The frozen graph as reader B's weighted graph: weight `1` on edges, `0` elsewhere. -/
def toWB (G : Graph) : ReaderB.WGraph where
  n := G.vertices
  w i j := if G.adj i j then 1 else 0
  symm i j := by simp [G.symmetric i j]
  nonneg i j := by split_ifs <;> norm_num

/-- **Converter interface**: a polynomial-time word function sending the frozen encoding of every scaled graph
to reader B's encoding of the same graph. -/
structure Conv where
  F : List Bool → List Bool
  spec : ∀ G : ScaledGraph, F G.bits = ReaderB.encWGraph (toWB G.graph)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Cut-checker interface** (`a`, `b` fixed): on the pair code of a sign vector `S` and the frozen encoding of
`G`, the answer is `a · scale ≤ b · cutSize S`. -/
structure Chk (a b : ℕ) where
  F : List Bool → Bool
  spec : ∀ (G : ScaledGraph) (S : Fin G.graph.vertices → Bool),
    F (TM2Keep.enc (List.ofFn S) ++ [false, false] ++ G.bits) = decide (a * G.scale ≤ b * G.graph.cutSize S)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun u => [F u])
  fin : ∀ k, Finite (comp.tm.Γ k)

end MaxCutB
