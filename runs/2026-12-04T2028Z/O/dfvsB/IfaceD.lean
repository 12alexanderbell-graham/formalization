import Closure.DFVSBEq
import Closure.TM2Keep

/-!
# O155 reader B, DFVS: the machine interfaces (run 2026-12-04T2028Z)

The frozen DFVS gap reduction outputs `GapInstance.bits I = natBits k ++ Digraph.bits G` (unary numbers, explicit
vertex and arc lists). Reader B's words are `encDigraph G ++ encNat k` (binary `n`, full `n × n` adjacency table,
row-major, then binary `k`). Interfaces:
* `ConvGK`: frozen gap-instance word to reader B's `(digraph, k)` word (for `reading_dfvs_main`);
* `ConvG`: frozen gap-instance word to reader B's digraph word alone (for `reading_dfvs_approx`);
* `ChkK c`: on `enc S ++ [false, false] ++ GapInstance.bits I` (the shape `TM2Dup.dup` then `TM2Keep.keep` leave),
  the answer `#true(S) ≤ c · k`.
Each must be polynomial on every word with finite alphabets.
-/

open Turing OAI OAI.DirectedFeedback

namespace DFVSB

structure ConvGK where
  F : List Bool → List Bool
  spec : ∀ I : GapInstance, F I.bits = ReaderB.encDigraph (toD I.graph) ++ ReaderB.encNat I.k
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

structure ConvG where
  F : List Bool → List Bool
  spec : ∀ I : GapInstance, F I.bits = ReaderB.encDigraph (toD I.graph)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

structure ChkK (c : ℕ) where
  F : List Bool → Bool
  spec : ∀ (S : List Bool) (I : GapInstance),
    F (TM2Keep.enc S ++ [false, false] ++ I.bits) = decide (S.count true ≤ c * I.k)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun u => [F u])
  fin : ∀ k, Finite (comp.tm.Γ k)

end DFVSB
