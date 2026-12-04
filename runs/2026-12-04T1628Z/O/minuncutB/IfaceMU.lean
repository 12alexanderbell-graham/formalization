import Readings.ugames
import ComparatorChallenges.MinUncut

/-!
# O155 reader B, `reading_minuncut_main`: the fixed interfaces (run 2026-12-04T1628Z)

Reader B's thm:main of Min-UnCut: for every `K ≥ 2` a polynomial-time `f` with `f (encCNF3 φ) = encGraph G ++
encNat k`, `1 ≤ k`, satisfiable ⇒ `optUncut G ≤ k`, unsatisfiable ⇒ `K * k < optUncut G`. Closure plan:
`f = out ∘ frozen ∘ pre K ∘ InB.T` with

* `InB.T` (run 2026-12-04T1628Z, `O/ugames/InB*.lean`): reader B's 3SAT words to OpenAI's formula words;
* `pre K`: prepend the constant `nameBits K` (the frozen machine reads `inputBits (K, φ) = nameBits K ++ formulaBits φ`);
* the frozen `MinUncut.Reduction` (its `machine`, `runtime`, `yes`, `no`);
* `MUOutB` below: the frozen `Output.bits` to reader B's `encGraph (toB G) ++ encNat G.threshold`.

`toB` is the same graph (frozen `Output` is symmetric and loopless); `optUncut (toB G) = G.opt` is proved in the
glue.
-/

open Turing OAI

namespace MinUncutB

/-- The frozen output graph as reader B's graph. -/
def toB (G : MinUncut.Output) : ReaderB.Graph where
  n := G.vertices
  adj := G.adjacent
  symm := G.symmetric
  loopless := G.loopless

/-- **Output converter interface**: frozen `Output.bits` to reader B's graph-and-threshold word, polynomial on
every word. -/
structure MUOutB where
  F : List Bool → List Bool
  spec : ∀ G : MinUncut.Output, F G.bits = ReaderB.encGraph (toB G) ++ ReaderB.encNat G.threshold
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end MinUncutB
