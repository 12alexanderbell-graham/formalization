import Closure.MaxCutAConvGraph
import Closure.MaxCutAP1
import Closure.TM2Compose

/-!
# O155 reader A: the edge-list converter = pass 1 then pass 2 (assembly, no machine left implicit but pass 2)

Pass 1 (`MaxCutAP1.outF`, built and proved: `p1_valid`) writes `p1Out G.graph` on every frozen output `G.bits`.
`Pass2` is the exact remaining obligation: a polynomial-time word function sending `p1Out G` to reader A's
`encSGraph (toS G)` (token stream with row markers to an edge list with LSB-first binary indices; see the plan in
`ConvAGraph.lean`). `edgeMachineOf` composes them into `MaxCutAConv.EdgeMachine`, hence `MaxCutA.ConvA` by
`convOf`.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutAConv

/-- **The remaining machine.** -/
structure Pass2 where
  F : List Bool → List Bool
  spec : ∀ G : Graph, F (MaxCutAP1.p1Out G) = ReaderA.encSGraph (toS G)
  comp : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

theorem compPoly_finite' {f g : List Bool → List Bool}
    (hf : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hg : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g)
    (h1 : ∀ k, Finite (hf.tm.Γ k)) (h2 : ∀ k, Finite (hg.tm.Γ k)) :
    ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- **Pass 1 then pass 2 is an edge machine.** -/
noncomputable def edgeMachineOf (P : Pass2) : EdgeMachine where
  F := P.F ∘ MaxCutAP1.outF
  spec G := by simp only [Function.comp, MaxCutAP1.p1_valid, P.spec]
  comp := TM2Compose.Poly'.compPoly MaxCutAP1.computable P.comp
  fin := compPoly_finite' _ _ MaxCutAP1.computable_finite P.fin

/-- Reader A's converter interface from a pass-2 machine. -/
noncomputable def convOfPass2 (P : Pass2) : MaxCutA.ConvA := convOf (edgeMachineOf P)

end MaxCutAConv

#print axioms MaxCutAConv.edgeMachineOf
#print axioms MaxCutAConv.convOfPass2
