import QA.Perm
import QA.Unitary

/-! # Template call step (writer W5, run 2026-12-11T2228Z). Statement fixed by the orchestrator.

The given circuit `D` is reader A's; `toFrozen D` is its frozen image, with `a = D.nIn`, `o = D.nOut` and
`D.nQubits - D.nIn - D.nOut` other qubits. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem call_step (D : Circuit) (hD : WellFormed D) (w r : ℕ) (inv : Bool) (ins outs : List (Fin w)) (k : Fin r)
    (hs : (Template.Step.call (G := G) inv ins outs k).Formed D.nIn D.nOut)
    (Φ : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits) → ℂ) :
    runOps (some D) (width D.nIn D.nOut (toFrozen D).otherQubits w r)
        (compileStep D.nIn D.nOut (toFrozen D).otherQubits w r (.call inv ins outs k)) (emb D.nIn D.nOut Φ) =
      emb D.nIn D.nOut ((Template.Step.call (G := G) inv ins outs k).matrix (toFrozen D) *ᵥ Φ) := by
  sorry

end QA

end
