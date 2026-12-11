import QA.Perm

/-! # Template exchange step (writer W2, run 2026-12-11T2228Z). Statement fixed by the orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem swap_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (c : Fin w) (k k' : Fin r)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.swap c k k')) (emb a o Φ) =
      emb a o ((Template.Step.swap (G := G) c k k').matrix C *ᵥ Φ) := by
  sorry

end QA

end
