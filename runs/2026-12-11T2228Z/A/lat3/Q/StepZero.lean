import QA.Perm

/-! # Template zero-test step (writer W3, run 2026-12-11T2228Z). Statement fixed by the orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem zero_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (k : Fin r) (t : Fin w)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.zero k t)) (emb a o Φ) =
      emb a o ((Template.Step.zero (G := G) k t).matrix C *ᵥ Φ) := by
  sorry

end QA

end
