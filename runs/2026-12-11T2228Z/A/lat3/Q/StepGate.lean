import QA.Iface

/-! # Template gate step (writer W4, run 2026-12-11T2228Z). Statement fixed by the orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem gate_step (a o w r : ℕ) (C : QuantumCircuit G) (O : Option Circuit) (g : Placed w G)
    (Φ : BitVec w × (Fin r → BitVec C.otherQubits) → ℂ) :
    runOps O (width a o C.otherQubits w r) (compileStep a o C.otherQubits w r (.gate g)) (emb a o Φ) =
      emb a o ((Template.Step.gate (r := r) g).matrix C *ᵥ Φ) := by
  sorry

end QA

end
