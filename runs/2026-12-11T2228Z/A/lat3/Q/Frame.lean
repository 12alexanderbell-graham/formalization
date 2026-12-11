import QA.Iface

/-! # Running a compiled template: frame lemmas (writer W1, run 2026-12-11T2228Z). Statements fixed by the
orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem runOps_append (O : Option Circuit) (m : ℕ) (ops ops' : List Op) (ψ : QState m) :
    runOps O m (ops ++ ops') ψ = runOps O m ops' (runOps O m ops ψ) := by
  sorry

theorem evolve_append_noMeas (O : Option Circuit) (m : ℕ) (ops rest : List Op) (rec : List Bool) (ψ : QState m)
    (h : NoMeas ops) : evolve O m (ops ++ rest) rec ψ = evolve O m rest rec (runOps O m ops ψ) := by
  sorry

theorem noMeas_compile (a o h : ℕ) (T : Template G) : NoMeas (compile a o h T).ops := by
  sorry

theorem init_emb (a o h : ℕ) (T : Template G) :
    initState (compile a o h T) (fun _ => false) =
      emb a o (h := h) (w := T.qubits) (r := T.registerCount) (fun p => if p = (0, 0) then 1 else 0) := by
  sorry

theorem prob_of_emb (a o h : ℕ) (T : Template G) (O : Option Circuit)
    (Φ : BitVec T.qubits × (Fin T.registerCount → BitVec h) → ℂ)
    (hrun : runOps O _ (compile a o h T).ops (initState (compile a o h T) (fun _ => false)) = emb a o Φ)
    (y : Fin T.qubits → Bool) :
    outProb O (compile a o h T) (fun _ => false) y = ∑ hh, ‖Φ (BitVec.ofFnLE y, hh)‖ ^ 2 := by
  sorry

end QA

end
