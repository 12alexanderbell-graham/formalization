import QA.Frame
import QA.StepGate
import QA.StepSwap
import QA.StepZero
import QA.StepCall

/-! # The compiled template has the frozen template's law (writer W1, run 2026-12-11T2228Z)

For reader A's well-formed given circuit `D` and a template `T` over reader A's gate set whose steps are well formed
for `D`, running `compile` on reader A's machine (`outProb`, as the `run` instruction does) gives outcome `y` with the
probability that the frozen oracle `(toFrozen D).spec` assigns to `y` (`Template.prob`). Statement fixed by the
orchestrator. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem compile_prob (D : Circuit) (hD : WellFormed D) (T : Template G)
    (hT : T.WellFormed (toFrozen D).inputQubits (toFrozen D).outputQubits) (y : Fin T.qubits → Bool) :
    outProb (some D) (compile D.nIn D.nOut (toFrozen D).otherQubits T) (fun _ => false) y =
      T.prob (toFrozen D) (BitVec.ofFnLE y) := by
  sorry

end QA

end
