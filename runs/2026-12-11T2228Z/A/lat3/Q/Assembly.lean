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

/-- One compiled step acts on embedded states as the frozen step matrix. -/
lemma w1_step (D : Circuit) (hD : WellFormed D) (w r : ℕ) (s : Template.Step w r G)
    (hs : s.Formed (toFrozen D).inputQubits (toFrozen D).outputQubits)
    (Φ : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits) → ℂ) :
    runOps (some D) (width D.nIn D.nOut (toFrozen D).otherQubits w r)
        (compileStep D.nIn D.nOut (toFrozen D).otherQubits w r s) (emb D.nIn D.nOut Φ) =
      emb D.nIn D.nOut (s.matrix (toFrozen D) *ᵥ Φ) := by
  cases s with
  | gate g => exact gate_step D.nIn D.nOut w r (toFrozen D) (some D) g Φ
  | call inv ins outs k => exact call_step D hD w r inv ins outs k hs Φ
  | zero k t => exact zero_step D.nIn D.nOut w r (toFrozen D) (some D) k t Φ
  | swap c k k' => exact swap_step D.nIn D.nOut w r (toFrozen D) (some D) c k k' Φ

/-- A list of compiled steps acts on embedded states as the frozen steps in order. -/
lemma w1_steps (D : Circuit) (hD : WellFormed D) (w r : ℕ) (L : List (Template.Step w r G))
    (hL : ∀ s ∈ L, s.Formed (toFrozen D).inputQubits (toFrozen D).outputQubits)
    (Φ : BitVec w × (Fin r → BitVec (toFrozen D).otherQubits) → ℂ) :
    runOps (some D) (width D.nIn D.nOut (toFrozen D).otherQubits w r)
        (L.flatMap (compileStep D.nIn D.nOut (toFrozen D).otherQubits w r)) (emb D.nIn D.nOut Φ) =
      emb D.nIn D.nOut (L.foldl (fun ψ s => s.matrix (toFrozen D) *ᵥ ψ) Φ) := by
  induction L generalizing Φ with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons, runOps_append, List.foldl_cons,
      w1_step D hD w r s (hL s List.mem_cons_self) Φ]
    exact ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')) _

theorem compile_prob (D : Circuit) (hD : WellFormed D) (T : Template G)
    (hT : T.WellFormed (toFrozen D).inputQubits (toFrozen D).outputQubits) (y : Fin T.qubits → Bool) :
    outProb (some D) (compile D.nIn D.nOut (toFrozen D).otherQubits T) (fun _ => false) y =
      T.prob (toFrozen D) (BitVec.ofFnLE y) := by
  have hrun : runOps (some D) _ (compile D.nIn D.nOut (toFrozen D).otherQubits T).ops
      (initState (compile D.nIn D.nOut (toFrozen D).otherQubits T) (fun _ => false)) =
        emb D.nIn D.nOut (T.final (toFrozen D)) := by
    rw [init_emb]
    exact w1_steps D hD T.qubits T.registerCount T.steps hT _
  rw [prob_of_emb _ _ _ T (some D) _ hrun y]
  rfl

end QA

end

#print axioms QA.compile_prob
