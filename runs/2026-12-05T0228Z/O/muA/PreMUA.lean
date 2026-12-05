import Closure.StackMachine
import Closure.StackMachines

/-!
# A constant prefix as a stack machine (general tool; run 2026-12-05T0228Z)

`prefixComp p : TM2ComputableInPolyTime id id (fun w => p ++ w)`, time `2|w| + 3`: copy the input onto stack 1
(reversed), pour it onto the output stack 2 (order restored), push the constant `p` on top, halt. Used to turn a
formula word into OpenAI's Min-UnCut machine input `inputBits (K, ψ) = nameBits K ++ formulaBits ψ`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PrefixM

inductive PQ | pa | pb | pc
  deriving DecidableEq

instance : Fintype PQ := ⟨{.pa, .pb, .pc}, by intro x; cases x <;> simp⟩

def P1 (l : List Bool) : Fin 3 → List Bool := ![[], l, []]
def P2 (l : List Bool) : Fin 3 → List Bool := ![[], [], l]
def P0 : Fin 3 → List Bool := ![[], [], []]

def spec (p : List Bool) : Spec (Fin 3) PQ where
  rd q := match q with
    | .pa => some 0
    | .pb => some 1
    | .pc => none
  δ q o := match q, o with
    | .pa, some b => some (.pa, P1 [b])
    | .pa, none => some (.pb, P0)
    | .pb, some b => some (.pb, P2 [b])
    | .pb, none => some (.pc, P2 p)
    | .pc, _ => none

theorem pa_loop (p : List Bool) : ∀ (w A : List Bool),
    Runs (spec p) (.run .pa ![w, A, []]) (.run .pb ![[], w.reverse ++ A, []]) (w.length + 1)
  | [], A => by
    apply Runs.single
    simp [step, popS, spec, P0]
    try (funext k; fin_cases k <;> simp [P0])
  | b :: w, A => by
    have h1 : Runs (spec p) (.run .pa ![b :: w, A, []]) (.run .pa ![w, b :: A, []]) 1 := by
      apply Runs.single
      simp [step, popS, spec, P1]
      try (funext k; fin_cases k <;> simp [P1])
    rw [show (b :: w).reverse ++ A = w.reverse ++ b :: A by simp]
    exact (h1.trans (pa_loop p w (b :: A))).cast (by simp; omega)

theorem pb_loop (p : List Bool) : ∀ (A O : List Bool),
    Runs (spec p) (.run .pb ![[], A, O]) (.run .pc ![[], [], p ++ (A.reverse ++ O)]) (A.length + 1)
  | [], O => by
    apply Runs.single
    simp [step, popS, spec, P2]
    try (funext k; fin_cases k <;> simp [P2])
  | b :: A, O => by
    have h1 : Runs (spec p) (.run .pb ![[], b :: A, O]) (.run .pb ![[], A, b :: O]) 1 := by
      apply Runs.single
      simp [step, popS, spec, P2]
      try (funext k; fin_cases k <;> simp [P2])
    rw [show (b :: A).reverse ++ O = A.reverse ++ b :: O by simp]
    exact (h1.trans (pb_loop p A (b :: O))).cast (by simp; omega)

theorem pc_halt (p : List Bool) (O : List Bool) :
    Runs (spec p) (.run .pc ![[], [], O]) (.done ![[], [], O]) 1 := by
  apply Runs.single
  simp [step, popS, spec]

/-- **Prepending a constant word is a polynomial-time TM2 computation.** -/
noncomputable def prefixComp (p : List Bool) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (fun w => p ++ w) :=
  StackMachine.computable (spec p) .pa 0 2 (fun w => p ++ w)
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) fun w => by
    refine ⟨w.length + 1 + (w.reverse.length + 1) + 1, by simp; omega, ?_⟩
    rw [StackMachines.upd3, StackMachines.upd3']
    have h1 := pa_loop p w []
    rw [List.append_nil] at h1
    have h2 := pb_loop p w.reverse []
    rw [List.reverse_reverse, List.append_nil] at h2
    exact (h1.trans h2).trans (pc_halt p _)

theorem prefixComp_fin (p : List Bool) : ∀ k, Finite ((prefixComp p).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end PrefixM

#print axioms PrefixM.prefixComp
