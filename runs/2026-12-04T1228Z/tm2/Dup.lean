import Closure.StackMachine
import Closure.StackMachines
import Closure.TM2Keep

/-!
# Duplicating a word into a pair code (general tool for target O)

`dup : y ↦ enc y ++ [false, false] ++ y` (`TM2Keep.enc y` writes each bit `b` as `[true, b]`) as a polynomial-time
stack machine, time `3 |y| + 3`. With `TM2Keep.keep` it lets a later machine see both a word and a function of it:
`keep f ∘ dup` maps `y` to `enc (f y) ++ [false, false] ++ y`.

Stacks (`Fin 4`): input, `A`, `B`, output. Read `y` pushing every bit on `A` and `B` (both reversed); pour `B`
onto the output (`y` in order); push `[false, false]`; pour `A` onto the output as `[true, b]` per bit.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TM2Dup

inductive DQ | rd | pB | pA
  deriving DecidableEq

instance : Fintype DQ where
  elems := {.rd, .pB, .pA}
  complete := by intro x; cases x <;> simp

@[simp] def dupSpec : Spec (Fin 4) DQ where
  rd q := match q with
    | .rd => some 0
    | .pB => some 2
    | .pA => some 1
  δ q o := match q, o with
    | .rd, some b => some (.rd, ![[], [b], [b], []])
    | .rd, none => some (.pB, ![[], [], [], []])
    | .pB, some b => some (.pB, ![[], [], [], [b]])
    | .pB, none => some (.pA, ![[], [], [], [false, false]])
    | .pA, some b => some (.pA, ![[], [], [], [true, b]])
    | .pA, none => none

theorem rd_loop : ∀ (w A B : List Bool),
    Runs dupSpec (.run .rd ![w, A, B, []])
      (.run .pB ![[], w.reverse ++ A, w.reverse ++ B, []]) (w.length + 1)
  | [], A, B => by sm_step
  | b :: w, A, B => by
    have h1 : Runs dupSpec (.run .rd ![b :: w, A, B, []]) (.run .rd ![w, b :: A, b :: B, []]) 1 := by
      sm_step
    simpa [Nat.add_comm] using h1.trans (rd_loop w (b :: A) (b :: B))

theorem pB_loop (A : List Bool) : ∀ (z out : List Bool),
    Runs dupSpec (.run .pB ![[], A, z, out])
      (.run .pA ![[], A, [], [false, false] ++ z.reverse ++ out]) (z.length + 1)
  | [], out => by sm_step
  | b :: z, out => by
    have h1 : Runs dupSpec (.run .pB ![[], A, b :: z, out]) (.run .pB ![[], A, z, b :: out]) 1 := by
      sm_step
    simpa [Nat.add_comm] using h1.trans (pB_loop A z (b :: out))

theorem pA_loop : ∀ (a out : List Bool),
    Runs dupSpec (.run .pA ![[], a, [], out])
      (.done ![[], [], [], TM2Keep.enc a.reverse ++ out]) (a.length + 1)
  | [], out => by sm_step; all_goals simp [TM2Keep.enc]
  | b :: a, out => by
    have h1 : Runs dupSpec (.run .pA ![[], b :: a, [], out]) (.run .pA ![[], a, [], true :: b :: out]) 1 := by
      sm_step
    have := h1.trans (pA_loop a (true :: b :: out))
    simpa [Nat.add_comm, TM2Keep.enc_append, TM2Keep.enc] using this

theorem upd0 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) w = ![w, [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd3 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (3 : Fin 4) w = ![[], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **Duplication into a pair code is a polynomial-time TM2 computation.** -/
noncomputable def dup : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun y => TM2Keep.enc y ++ [false, false] ++ y) :=
  computable dupSpec .rd 0 3 _ (3 * Polynomial.X + 3) fun w => by
    have h1 := rd_loop w [] []
    have h2 := pB_loop (w.reverse ++ []) (w.reverse ++ []) []
    have h3 := pA_loop (w.reverse ++ []) ([false, false] ++ (w.reverse ++ []).reverse ++ [])
    refine ⟨(w.length + 1) + ((w.reverse ++ []).length + 1) + ((w.reverse ++ []).length + 1), ?_, ?_⟩
    · simp only [List.append_nil, List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    · rw [upd0, upd3]
      have := (h1.trans h2).trans h3
      simpa using this

end TM2Dup

#print axioms TM2Dup.dup
