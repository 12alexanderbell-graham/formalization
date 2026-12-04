import Closure.StackMachines2

/-!
# Block reversal as a polynomial-time stack machine (general tool for target O)

Input in pairs: `[false, d]` = data bit `d`, `[true, _]` = end of block. Output: every block's data
reversed in place, each block followed by `[true, true]`; a trailing unterminated block is
reversed too (no marker). Turns a most-significant-digit-first code into a least-significant-first
one inside each field (Elias gamma → `Nat.bits`) without touching the order of the fields.
Time `3 |w| + 4 + |output|`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachines

/-- Pair-encode data bits (`[false, b]` each). -/
def PE (x : List Bool) : List Bool := x.flatMap fun b => [false, b]

/-- The function; `acc` is the current block, most recent bit first. -/
def brAux : List Bool → List Bool → List Bool
  | acc, false :: d :: w => brAux (d :: acc) w
  | acc, true :: _ :: w => PE acc ++ [true, true] ++ brAux [] w
  | acc, _ => PE acc

def brF (w : List Bool) : List Bool := brAux [] w

theorem brAux_length : ∀ (acc w : List Bool), (brAux acc w).length ≤ 2 * acc.length + w.length
  | acc, false :: d :: w => by
    have := brAux_length (d :: acc) w; simp only [brAux, List.length_cons] at this ⊢; omega
  | acc, true :: _ :: w => by
    have := brAux_length [] w; simp [brAux, PE] at this ⊢; omega
  | acc, [] => by simp [brAux, PE]; omega
  | acc, [_] => by simp [brAux, PE]; omega

inductive BQ | rdA | rdB (x : Bool) | popM | popE | fl
  deriving DecidableEq, Fintype

/-- Stacks: 0 input, 1 block, 2 buffer, 3 output. -/
@[simp] def brSpec : Spec (Fin 4) BQ where
  rd q := match q with
    | .rdA => some 0
    | .rdB _ => some 0
    | .popM => some 1
    | .popE => some 1
    | .fl => some 2
  δ q o := match q, o with
    | .rdA, none => some (.popE, ![[], [], [], []])
    | .rdA, some x => some (.rdB x, ![[], [], [], []])
    | .rdB _, none => some (.popE, ![[], [], [], []])
    | .rdB false, some d => some (.rdA, ![[], [d], [], []])
    | .rdB true, some _ => some (.popM, ![[], [], [], []])
    | .popM, some d => some (.popM, ![[], [], [d, false], []])
    | .popM, none => some (.rdA, ![[], [], [true, true], []])
    | .popE, some d => some (.popE, ![[], [], [d, false], []])
    | .popE, none => some (.fl, ![[], [], [], []])
    | .fl, some b => some (.fl, ![[], [], [], [b]])
    | .fl, none => none

theorem PE_cons (d : Bool) (acc : List Bool) : PE (d :: acc) = [false, d] ++ PE acc := rfl

theorem br_popM (w : List Bool) : ∀ (acc B : List Bool),
    Runs brSpec (.run .popM ![w, acc, B, []])
      (.run .rdA ![w, [], (PE acc ++ [true, true]).reverse ++ B, []]) (acc.length + 1)
  | [], B => by sm_step <;> simp [PE]
  | d :: acc, B => by
    have h1 : Runs brSpec (.run .popM ![w, d :: acc, B, []])
        (.run .popM ![w, acc, d :: false :: B, []]) 1 := by sm_step
    have := h1.trans (br_popM w acc (d :: false :: B))
    simpa [Nat.add_comm, PE_cons, List.reverse_append] using this

theorem br_popE : ∀ (acc B : List Bool),
    Runs brSpec (.run .popE ![[], acc, B, []]) (.run .fl ![[], [], (PE acc).reverse ++ B, []])
      (acc.length + 1)
  | [], B => by sm_step <;> simp [PE]
  | d :: acc, B => by
    have h1 : Runs brSpec (.run .popE ![[], d :: acc, B, []])
        (.run .popE ![[], acc, d :: false :: B, []]) 1 := by sm_step
    have := h1.trans (br_popE acc (d :: false :: B))
    simpa [Nat.add_comm, PE_cons, List.reverse_append] using this

theorem br_read : ∀ (w acc B : List Bool), ∃ t ≤ 3 * w.length + acc.length + 3,
    Runs brSpec (.run .rdA ![w, acc, B, []]) (.run .fl ![[], [], (brAux acc w).reverse ++ B, []]) t
  | [], acc, B => by
    have h1 : Runs brSpec (.run .rdA ![[], acc, B, []]) (.run .popE ![[], acc, B, []]) 1 := by sm_step
    exact ⟨1 + (acc.length + 1), by omega, by simpa [brAux] using h1.trans (br_popE acc B)⟩
  | [x], acc, B => by
    have h1 : Runs brSpec (.run .rdA ![[x], acc, B, []]) (.run (.rdB x) ![[], acc, B, []]) 1 := by
      sm_step
    have h2 : Runs brSpec (.run (.rdB x) ![[], acc, B, []]) (.run .popE ![[], acc, B, []]) 1 := by
      sm_step
    exact ⟨1 + 1 + (acc.length + 1), by simp; omega,
      by simpa [brAux] using (h1.trans h2).trans (br_popE acc B)⟩
  | false :: d :: w, acc, B => by
    have h1 : Runs brSpec (.run .rdA ![false :: d :: w, acc, B, []])
        (.run (.rdB false) ![d :: w, acc, B, []]) 1 := by sm_step
    have h2 : Runs brSpec (.run (.rdB false) ![d :: w, acc, B, []])
        (.run .rdA ![w, d :: acc, B, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := br_read w (d :: acc) B
    refine ⟨1 + 1 + t, by simp at ht ⊢; omega, ?_⟩
    simpa [brAux] using (h1.trans h2).trans h3
  | true :: y :: w, acc, B => by
    have h1 : Runs brSpec (.run .rdA ![true :: y :: w, acc, B, []])
        (.run (.rdB true) ![y :: w, acc, B, []]) 1 := by sm_step
    have h2 : Runs brSpec (.run (.rdB true) ![y :: w, acc, B, []])
        (.run .popM ![w, acc, B, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := br_read w [] ((PE acc ++ [true, true]).reverse ++ B)
    refine ⟨1 + 1 + (acc.length + 1) + t, by simp at ht ⊢; omega, ?_⟩
    have := ((h1.trans h2).trans (br_popM w acc B)).trans h3
    simpa [brAux, List.reverse_append, List.append_assoc] using this

theorem br_fl : ∀ (z out : List Bool),
    Runs brSpec (.run .fl ![[], [], z, out]) (.done ![[], [], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by sm_step
  | b :: z, out => by
    have h1 : Runs brSpec (.run .fl ![[], [], b :: z, out]) (.run .fl ![[], [], z, b :: out]) 1 := by
      sm_step
    simpa [Nat.add_comm] using h1.trans (br_fl z (b :: out))

/-- **Block reversal is a polynomial-time TM2 computation.** -/
noncomputable def blockReverse : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) brF :=
  computable brSpec .rdA 0 3 brF (4 * Polynomial.X + 4) fun w => by
    obtain ⟨t, ht, h1⟩ := br_read w [] []
    have h2 := br_fl (brAux [] w).reverse []
    refine ⟨t + ((brAux [] w).reverse.length + 1), ?_, ?_⟩
    · have := brAux_length [] w
      simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      simp at ht this
      omega
    · rw [upd4, upd4']
      simp only [List.append_nil] at h1
      simpa [brF] using h1.trans h2

end StackMachines

#print axioms StackMachines.blockReverse
