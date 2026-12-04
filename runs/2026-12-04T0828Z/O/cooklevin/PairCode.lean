import Closure.StackMachines

/-!
# OpenAI's verifier pair code to a reader's flagged pair code (general tool, NP-definition bridge)

OpenAI's NP verifiers (`CookLevin.NPVerifier`, family BinPacking) read the pair `(x, w)` as
`pairBits (x, w) = 1^|x| 0 ++ x ++ w`. A reader who writes `x` bit by bit with a per-bit code `e b` and then
an end marker `mk` (O105 reader A: `e b = [true, b]`, `mk = [false, false]`) uses
`x.flatMap e ++ mk ++ w`. `computable e mk` is a polynomial-time stack machine for the word function `pairF`
with `pairF (1^n 0 ++ x ++ w) = x.flatMap e ++ mk ++ w` whenever `|x| = n` (`pairF_code`). Stacks: input, a
unary token stack (one token per bit of `x` still to copy), the output buffer (reversed), the output.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PairCode

inductive Q | cnt | cp | cpb | rest | dr | fl
  deriving DecidableEq

instance : Fintype Q where
  elems := {.cnt, .cp, .cpb, .rest, .dr, .fl}
  complete := by intro x; cases x <;> simp

variable (e : Bool → List Bool) (mk : List Bool)

/-- Copy phase: `n` bits of `x` still to copy. -/
def cpF : ℕ → List Bool → List Bool
  | 0, w => mk ++ w
  | _ + 1, [] => []
  | n + 1, b :: w => e b ++ cpF n w

/-- Count phase: read the unary length. -/
def cntF : ℕ → List Bool → List Bool
  | _, [] => []
  | n, true :: w => cntF (n + 1) w
  | n, false :: w => cpF e mk n w

/-- **The function computed by the machine.** -/
def pairF (w : List Bool) : List Bool := cntF e mk 0 w

@[simp] def nil4 : Fin 4 → List Bool := ![[], [], [], []]

/-- Stacks: 0 input, 1 tokens, 2 buffer (reversed output), 3 output. -/
@[simp] def spec : Spec (Fin 4) Q where
  rd q := match q with
    | .cnt => some 0
    | .cp => some 1
    | .cpb => some 0
    | .rest => some 0
    | .dr => some 1
    | .fl => some 2
  δ q o := match q, o with
    | .cnt, some true => some (.cnt, ![[], [true], [], []])
    | .cnt, some false => some (.cp, nil4)
    | .cnt, none => some (.dr, nil4)
    | .cp, some _ => some (.cpb, nil4)
    | .cp, none => some (.rest, ![[], [], mk.reverse, []])
    | .cpb, some b => some (.cp, ![[], [], (e b).reverse, []])
    | .cpb, none => some (.dr, nil4)
    | .rest, some b => some (.rest, ![[], [], [b], []])
    | .rest, none => some (.fl, nil4)
    | .dr, some _ => some (.dr, nil4)
    | .dr, none => some (.fl, nil4)
    | .fl, some b => some (.fl, ![[], [], [], [b]])
    | .fl, none => none

macro "sm3" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS, List.replicate_succ]
  try (funext k; fin_cases k <;> simp)))

theorem upd4a (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) w = ![w, [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd4b (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (3 : Fin 4) w = ![[], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem dr_runs : ∀ (n : ℕ) (buf : List Bool),
    Runs (spec e mk) (.run .dr ![[], List.replicate n true, buf, []]) (.run .fl ![[], [], buf, []]) (n + 1)
  | 0, buf => by sm3
  | n + 1, buf => by
    have h1 : Runs (spec e mk) (.run .dr ![[], List.replicate (n + 1) true, buf, []])
        (.run .dr ![[], List.replicate n true, buf, []]) 1 := by sm3
    have := h1.trans (dr_runs n buf)
    simpa [Nat.add_comm] using this

theorem rest_runs : ∀ (w buf : List Bool),
    Runs (spec e mk) (.run .rest ![w, [], buf, []]) (.run .fl ![[], [], w.reverse ++ buf, []]) (w.length + 1)
  | [], buf => by sm3
  | b :: w, buf => by
    have h1 : Runs (spec e mk) (.run .rest ![b :: w, [], buf, []]) (.run .rest ![w, [], b :: buf, []]) 1 := by
      sm3
    have := h1.trans (rest_runs w (b :: buf))
    simpa [Nat.add_comm, List.append_assoc] using this

theorem fl_runs : ∀ (z out : List Bool),
    Runs (spec e mk) (.run .fl ![[], [], z, out]) (.done ![[], [], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by sm3
  | b :: z, out => by
    have h1 : Runs (spec e mk) (.run .fl ![[], [], b :: z, out]) (.run .fl ![[], [], z, b :: out]) 1 := by
      sm3
    have := h1.trans (fl_runs z (b :: out))
    simpa [Nat.add_comm] using this

theorem cp_runs : ∀ (n : ℕ) (w buf : List Bool), ∃ t ≤ 2 * w.length + n + 3,
    Runs (spec e mk) (.run .cp ![w, List.replicate n true, buf, []])
      (.run .fl ![[], [], (cpF e mk n w).reverse ++ buf, []]) t
  | 0, w, buf => by
    have h1 : Runs (spec e mk) (.run .cp ![w, [], buf, []]) (.run .rest ![w, [], mk.reverse ++ buf, []]) 1 := by
      sm3
    refine ⟨1 + (w.length + 1), by omega, ?_⟩
    have := h1.trans (rest_runs e mk w (mk.reverse ++ buf))
    simpa [cpF, List.reverse_append, List.append_assoc] using this
  | n + 1, [], buf => by
    have h1 : Runs (spec e mk) (.run .cp ![[], List.replicate (n + 1) true, buf, []])
        (.run .cpb ![[], List.replicate n true, buf, []]) 1 := by sm3
    have h2 : Runs (spec e mk) (.run .cpb ![[], List.replicate n true, buf, []])
        (.run .dr ![[], List.replicate n true, buf, []]) 1 := by sm3
    refine ⟨1 + 1 + (n + 1), by simp; omega, ?_⟩
    have := (h1.trans h2).trans (dr_runs e mk n buf)
    simpa [cpF] using this
  | n + 1, b :: w, buf => by
    have h1 : Runs (spec e mk) (.run .cp ![b :: w, List.replicate (n + 1) true, buf, []])
        (.run .cpb ![b :: w, List.replicate n true, buf, []]) 1 := by sm3
    have h2 : Runs (spec e mk) (.run .cpb ![b :: w, List.replicate n true, buf, []])
        (.run .cp ![w, List.replicate n true, (e b).reverse ++ buf, []]) 1 := by sm3
    obtain ⟨t, ht, h3⟩ := cp_runs n w ((e b).reverse ++ buf)
    refine ⟨1 + 1 + t, by simp; omega, ?_⟩
    have := (h1.trans h2).trans h3
    simpa [cpF, List.reverse_append, List.append_assoc] using this

theorem cnt_runs : ∀ (w : List Bool) (n : ℕ), ∃ t ≤ 3 * w.length + n + 3,
    Runs (spec e mk) (.run .cnt ![w, List.replicate n true, [], []])
      (.run .fl ![[], [], (cntF e mk n w).reverse, []]) t
  | [], n => by
    have h1 : Runs (spec e mk) (.run .cnt ![[], List.replicate n true, [], []])
        (.run .dr ![[], List.replicate n true, [], []]) 1 := by sm3
    refine ⟨1 + (n + 1), by simp; omega, ?_⟩
    have := h1.trans (dr_runs e mk n [])
    simpa [cntF] using this
  | true :: w, n => by
    have h1 : Runs (spec e mk) (.run .cnt ![true :: w, List.replicate n true, [], []])
        (.run .cnt ![w, List.replicate (n + 1) true, [], []]) 1 := by sm3
    obtain ⟨t, ht, h2⟩ := cnt_runs w (n + 1)
    refine ⟨1 + t, by simp; omega, ?_⟩
    simpa [cntF] using h1.trans h2
  | false :: w, n => by
    have h1 : Runs (spec e mk) (.run .cnt ![false :: w, List.replicate n true, [], []])
        (.run .cp ![w, List.replicate n true, [], []]) 1 := by sm3
    obtain ⟨t, ht, h2⟩ := cp_runs e mk n w []
    refine ⟨1 + t, by simp; omega, ?_⟩
    simpa [cntF] using h1.trans h2

theorem cpF_length (c : ℕ) (he : ∀ b, (e b).length ≤ c) : ∀ (n : ℕ) (w : List Bool),
    (cpF e mk n w).length ≤ c * w.length + mk.length + w.length
  | 0, w => by simp [cpF]
  | n + 1, [] => by simp [cpF]
  | n + 1, b :: w => by
    have := cpF_length c he n w
    have := he b
    simp only [cpF, List.length_append, List.length_cons]
    nlinarith

theorem cntF_length (c : ℕ) (he : ∀ b, (e b).length ≤ c) : ∀ (n : ℕ) (w : List Bool),
    (cntF e mk n w).length ≤ c * w.length + mk.length + w.length
  | _, [] => by simp [cntF]
  | n, true :: w => by
    have := cntF_length c he (n + 1) w
    simp only [cntF, List.length_cons]; nlinarith
  | n, false :: w => by
    have := cpF_length e mk c he n w
    simp only [cntF, List.length_cons]; nlinarith

/-- **`pairF` is a polynomial-time TM2 computation** (`c` bounds the per-bit code length). -/
noncomputable def computable (c : ℕ) (he : ∀ b, (e b).length ≤ c) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (pairF e mk) :=
  StackMachine.computable (spec e mk) .cnt 0 3 (pairF e mk)
    (Polynomial.C (c + 4) * Polynomial.X + Polynomial.C (mk.length + 4)) fun w => by
    obtain ⟨t, ht, h1⟩ := cnt_runs e mk w 0
    have h2 := fl_runs e mk (cntF e mk 0 w).reverse []
    have hl := cntF_length e mk c he 0 w
    refine ⟨t + ((cntF e mk 0 w).reverse.length + 1), ?_, ?_⟩
    · simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      push_cast
      nlinarith
    · rw [upd4a, upd4b]
      have := h1.trans h2
      simpa [pairF] using this

theorem cpF_code : ∀ (x w : List Bool), cpF e mk x.length (x ++ w) = x.flatMap e ++ mk ++ w
  | [], w => by simp [cpF]
  | b :: x, w => by
    simp [cpF, cpF_code x w, List.append_assoc]

/-- **`pairF` on every well-formed pair code.** -/
theorem pairF_code (x w : List Bool) :
    pairF e mk (List.replicate x.length true ++ [false] ++ x ++ w) = x.flatMap e ++ mk ++ w := by
  unfold pairF
  have key : ∀ (j n : ℕ) (u : List Bool), cntF e mk n (List.replicate j true ++ u) = cntF e mk (n + j) u := by
    intro j; induction j with
    | zero => intro n u; rfl
    | succ j ih =>
      intro n u
      rw [List.replicate_succ, List.cons_append, cntF, ih]
      congr 1; omega
  rw [List.append_assoc, List.append_assoc, key, List.singleton_append, cntF, Nat.zero_add, cpF_code]

end PairCode

#print axioms PairCode.computable
#print axioms PairCode.pairF_code
