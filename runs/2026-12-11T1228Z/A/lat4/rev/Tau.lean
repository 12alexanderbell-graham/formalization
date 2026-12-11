import Rev4.RevDefs
import Rev4.StackMachine

/-! # W3: the prefix-code translator (run 2026-12-11T1228Z)

`tau` turns `true :: QL.bitsOf (s, r) ++ junk` (Anthropic's prefix code of a pair of bit lists, after a leading
`true`, followed by anything) into reader A's self-delimited `s` followed by `r`. It is a finite-state transducer
(one list of at most two output bits per input bit), compiled to a stack machine with three stacks (input, a buffer
holding the reversed output, output) and then to a polynomial-time `TM2` machine by `StackMachine.computable`.

Anthropic's code: `QL.bitsOf (s, r) = true :: (code s ++ code r)`, `code [] = [false]`,
`code (b :: l) = true :: (bitCode b ++ code l)`, `bitCode false = [false]`, `bitCode true = [true, false, false]`.
The transducer: lead `true`, pair `true`; for `s`: `false` ends `s` (write `false, false`), `true` then a bit tree:
`false` is the bit `false` (write `true, false`), `true` is the bit `true` (write `true, true`, skip two bits); for
`r` the same but writing the bit only; after `r` (or on a malformed input) the rest is read and ignored. -/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Rev4

namespace TauM

/-! ## Anthropic's code of a pair of bit lists -/

/-- The prefix code of a bit. -/
def bitCode (b : Bool) : List Bool := if b then [true, false, false] else [false]

/-- The prefix code of a bit list (right comb of bit trees). -/
def code : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: (bitCode b ++ code l)

theorem prefixCode_enc_list (l : List Bool) : (QL.enc l).prefixCode = code l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show true :: ((QL.BinaryTree.bit b).prefixCode ++ (QL.enc l).prefixCode) = _
    rw [ih]
    cases b <;> rfl

theorem bitsOf_pair (s r : List Bool) : QL.bitsOf (s, r) = true :: (code s ++ code r) := by
  show true :: ((QL.enc s).prefixCode ++ (QL.enc r).prefixCode) = _
  rw [prefixCode_enc_list, prefixCode_enc_list]

/-! ## Finite-state transducers with list outputs, as stack machines -/

section Transducer

variable {Qt : Type} (δt : Qt → Bool → Qt × List Bool) (fin : Qt → List Bool)

/-- One machine step, proved by evaluating the pure step function. -/
macro "sm_step" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS]
  try (funext k; fin_cases k <;> simp)))

/-- The transduction: `δt` per input bit, `fin` at the end. -/
@[simp] def runT : Qt → List Bool → List Bool
  | q, [] => fin q
  | q, b :: bs => (δt q b).2 ++ runT (δt q b).1 bs

theorem runT_length_le (c : ℕ) (hc : ∀ q b, (δt q b).2.length ≤ c) (hf : ∀ q, (fin q).length ≤ c) :
    ∀ (q : Qt) (w : List Bool), (runT δt fin q w).length ≤ c * w.length + c
  | q, [] => by simpa [runT] using hf q
  | q, b :: bs => by
    have := runT_length_le c hc hf (δt q b).1 bs
    have := hc q b
    simp only [runT, List.length_append, List.length_cons]
    nlinarith

/-- States: `some q` = reading in state `q`; `none` = moving the buffer to the output. -/
@[simp] def gtSpec : Spec (Fin 3) (Option Qt) where
  rd q := match q with
    | some _ => some 0
    | none => some 1
  δ q o := match q, o with
    | some q, some b => some (some (δt q b).1, ![[], (δt q b).2.reverse, []])
    | some q, none => some (none, ![[], (fin q).reverse, []])
    | none, some b => some (none, ![[], [], [b]])
    | none, none => none

theorem gt_read : ∀ (w : List Bool) (q : Qt) (buf : List Bool),
    Runs (gtSpec δt fin) (.run (some q) ![w, buf, []])
      (.run none ![[], (runT δt fin q w).reverse ++ buf, []]) (w.length + 1)
  | [], q, buf => by
    sm_step
  | b :: w, q, buf => by
    have h1 : Runs (gtSpec δt fin) (.run (some q) ![b :: w, buf, []])
        (.run (some (δt q b).1) ![w, (δt q b).2.reverse ++ buf, []]) 1 := by
      sm_step
    have := h1.trans (gt_read w (δt q b).1 ((δt q b).2.reverse ++ buf))
    simpa [runT, Nat.add_comm, List.reverse_append] using this

theorem gt_flush : ∀ (z out : List Bool),
    Runs (gtSpec δt fin) (.run none ![[], z, out]) (.done ![[], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by
    sm_step
  | b :: z, out => by
    have h1 : Runs (gtSpec δt fin) (.run none ![[], b :: z, out]) (.run none ![[], z, b :: out]) 1 := by
      sm_step
    have := h1.trans (gt_flush z (b :: out))
    simpa [Nat.add_comm] using this

theorem upd3 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 3) w = ![w, [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd3' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (2 : Fin 3) w = ![[], [], w] := by
  funext k; fin_cases k <;> rfl

variable [Fintype Qt]

/-- A finite-state transducer with bounded list outputs is a polynomial-time TM2 computation. -/
noncomputable def transducer (q₀ : Qt) (c : ℕ) (hc : ∀ q b, (δt q b).2.length ≤ c)
    (hf : ∀ q, (fin q).length ≤ c) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runT δt fin q₀) :=
  computable (gtSpec δt fin) (some q₀) 0 2 (runT δt fin q₀)
    (Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (c + 2)) fun w => by
    refine ⟨w.length + 1 + ((runT δt fin q₀ w).length + 1), ?_, ?_⟩
    · have := runT_length_le δt fin c hc hf q₀ w
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    · rw [upd3, upd3']
      have h1 := gt_read δt fin w q₀ []
      rw [List.append_nil] at h1
      have := h1.trans (gt_flush δt fin (runT δt fin q₀ w).reverse [])
      simpa using this

end Transducer

/-! ## The translator -/

/-- States of the translator. -/
inductive TQ
  | lead | pair | s0 | sb | sk2 | sk1 | r0 | rb | rk2 | rk1 | junk
  deriving DecidableEq

instance : Fintype TQ :=
  ⟨{.lead, .pair, .s0, .sb, .sk2, .sk1, .r0, .rb, .rk2, .rk1, .junk}, fun x => by cases x <;> simp⟩

/-- The transition: next state and the bits written. -/
def δτ : TQ → Bool → TQ × List Bool
  | .lead, true => (.pair, [])
  | .lead, false => (.junk, [])
  | .pair, true => (.s0, [])
  | .pair, false => (.junk, [])
  | .s0, false => (.r0, [false, false])
  | .s0, true => (.sb, [])
  | .sb, false => (.s0, [true, false])
  | .sb, true => (.sk2, [true, true])
  | .sk2, _ => (.sk1, [])
  | .sk1, _ => (.s0, [])
  | .r0, false => (.junk, [])
  | .r0, true => (.rb, [])
  | .rb, false => (.r0, [false])
  | .rb, true => (.rk2, [true])
  | .rk2, _ => (.rk1, [])
  | .rk1, _ => (.r0, [])
  | .junk, _ => (.junk, [])

/-- Nothing is written at the end of the input. -/
def finτ : TQ → List Bool := fun _ => []

theorem run_junk : ∀ w : List Bool, runT δτ finτ .junk w = []
  | [] => rfl
  | b :: w => by cases b <;> simp [runT, δτ, run_junk w]

theorem run_r (r rest : List Bool) :
    runT δτ finτ .r0 (code r ++ rest) = r ++ runT δτ finτ .junk rest := by
  induction r with
  | nil => simp [code, runT, δτ]
  | cons b r ih => cases b <;> simp [code, bitCode, runT, δτ, ih]

theorem run_s (s rest : List Bool) :
    runT δτ finτ .s0 (code s ++ rest) =
      (s.flatMap fun b => [true, b]) ++ (false :: false :: runT δτ finτ .r0 rest) := by
  induction s with
  | nil => simp [code, runT, δτ]
  | cons b s ih => cases b <;> simp [code, bitCode, runT, δτ, ih]

end TauM

open TauM

/-- The translator from Anthropic's string of a pair `(s, r)` (after a leading `true`) to reader A's
self-delimited `s` followed by `r`. -/
def tau (w : List Bool) : List Bool := runT δτ finτ .lead w

theorem tau_spec (s r junk : List Bool) : tau (true :: QL.bitsOf (s, r) ++ junk) = ReaderLat4A.selfDelim s ++ r := by
  rw [bitsOf_pair]
  simp only [tau, List.cons_append, List.append_assoc, runT, δτ, run_s, run_r, run_junk,
    ReaderLat4A.selfDelim]
  simp

theorem tau_poly : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) tau) :=
  ⟨transducer δτ finτ TQ.lead 2 (fun q b => by cases q <;> cases b <;> simp [δτ])
    (fun q => by simp [finτ])⟩

end Rev4

#print axioms Rev4.tau_spec
#print axioms Rev4.tau_poly
