import Closure.StackMachine
import Closure.StackMachines
import Closure.TM2Keep

/-!
# Swapping the two parts of a pair code (general tool for target O)

`swap : u ↦ enc (sp u).2 ++ [false, false] ++ (sp u).1` (`TM2Keep.sp` splits a pair-coded word, total on every
word), a polynomial-time stack machine, time `4 |u| + 4`. On a pair code: `enc x ++ [false, false] ++ w ↦
enc w ++ [false, false] ++ x` (`swF_enc`). With `TM2Keep.keep` it lets a machine act on the SECOND part of a pair
code: `swap ∘ keep g ∘ swap` maps `enc x ++ [false, false] ++ w` to `enc x ++ [false, false] ++ g w`.

Stacks (`Fin 4`): input, `X` (first part, reversed), `W` (second part, reversed), output. States follow `sp`
exactly: `a` reads a flag, `b` the bit after a `true` flag (a missing bit counts as `false`), `c` skips the bit
after a `false` flag, `d` reads the rest; then `X` and `W` are poured onto the output.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TM2Swap

open TM2Keep

inductive SQ | a | b | c | d | pX | pW
  deriving DecidableEq

instance : Fintype SQ where
  elems := {.a, .b, .c, .d, .pX, .pW}
  complete := by intro x; cases x <;> simp

@[simp] def swSpec : Spec (Fin 4) SQ where
  rd q := match q with
    | .a => some 0
    | .b => some 0
    | .c => some 0
    | .d => some 0
    | .pX => some 1
    | .pW => some 2
  δ q o := match q, o with
    | .a, none => some (.d, ![[], [], [], []])
    | .a, some true => some (.b, ![[], [], [], []])
    | .a, some false => some (.c, ![[], [], [], []])
    | .b, some x => some (.a, ![[], [x], [], []])
    | .b, none => some (.d, ![[], [false], [], []])
    | .c, _ => some (.d, ![[], [], [], []])
    | .d, some x => some (.d, ![[], [], [x], []])
    | .d, none => some (.pX, ![[], [], [], []])
    | .pX, some x => some (.pX, ![[], [], [], [x]])
    | .pX, none => some (.pW, ![[], [], [], [false, false]])
    | .pW, some x => some (.pW, ![[], [], [], [true, x]])
    | .pW, none => none

/-- The function computed. -/
def swF (u : List Bool) : List Bool := enc (sp u).2 ++ [false, false] ++ (sp u).1

theorem swF_enc (x w : List Bool) : swF (enc x ++ [false, false] ++ w) = enc w ++ [false, false] ++ x := by
  simp only [swF, sp_enc]

theorem sp_len : ∀ (n : ℕ) (u : List Bool), u.length ≤ n → (sp u).1.length + (sp u).2.length ≤ u.length
  | 0, u, h => by
    cases u with
    | nil => simp [sp]
    | cons a r => simp at h
  | n + 1, u, h => by
    match u with
    | [] => simp [sp]
    | false :: r => rw [sp]; simp; omega
    | true :: r =>
      have ih := sp_len n r.tail (by simp at h ⊢; omega)
      rw [sp]
      simp only [List.length_cons, List.length_tail] at ih ⊢
      omega

theorem rd_loop : ∀ (n : ℕ) (u X : List Bool), u.length ≤ n → ∃ t ≤ u.length + 1,
    Runs swSpec (.run .a ![u, X, [], []]) (.run .d ![(sp u).2, (sp u).1.reverse ++ X, [], []]) t
  | _, [], X, _ => ⟨1, by simp, by rw [sp]; sm_step⟩
  | _, [false], X, _ => ⟨2, by simp, by
      rw [sp]
      have h1 : Runs swSpec (.run .a ![[false], X, [], []]) (.run .c ![[], X, [], []]) 1 := by sm_step
      have h2 : Runs swSpec (.run .c ![[], X, [], []]) (.run .d ![[], X, [], []]) 1 := by sm_step
      simpa using h1.trans h2⟩
  | _, false :: y :: r, X, _ => ⟨2, by simp, by
      rw [sp]
      have h1 : Runs swSpec (.run .a ![false :: y :: r, X, [], []]) (.run .c ![y :: r, X, [], []]) 1 := by
        sm_step
      have h2 : Runs swSpec (.run .c ![y :: r, X, [], []]) (.run .d ![r, X, [], []]) 1 := by sm_step
      simpa using h1.trans h2⟩
  | _, [true], X, _ => ⟨2, by simp, by
      rw [sp]
      have h1 : Runs swSpec (.run .a ![[true], X, [], []]) (.run .b ![[], X, [], []]) 1 := by sm_step
      have h2 : Runs swSpec (.run .b ![[], X, [], []]) (.run .d ![[], false :: X, [], []]) 1 := by sm_step
      have := h1.trans h2
      simp only [List.tail_nil, List.head?_nil, Option.getD_none] at this ⊢
      rw [show sp [] = ([], []) by rw [sp]]
      simpa using this⟩
  | 0, true :: y :: r, X, h => by simp at h
  | n + 1, true :: y :: r, X, h => by
      obtain ⟨t, ht, hr⟩ := rd_loop n r (y :: X) (by simp at h; omega)
      refine ⟨t + 2, by simp; omega, ?_⟩
      have h1 : Runs swSpec (.run .a ![true :: y :: r, X, [], []]) (.run .b ![y :: r, X, [], []]) 1 := by
        sm_step
      have h2 : Runs swSpec (.run .b ![y :: r, X, [], []]) (.run .a ![r, y :: X, [], []]) 1 := by sm_step
      have := (h1.trans h2).trans hr
      rw [sp]
      simpa [Nat.add_comm] using this

theorem d_loop (X : List Bool) : ∀ (r W : List Bool),
    Runs swSpec (.run .d ![r, X, W, []]) (.run .pX ![[], X, r.reverse ++ W, []]) (r.length + 1)
  | [], W => by sm_step
  | x :: r, W => by
    have h1 : Runs swSpec (.run .d ![x :: r, X, W, []]) (.run .d ![r, X, x :: W, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d_loop X r (x :: W))

theorem pX_loop (W : List Bool) : ∀ (z out : List Bool),
    Runs swSpec (.run .pX ![[], z, W, out])
      (.run .pW ![[], [], W, [false, false] ++ z.reverse ++ out]) (z.length + 1)
  | [], out => by sm_step
  | x :: z, out => by
    have h1 : Runs swSpec (.run .pX ![[], x :: z, W, out]) (.run .pX ![[], z, W, x :: out]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (pX_loop W z (x :: out))

theorem pW_loop : ∀ (a out : List Bool),
    Runs swSpec (.run .pW ![[], [], a, out]) (.done ![[], [], [], enc a.reverse ++ out]) (a.length + 1)
  | [], out => by sm_step; all_goals simp [enc]
  | x :: a, out => by
    have h1 : Runs swSpec (.run .pW ![[], [], x :: a, out]) (.run .pW ![[], [], a, true :: x :: out]) 1 := by
      sm_step
    have := h1.trans (pW_loop a (true :: x :: out))
    simpa [Nat.add_comm, enc_append, enc] using this

theorem upd0 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 4) w = ![w, [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd3 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (3 : Fin 4) w = ![[], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **Swapping the parts of a pair code is a polynomial-time TM2 computation.** -/
noncomputable def swap : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) swF :=
  computable swSpec .a 0 3 swF (4 * Polynomial.X + 4) fun u => by
    obtain ⟨t, ht, h1⟩ := rd_loop u.length u [] le_rfl
    have h2 := d_loop ((sp u).1.reverse ++ []) (sp u).2 []
    have h3 := pX_loop ((sp u).2.reverse ++ []) ((sp u).1.reverse ++ []) []
    have h4 := pW_loop ((sp u).2.reverse ++ []) ([false, false] ++ ((sp u).1.reverse ++ []).reverse ++ [])
    have hl := sp_len u.length u le_rfl
    refine ⟨t + ((sp u).2.length + 1) + (((sp u).1.reverse ++ []).length + 1) +
      (((sp u).2.reverse ++ []).length + 1), ?_, ?_⟩
    · simp only [List.append_nil, List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    · rw [upd0, upd3]
      have := ((h1.trans h2).trans h3).trans h4
      simpa [swF] using this

theorem swap_finite : ∀ k, Finite (swap.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

end TM2Swap

#print axioms TM2Swap.swap
#print axioms TM2Swap.swF_enc
