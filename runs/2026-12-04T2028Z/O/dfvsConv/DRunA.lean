import Closure.DFConvMachine

/-!
# O155 reader B, DFVS converter: the run on valid words, part A (reachability, the frames of `k` and `n`, binary
by halving)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

def Reach (wk : Bool) (c c' : Cfg (Fin 14) DQ) : Prop := ∃ t, Runs (spec wk) c c' t

theorem Reach.trans {wk : Bool} {a b c : Cfg (Fin 14) DQ} (h1 : Reach wk a b) (h2 : Reach wk b c) :
    Reach wk a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (wk : Bool) (a : Cfg (Fin 14) DQ) : Reach wk a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {wk : Bool} {a b : Cfg (Fin 14) DQ} (h : step (spec wk) a = some b) : Reach wk a b :=
  ⟨1, Runs.single h⟩

theorem Reach.of_eq {wk : Bool} {a b : Cfg (Fin 14) DQ} (h : a = b) : Reach wk a b := h ▸ Reach.refl wk a

/-- `encNat` of reader B: binary digits, least significant first, each doubled, then `[true, false]`. -/
def encN (x : ℕ) : List Bool := (x.bits.flatMap fun b => [b, b]) ++ [true, false]

/-! ## The frame of `k` -/

theorem kR_run (wk : Bool) : ∀ (k : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate k true ++ false :: r →
    Reach wk (.run .kR S) (.run .nR (Function.update (Function.update S 0 r) 3
      ((if wk then List.replicate k true else []) ++ S 3)))
  | 0, r, S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j
    by_cases hj : j = 3
    · subst hj; cases wk <;> simp [P0, Function.update_apply]
    · simp [P0, Function.update_apply, hj]
  | k + 1, r, S, h => by
    refine Reach.trans (b := .run .kR (Function.update (Function.update S 0 (List.replicate k true ++ false :: r))
      3 ((if wk then [true] else []) ++ S 3))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      by_cases hj : j = 3
      · subst hj; cases wk <;> simp [P, P0, Function.update_apply]
      · cases wk <;> simp [P, P0, Function.update_apply, hj]
    · refine (kR_run wk k r _ (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext j
      by_cases hj : j = 3
      · subst hj; cases wk <;> simp [Function.update_apply, List.replicate_succ']
      · by_cases h0 : j = 0
        · subst h0; simp [Function.update_apply]
        · simp [Function.update_apply, hj, h0]

/-! ## The frame of `n`, onto `N`, `Rr`, `Cn`, `Sk` -/

/-- `true^n` pushed on each of the stacks 1, 4, 5, 6. -/
def addN (n : ℕ) (S : Fin 14 → List Bool) : Fin 14 → List Bool :=
  fun j => if j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 6 then List.replicate n true ++ S j else S j

theorem nR_run (wk : Bool) : ∀ (n : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate n true ++ false :: r →
    Reach wk (.run .nR S) (.run (.hS false) (addN n (Function.update S 0 r)))
  | 0, r, S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j
    simp [P0, addN]
  | n + 1, r, S, h => by
    refine Reach.trans (b := .run .nR (addN 1 (Function.update S 0 (List.replicate n true ++ false :: r)))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      simp only [P4, addN]
      split_ifs <;> simp
    · refine (nR_run wk n r _ (by simp [addN, Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext j
      simp only [addN, Function.update_apply]
      by_cases h0 : j = 0
      · subst h0; simp
      · simp only [h0, if_false]
        split_ifs <;> simp [List.replicate_succ']

end DFConv

#print axioms DFConv.kR_run
#print axioms DFConv.nR_run
