import Closure.DFConvBoundHalve

/-!
# O155 reader B, DFVS converter: the input phase with step bounds, including the early ends (run 2026-12-04T2228Z)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem kR_runN (wk : Bool) : ∀ (k : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate k true ++ false :: r →
    RN wk (.run .kR S) (.run .nR (Function.update (Function.update S 0 r) 3
      ((if wk then List.replicate k true else []) ++ S 3))) (k + 1)
  | 0, r, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j
    by_cases hj : j = 3
    · subst hj; cases wk <;> simp [P0, Function.update_apply]
    · simp [P0, Function.update_apply, hj]
  | k + 1, r, S, h => by
    refine RN.trans' (b := .run .kR (Function.update (Function.update S 0 (List.replicate k true ++ false :: r))
      3 ((if wk then [true] else []) ++ S 3))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      by_cases hj : j = 3
      · subst hj; cases wk <;> simp [P, P0, Function.update_apply]
      · cases wk <;> simp [P, P0, Function.update_apply, hj]
    · refine (kR_runN wk k r _ (by simp [Function.update_apply])).trans_eq ?_
      congr 1
      funext j
      by_cases hj : j = 3
      · subst hj; cases wk <;> simp [Function.update_apply, List.replicate_succ']
      · by_cases h0 : j = 0
        · subst h0; simp [Function.update_apply]
        · simp [Function.update_apply, hj, h0]

theorem nR_runN (wk : Bool) : ∀ (n : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate n true ++ false :: r →
    RN wk (.run .nR S) (.run (.hS false) (addN n (Function.update S 0 r))) (n + 1)
  | 0, r, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j
    simp [P0, addN]
  | n + 1, r, S, h => by
    refine RN.trans' (b := .run .nR (addN 1 (Function.update S 0 (List.replicate n true ++ false :: r)))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      simp only [P4, addN]
      split_ifs <;> simp
    · refine (nR_runN wk n r _ (by simp [addN, Function.update_apply])).trans_eq ?_
      congr 1
      funext j
      simp only [addN, Function.update_apply]
      by_cases h0 : j = 0
      · subst h0; simp
      · simp only [h0, if_false]
        split_ifs <;> simp [List.replicate_succ']

theorem skR_runN (wk : Bool) : ∀ (a : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → RN wk (.run .skR S) (.run .skS (Function.update S 0 r)) (a + 1)
  | 0, r, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | a + 1, r, S, h => by
    refine RN.trans' (b := .run .skR (Function.update S 0 (List.replicate a true ++ false :: r))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · refine (skR_runN wk a r _ (by simp)).trans_eq ?_
      simp

theorem mS_runN (wk : Bool) : ∀ (m : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate m true ++ false :: r → RN wk (.run .mS S) (.run .rowS (Function.update S 0 r)) (m + 1)
  | 0, r, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | m + 1, r, S, h => by
    refine RN.trans' (b := .run .mS (Function.update S 0 (List.replicate m true ++ false :: r))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · refine (mS_runN wk m r _ (by simp)).trans_eq ?_
      simp


theorem kR_endN (wk : Bool) : ∀ (k : ℕ) (S : Fin 14 → List Bool), S 0 = List.replicate k true →
    RN wk (.run .kR S) (.run (.dr 0) (Function.update (Function.update S 0 []) 3
      ((if wk then List.replicate k true else []) ++ S 3))) (k + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; fin_cases j <;> cases wk <;> simp [P0, Function.update_apply, h]
  | k + 1, S, h => by
    refine RN.trans' (b := .run .kR (Function.update (Function.update S 0 (List.replicate k true))
      3 ((if wk then [true] else []) ++ S 3))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> cases wk <;> simp [P, P0, Function.update_apply]
    · refine (kR_endN wk k _ (by simp [Function.update_apply])).trans_eq ?_
      congr 1
      funext j; fin_cases j <;> cases wk <;> simp [Function.update_apply, rep_cons, List.replicate_succ]

theorem nR_endN (wk : Bool) : ∀ (n : ℕ) (S : Fin 14 → List Bool), S 0 = List.replicate n true →
    RN wk (.run .nR S) (.run (.dr 0) (addN n (Function.update S 0 []))) (n + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; fin_cases j <;> simp [P0, addN, Function.update_apply, h]
  | n + 1, S, h => by
    refine RN.trans' (b := .run .nR (addN 1 (Function.update S 0 (List.replicate n true)))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P4, addN]
    · refine (nR_endN wk n _ (by simp [addN, Function.update_apply])).trans_eq ?_
      congr 1
      funext j; fin_cases j <;> simp [addN, Function.update_apply, rep_cons, List.replicate_succ]

theorem skR_endN (wk : Bool) : ∀ (a : ℕ) (S : Fin 14 → List Bool), S 0 = List.replicate a true →
    RN wk (.run .skR S) (.run (.dr 0) (Function.update S 0 [])) (a + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | a + 1, S, h => by
    refine RN.trans' (b := .run .skR (Function.update S 0 (List.replicate a true))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · exact (skR_endN wk a _ (by simp)).trans_eq (by simp)

theorem mS_endN (wk : Bool) : ∀ (m : ℕ) (S : Fin 14 → List Bool), S 0 = List.replicate m true →
    RN wk (.run .mS S) (.run (.dr 0) (Function.update S 0 [])) (m + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | m + 1, S, h => by
    refine RN.trans' (b := .run .mS (Function.update S 0 (List.replicate m true))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · exact (mS_endN wk m _ (by simp)).trans_eq (by simp)

end DFConv
