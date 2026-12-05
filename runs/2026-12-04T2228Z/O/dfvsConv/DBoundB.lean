import Closure.DFConvBound

/-!
# O155 reader B, DFVS converter: bounded runs for the second endpoint (against `J`, stack 9) (run 2026-12-04T2228Z)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem bE_runN (wk fd : Bool) : ∀ (i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 9 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.bE fd eq) S) (.run (.bM fd (eq && decide (i = 0)))
      (Function.update (Function.update S 9 []) 10 (List.replicate (c + i) true))) (i + 1)
  | 0, c, eq, S, h9, h10 => by
    apply RN.single
    simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      decide_true, Bool.and_true, true_and, Nat.add_zero]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h9, h10]
  | i + 1, c, eq, S, h9, h10 => by
    refine RN.step (b := .run (.bE fd false) (Function.update (Function.update S 9 (List.replicate i true))
      10 (List.replicate (c + 1) true))) ?_
      ((bE_runN wk fd i (c + 1) false _ (by simp [Function.update_apply]) (by simp)).trans (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [Bool.false_and, decide_eq_true_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.and_false]
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + i = c + (i + 1) by omega]

theorem bM_runN (wk fd eq : Bool) : ∀ (c d : ℕ) (S : Fin 14 → List Bool),
    S 10 = List.replicate c true → S 9 = List.replicate d true →
    RN wk (.run (.bM fd eq) S) (.run (.aS (fd || eq))
      (Function.update (Function.update S 10 []) 9 (List.replicate (c + d) true))) (c + 1)
  | 0, d, S, h10, h9 => by
    apply RN.single
    simp only [step, popS, spec, h10, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h9, h10]
  | c + 1, d, S, h10, h9 => by
    refine RN.step (b := .run (.bM fd eq) (Function.update (Function.update S 10 (List.replicate c true))
      9 (List.replicate (d + 1) true))) ?_
      ((bM_runN wk fd eq c (d + 1) _ (by simp [Function.update_apply]) (by simp)).trans (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h10, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h9, List.replicate_succ]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + (d + 1) = c + 1 + d by omega]

theorem bT_runN (wk fd : Bool) (r : List Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → S 9 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.bT fd eq) S) (.run (.bM fd (eq && decide (a + 1 = i)))
      (Function.update (Function.update (Function.update (Function.update S 0 r) 9 []) 10
        (List.replicate (c + i) true)) 11 (false :: List.replicate a true ++ S 11))) (2 * a + i + 4)
  | 0, 0, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd false) S) ?_ (RN.step (b := .run (.bE fd false)
      (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_
      ((bE_runN wk fd 0 c false _ (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    · simp only [step, popS, spec, h0, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | (cases eq <;> simp); done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h9])
  | 0, k + 1, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.bE fd eq) (Function.update (Function.update
      (Function.update (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0 r) 11
      (false :: S 11))) ?_
      ((bE_runN wk fd k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_zero, List.nil_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + k = c + (k + 1) by omega])
  | a + 1, 0, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd false) S) ?_ (RN.step (b := .run (.bT fd false) (Function.update
      (Function.update S 0 (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_
      ((bT_runN wk fd r a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h9])
        (by simp [Function.update_apply, h10])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    · simp only [step, popS, spec, h0, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h9, rep_cons, List.replicate_succ])
  | a + 1, k + 1, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.bT fd eq) (Function.update (Function.update
      (Function.update (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_
      ((bT_runN wk fd r a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
        (by simp [Function.update_apply])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_succ, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, rep_cons, List.replicate_succ,
            show c + 1 + k = c + (k + 1) by omega])

theorem bT_endN (wk fd : Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true → S 9 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.bT fd eq) S) (.run (.bM fd false)
      (Function.update (Function.update (Function.update (Function.update S 0 []) 9 []) 10
        (List.replicate (c + i) true)) 11 (List.replicate a true ++ S 11))) (2 * a + i + 4)
  | 0, 0, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd false) S) ?_ (RN.step (b := .run (.bE fd false) S) ?_
      ((bE_runN wk fd 0 c false _ h9 h10).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    · simp only [step, popS, spec, h0, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h0]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h0, h9]
  | 0, k + 1, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.bE fd false) (Function.update
      (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true))) ?_
      ((bE_runN wk fd k (c + 1) false _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_zero, List.head?_nil,
        Option.some.injEq, Cfg.run.injEq, true_and]
      simp [h0]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h0]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h0, show c + 1 + k = c + (k + 1) by omega]
  | a + 1, 0, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd false) S) ?_ (RN.step (b := .run (.bT fd false) (Function.update
      (Function.update S 0 (List.replicate a true)) 11 (true :: S 11))) ?_
      ((bT_endN wk fd a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h9])
        (by simp [Function.update_apply, h10])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    · simp only [step, popS, spec, h0, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h9, rep_cons, List.replicate_succ]
  | a + 1, k + 1, c, eq, S, h0, h9, h10 => by
    refine RN.step (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.bT fd eq) (Function.update (Function.update
      (Function.update (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true)) 11 (true :: S 11))) ?_
      ((bT_endN wk fd a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
        (by simp [Function.update_apply])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, rep_cons, List.replicate_succ,
        show c + 1 + k = c + (k + 1) by omega]

theorem bPartN (wk fd eq : Bool) (b j : ℕ) (r : List Bool) (S : Fin 14 → List Bool)
    (h0 : S 0 = ur b ++ r) (h9 : S 9 = List.replicate j true) (h10 : S 10 = []) :
    RN wk (.run (.bS fd eq) S) (.run (.aS (fd || (eq && decide (b = j))))
      (Function.update (Function.update S 0 r) 11 ((ur b).reverse ++ S 11))) (2 * b + 2 * j + 6) := by
  rcases b with _ | b
  · refine RN.step (b := .run (.bE fd eq) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_
      (((bE_runN wk fd j 0 eq _ (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans
        (bM_runN wk fd _ (0 + j) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))).trans
        (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h0, ur, List.replicate_zero, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp [eq_comm]; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h9, h10, ur])
  · refine RN.step (b := .run (.bT fd eq) (Function.update (Function.update S 0
      (List.replicate b true ++ false :: r)) 11 (true :: S 11))) ?_
      (((bT_runN wk fd r b j 0 eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h9])
        (by simp [Function.update_apply, h10])).trans
        (bM_runN wk fd _ (0 + j) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))).trans
        (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h0, ur, List.replicate_succ, List.cons_append, List.append_assoc,
        List.singleton_append, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h9, h10, ur, rep_cons, List.replicate_succ])

/-- The input ends before the second endpoint: back to `aS fd` with nothing consumed. -/
theorem bEmptyN (wk fd eq : Bool) (j : ℕ) (S : Fin 14 → List Bool)
    (h0 : S 0 = []) (h9 : S 9 = List.replicate j true) (h10 : S 10 = []) :
    RN wk (.run (.bS fd eq) S) (.run (.aS fd) S) (2 * j + 3) := by
  refine RN.step (b := .run (.bE fd false) S) ?_
    (((bE_runN wk fd j 0 false _ h9 (by simp [h10])).trans
      (bM_runN wk fd _ (0 + j) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))).trans
      (RN.of_eq ?_)) (by omega)
  · simp only [step, popS, spec, h0, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h0]
  · congr 1
    all_goals first
      | simp; done
      | (funext k; fin_cases k <;> simp [Function.update_apply, h9, h10])

end DFConv
