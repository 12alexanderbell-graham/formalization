import Closure.DFConvCellA

/-!
# O155 reader B, DFVS converter: the second endpoint of an arc record against `J` (run 2026-12-04T2228Z)

The `b` states mirror the `a` states of `DCellA.lean` with `J` (stack 9) for `I` (stack 8); `bPart` ends in
`aS (fd || (eq && decide (b = j)))`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem bE_run (wk fd : Bool) : ∀ (i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 9 = List.replicate i true → S 10 = List.replicate c true →
    Reach wk (.run (.bE fd eq) S) (.run (.bM fd (eq && decide (i = 0)))
      (Function.update (Function.update S 9 []) 10 (List.replicate (c + i) true)))
  | 0, c, eq, S, h9, h10 => by
    apply Reach.single
    simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      decide_true, Bool.and_true, true_and, Nat.add_zero]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h9, h10]
  | i + 1, c, eq, S, h9, h10 => by
    refine Reach.trans (b := .run (.bE fd false) (Function.update (Function.update S 9 (List.replicate i true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · refine (bE_run wk fd i (c + 1) false _ (by simp [Function.update_apply]) (by simp)).trans (Reach.of_eq ?_)
      simp only [Bool.false_and, decide_eq_true_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.and_false]
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + i = c + (i + 1) by omega]

theorem bM_run (wk fd eq : Bool) : ∀ (c d : ℕ) (S : Fin 14 → List Bool),
    S 10 = List.replicate c true → S 9 = List.replicate d true →
    Reach wk (.run (.bM fd eq) S) (.run (.aS (fd || eq))
      (Function.update (Function.update S 10 []) 9 (List.replicate (c + d) true)))
  | 0, d, S, h10, h9 => by
    apply Reach.single
    simp only [step, popS, spec, h10, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h9, h10]
  | c + 1, d, S, h10, h9 => by
    refine Reach.trans (b := .run (.bM fd eq) (Function.update (Function.update S 10 (List.replicate c true))
      9 (List.replicate (d + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h10, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h9, List.replicate_succ]
    · refine (bM_run wk fd eq c (d + 1) _ (by simp [Function.update_apply]) (by simp)).trans (Reach.of_eq ?_)
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + (d + 1) = c + 1 + d by omega]

theorem bT_run (wk fd : Bool) (r : List Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → S 9 = List.replicate i true → S 10 = List.replicate c true →
    Reach wk (.run (.bT fd eq) S) (.run (.bM fd (eq && decide (a + 1 = i)))
      (Function.update (Function.update (Function.update (Function.update S 0 r) 9 []) 10
        (List.replicate (c + i) true)) 11 (false :: List.replicate a true ++ S 11)))
  | 0, 0, c, eq, S, h0, h9, h10 => by
    refine Reach.trans (b := .run (.bR fd false) S) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    refine Reach.trans (b := .run (.bE fd false) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bE_run wk fd 0 c false _ (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans
      (Reach.of_eq ?_)
    simp only [Bool.false_and, Bool.and_false, zero_add, Nat.add_zero, decide_true]
    congr 1
    · cases eq <;> simp
    · funext j; fin_cases j <;> simp [Function.update_apply, h9]
  | 0, k + 1, c, eq, S, h0, h9, h10 => by
    refine Reach.trans (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    refine Reach.trans (b := .run (.bE fd eq) (Function.update (Function.update (Function.update
      (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, Function.update_apply, h0, List.replicate_zero, List.nil_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bE_run wk fd k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + k = c + (k + 1) by omega]
  | a + 1, 0, c, eq, S, h0, h9, h10 => by
    refine Reach.trans (b := .run (.bR fd false) S) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h9, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h9]
    refine Reach.trans (b := .run (.bT fd false) (Function.update (Function.update S 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bT_run wk fd r a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h9])
      (by simp [Function.update_apply, h10])).trans (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, h9, List.replicate_succ']
  | a + 1, k + 1, c, eq, S, h0, h9, h10 => by
    refine Reach.trans (b := .run (.bR fd eq) (Function.update (Function.update S 9 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h9, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    refine Reach.trans (b := .run (.bT fd eq) (Function.update (Function.update (Function.update
      (Function.update S 9 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, Function.update_apply, h0, List.replicate_succ, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bT_run wk fd r a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, List.replicate_succ', show c + 1 + k = c + (k + 1) by omega]

/-- **The second endpoint against `J`.** -/
theorem bPart (wk fd eq : Bool) (b j : ℕ) (r : List Bool) (S : Fin 14 → List Bool)
    (h0 : S 0 = ur b ++ r) (h9 : S 9 = List.replicate j true) (h10 : S 10 = []) :
    Reach wk (.run (.bS fd eq) S) (.run (.aS (fd || (eq && decide (b = j))))
      (Function.update (Function.update S 0 r) 11 ((ur b).reverse ++ S 11))) := by
  rcases b with _ | b
  · refine Reach.trans (b := .run (.bE fd eq) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, ur, List.replicate_zero, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bE_run wk fd j 0 eq _ (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans ?_
    refine (bM_run wk fd _ j 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    all_goals first
      | simp [eq_comm]; done
      | (funext j; fin_cases j <;> simp [Function.update_apply, h9, h10, ur])
  · refine Reach.trans (b := .run (.bT fd eq) (Function.update (Function.update S 0
      (List.replicate b true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, ur, List.replicate_succ, List.cons_append, List.append_assoc,
        List.singleton_append, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (bT_run wk fd r b j 0 eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h9])
      (by simp [Function.update_apply, h10])).trans ?_
    refine (bM_run wk fd _ j 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    all_goals first
      | simp; done
      | (funext j; fin_cases j <;> simp [Function.update_apply, h9, h10, ur, rep_cons, List.replicate_succ])

end DFConv
