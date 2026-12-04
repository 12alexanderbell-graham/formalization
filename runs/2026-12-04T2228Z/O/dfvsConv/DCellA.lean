import Closure.DFConvSkip

/-!
# O155 reader B, DFVS converter: one endpoint of an arc record against a unary counter (run 2026-12-04T2228Z)

`aPart`: from `aS fd` with the record `ur a` on top of stack 0, `I = true^i` (stack 8) and `T` (stack 10) empty, the
machine reaches `bS fd (decide (a = i))` with the record moved (reversed) onto `E'` (stack 11) and `I`, `T` restored.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem rep_cons {α : Type} (a : ℕ) (x : α) (l : List α) :
    List.replicate a x ++ x :: l = x :: (List.replicate a x ++ l) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, ih]

theorem aE_run (wk fd : Bool) : ∀ (i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 8 = List.replicate i true → S 10 = List.replicate c true →
    Reach wk (.run (.aE fd eq) S) (.run (.aM fd (eq && decide (i = 0)))
      (Function.update (Function.update S 8 []) 10 (List.replicate (c + i) true)))
  | 0, c, eq, S, h8, h10 => by
    apply Reach.single
    simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      decide_true, Bool.and_true, true_and, Nat.add_zero]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h8, h10]
  | i + 1, c, eq, S, h8, h10 => by
    refine Reach.trans (b := .run (.aE fd false) (Function.update (Function.update S 8 (List.replicate i true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · refine (aE_run wk fd i (c + 1) false _ (by simp [Function.update_apply]) (by simp)).trans (Reach.of_eq ?_)
      simp only [Bool.false_and, decide_eq_true_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.and_false]
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + i = c + (i + 1) by omega]

theorem aM_run (wk fd eq : Bool) : ∀ (c d : ℕ) (S : Fin 14 → List Bool),
    S 10 = List.replicate c true → S 8 = List.replicate d true →
    Reach wk (.run (.aM fd eq) S) (.run (.bS fd eq)
      (Function.update (Function.update S 10 []) 8 (List.replicate (c + d) true)))
  | 0, d, S, h10, h8 => by
    apply Reach.single
    simp only [step, popS, spec, h10, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h8, h10]
  | c + 1, d, S, h10, h8 => by
    refine Reach.trans (b := .run (.aM fd eq) (Function.update (Function.update S 10 (List.replicate c true))
      8 (List.replicate (d + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h10, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h8, List.replicate_succ]
    · refine (aM_run wk fd eq c (d + 1) _ (by simp [Function.update_apply]) (by simp)).trans (Reach.of_eq ?_)
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + (d + 1) = c + 1 + d by omega]

theorem aT_run (wk fd : Bool) (r : List Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → S 8 = List.replicate i true → S 10 = List.replicate c true →
    Reach wk (.run (.aT fd eq) S) (.run (.aM fd (eq && decide (a + 1 = i)))
      (Function.update (Function.update (Function.update (Function.update S 0 r) 8 []) 10
        (List.replicate (c + i) true)) 11 (false :: List.replicate a true ++ S 11)))
  | 0, 0, c, eq, S, h0, h8, h10 => by
    refine Reach.trans (b := .run (.aR fd false) S) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    refine Reach.trans (b := .run (.aE fd false) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aE_run wk fd 0 c false _ (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h10])).trans
      (Reach.of_eq ?_)
    simp only [Bool.false_and, Bool.and_false, zero_add, Nat.add_zero, decide_true]
    congr 1
    · cases eq <;> simp
    · funext j; fin_cases j <;> simp [Function.update_apply, h8]
  | 0, k + 1, c, eq, S, h0, h8, h10 => by
    refine Reach.trans (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    refine Reach.trans (b := .run (.aE fd eq) (Function.update (Function.update (Function.update
      (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, Function.update_apply, h0, List.replicate_zero, List.nil_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aE_run wk fd k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + k = c + (k + 1) by omega]
  | a + 1, 0, c, eq, S, h0, h8, h10 => by
    refine Reach.trans (b := .run (.aR fd false) S) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    refine Reach.trans (b := .run (.aT fd false) (Function.update (Function.update S 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aT_run wk fd r a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
      (by simp [Function.update_apply, h10])).trans (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, h8, List.replicate_succ']
  | a + 1, k + 1, c, eq, S, h0, h8, h10 => by
    refine Reach.trans (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    refine Reach.trans (b := .run (.aT fd eq) (Function.update (Function.update (Function.update
      (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, Function.update_apply, h0, List.replicate_succ, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aT_run wk fd r a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
    congr 1
    · simp
    · funext j; fin_cases j <;> simp [Function.update_apply, List.replicate_succ', show c + 1 + k = c + (k + 1) by omega]

/-- **One endpoint against `I`.** -/
theorem aPart (wk fd : Bool) (a i : ℕ) (r : List Bool) (S : Fin 14 → List Bool)
    (h0 : S 0 = ur a ++ r) (h8 : S 8 = List.replicate i true) (h10 : S 10 = []) :
    Reach wk (.run (.aS fd) S) (.run (.bS fd (decide (a = i)))
      (Function.update (Function.update S 0 r) 11 ((ur a).reverse ++ S 11))) := by
  rcases a with _ | a
  · refine Reach.trans (b := .run (.aE fd true) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, ur, List.replicate_zero, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aE_run wk fd i 0 true _ (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h10])).trans ?_
    refine (aM_run wk fd _ i 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    all_goals first
      | simp [eq_comm]; done
      | (funext j; fin_cases j <;> simp [Function.update_apply, h8, h10, ur])
  · refine Reach.trans (b := .run (.aT fd true) (Function.update (Function.update S 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h0, ur, List.replicate_succ, List.cons_append, List.append_assoc,
        List.singleton_append, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    refine (aT_run wk fd r a i 0 true _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
      (by simp [Function.update_apply, h10])).trans ?_
    refine (aM_run wk fd _ i 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
      (Reach.of_eq ?_)
    congr 1
    all_goals first
      | simp; done
      | (funext j; fin_cases j <;> simp [Function.update_apply, h8, h10, ur, rep_cons, List.replicate_succ])

end DFConv
