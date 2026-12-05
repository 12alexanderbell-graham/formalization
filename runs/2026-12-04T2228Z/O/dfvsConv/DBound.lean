import Closure.DFConvValid

/-!
# O155 reader B, DFVS converter: runs with step bounds (run 2026-12-04T2228Z)

`RN wk c c' n`: `c` reaches `c'` in at most `n` steps. Bounded versions of the counter loops of `DCellA.lean`, and the
"input ends inside a record" cases, toward halting on every word (NOTES item 4, compositional route).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

def RN (wk : Bool) (c c' : Cfg (Fin 14) DQ) (n : ℕ) : Prop := ∃ t ≤ n, Runs (spec wk) c c' t

theorem RN.single {wk : Bool} {a b : Cfg (Fin 14) DQ} (h : step (spec wk) a = some b) : RN wk a b 1 :=
  ⟨1, le_rfl, Runs.single h⟩

theorem RN.trans {wk : Bool} {a b c : Cfg (Fin 14) DQ} {m n : ℕ} (h1 : RN wk a b m) (h2 : RN wk b c n) :
    RN wk a c (m + n) := by
  obtain ⟨t1, h1, r1⟩ := h1; obtain ⟨t2, h2, r2⟩ := h2; exact ⟨_, by omega, r1.trans r2⟩

theorem RN.mono {wk : Bool} {a b : Cfg (Fin 14) DQ} {m n : ℕ} (h : RN wk a b m) (hmn : m ≤ n) : RN wk a b n := by
  obtain ⟨t, ht, r⟩ := h; exact ⟨t, by omega, r⟩

theorem RN.of_eq {wk : Bool} {a b : Cfg (Fin 14) DQ} (h : a = b) : RN wk a b 0 := ⟨0, le_rfl, h ▸ Runs.refl _ _⟩

/-- One step, then the rest. -/
theorem RN.step {wk : Bool} {a b c : Cfg (Fin 14) DQ} {n m : ℕ} (h : step (spec wk) a = some b) (h2 : RN wk b c n)
    (hm : n + 1 ≤ m) : RN wk a c m :=
  ((RN.single h).trans h2).mono (by omega)

theorem aE_runN (wk fd : Bool) : ∀ (i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 8 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.aE fd eq) S) (.run (.aM fd (eq && decide (i = 0)))
      (Function.update (Function.update S 8 []) 10 (List.replicate (c + i) true))) (i + 1)
  | 0, c, eq, S, h8, h10 => by
    apply RN.single
    simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      decide_true, Bool.and_true, true_and, Nat.add_zero]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h8, h10]
  | i + 1, c, eq, S, h8, h10 => by
    refine RN.step (b := .run (.aE fd false) (Function.update (Function.update S 8 (List.replicate i true))
      10 (List.replicate (c + 1) true))) ?_
      ((aE_runN wk fd i (c + 1) false _ (by simp [Function.update_apply]) (by simp)).trans (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [Bool.false_and, decide_eq_true_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        decide_false, Bool.and_false]
      congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + 1 + i = c + (i + 1) by omega]

theorem aM_runN (wk fd eq : Bool) : ∀ (c d : ℕ) (S : Fin 14 → List Bool),
    S 10 = List.replicate c true → S 8 = List.replicate d true →
    RN wk (.run (.aM fd eq) S) (.run (.bS fd eq)
      (Function.update (Function.update S 10 []) 8 (List.replicate (c + d) true))) (c + 1)
  | 0, d, S, h10, h8 => by
    apply RN.single
    simp only [step, popS, spec, h10, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext j; fin_cases j <;> simp [P0, Function.update_apply, h8, h10]
  | c + 1, d, S, h10, h8 => by
    refine RN.step (b := .run (.aM fd eq) (Function.update (Function.update S 10 (List.replicate c true))
      8 (List.replicate (d + 1) true))) ?_
      ((aM_runN wk fd eq c (d + 1) _ (by simp [Function.update_apply]) (by simp)).trans (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h10, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h8, List.replicate_succ]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, show c + (d + 1) = c + 1 + d by omega]

theorem aT_runN (wk fd : Bool) (r : List Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → S 8 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.aT fd eq) S) (.run (.aM fd (eq && decide (a + 1 = i)))
      (Function.update (Function.update (Function.update (Function.update S 0 r) 8 []) 10
        (List.replicate (c + i) true)) 11 (false :: List.replicate a true ++ S 11))) (2 * a + i + 4)
  | 0, 0, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd false) S) ?_ (RN.step (b := .run (.aE fd false)
      (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_
      ((aE_runN wk fd 0 c false _ (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h10])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    · simp only [step, popS, spec, h0, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | (cases eq <;> simp); done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h8])
  | 0, k + 1, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.aE fd eq) (Function.update (Function.update
      (Function.update (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0 r) 11
      (false :: S 11))) ?_
      ((aE_runN wk fd k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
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
  | a + 1, 0, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd false) S) ?_ (RN.step (b := .run (.aT fd false) (Function.update
      (Function.update S 0 (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_
      ((aT_runN wk fd r a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
        (by simp [Function.update_apply, h10])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    · simp only [step, popS, spec, h0, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h8, rep_cons, List.replicate_succ])
  | a + 1, k + 1, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.aT fd eq) (Function.update (Function.update
      (Function.update (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_
      ((aT_runN wk fd r a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
        (by simp [Function.update_apply])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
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

/-- The input ends inside the first endpoint of a record. -/
theorem aT_endN (wk fd : Bool) : ∀ (a i c : ℕ) (eq : Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true → S 8 = List.replicate i true → S 10 = List.replicate c true →
    RN wk (.run (.aT fd eq) S) (.run (.aM fd false)
      (Function.update (Function.update (Function.update (Function.update S 0 []) 8 []) 10
        (List.replicate (c + i) true)) 11 (List.replicate a true ++ S 11))) (2 * a + i + 4)
  | 0, 0, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd false) S) ?_ (RN.step (b := .run (.aE fd false) S) ?_
      ((aE_runN wk fd 0 c false _ h8 h10).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    · simp only [step, popS, spec, h0, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h0]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h0, h8]
  | 0, k + 1, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.aE fd false) (Function.update
      (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true))) ?_
      ((aE_runN wk fd k (c + 1) false _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
        (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_zero, List.head?_nil,
        Option.some.injEq, Cfg.run.injEq, true_and]
      simp [h0]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h0]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h0, show c + 1 + k = c + (k + 1) by omega]
  | a + 1, 0, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd false) S) ?_ (RN.step (b := .run (.aT fd false) (Function.update
      (Function.update S 0 (List.replicate a true)) 11 (true :: S 11))) ?_
      ((aT_endN wk fd a 0 c false _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
        (by simp [Function.update_apply, h10])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j; fin_cases j <;> simp [P0, Function.update_apply, h8]
    · simp only [step, popS, spec, h0, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, h8, rep_cons, List.replicate_succ]
  | a + 1, k + 1, c, eq, S, h0, h8, h10 => by
    refine RN.step (b := .run (.aR fd eq) (Function.update (Function.update S 8 (List.replicate k true))
      10 (List.replicate (c + 1) true))) ?_ (RN.step (b := .run (.aT fd eq) (Function.update (Function.update
      (Function.update (Function.update S 8 (List.replicate k true)) 10 (List.replicate (c + 1) true)) 0
      (List.replicate a true)) 11 (true :: S 11))) ?_
      ((aT_endN wk fd a k (c + 1) eq _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
        (by simp [Function.update_apply])).trans (RN.of_eq ?_)) le_rfl) (by omega)
    · simp only [step, popS, spec, h8, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply, h10, List.replicate_succ]
    · simp only [step, popS, spec, Function.update_apply, h0, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      simp
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      funext j; fin_cases j <;> simp [Function.update_apply, rep_cons, List.replicate_succ,
        show c + 1 + k = c + (k + 1) by omega]

/-- **One endpoint against `I`, with a step bound.** -/
theorem aPartN (wk fd : Bool) (a i : ℕ) (r : List Bool) (S : Fin 14 → List Bool)
    (h0 : S 0 = ur a ++ r) (h8 : S 8 = List.replicate i true) (h10 : S 10 = []) :
    RN wk (.run (.aS fd) S) (.run (.bS fd (decide (a = i)))
      (Function.update (Function.update S 0 r) 11 ((ur a).reverse ++ S 11))) (2 * a + 2 * i + 6) := by
  rcases a with _ | a
  · refine RN.step (b := .run (.aE fd true) (Function.update (Function.update S 0 r) 11 (false :: S 11))) ?_
      (((aE_runN wk fd i 0 true _ (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h10])).trans
        (aM_runN wk fd _ (0 + i) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))).trans
        (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h0, ur, List.replicate_zero, List.nil_append, List.cons_append,
        List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp [eq_comm]; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h8, h10, ur])
  · refine RN.step (b := .run (.aT fd true) (Function.update (Function.update S 0
      (List.replicate a true ++ false :: r)) 11 (true :: S 11))) ?_
      (((aT_runN wk fd r a i 0 true _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
        (by simp [Function.update_apply, h10])).trans
        (aM_runN wk fd _ (0 + i) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))).trans
        (RN.of_eq ?_)) (by omega)
    · simp only [step, popS, spec, h0, ur, List.replicate_succ, List.cons_append, List.append_assoc,
        List.singleton_append, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; fin_cases j <;> simp [P, Function.update_apply]
    · congr 1
      all_goals first
        | simp; done
        | (funext j; fin_cases j <;> simp [Function.update_apply, h8, h10, ur, rep_cons, List.replicate_succ])

end DFConv
