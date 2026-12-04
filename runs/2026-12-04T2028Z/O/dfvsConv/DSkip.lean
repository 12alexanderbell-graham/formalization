import Closure.DFConvHalve

/-!
# O155 reader B, DFVS converter: skipping the names and the frame of `m`
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- A unary record `true^a false`. -/
def ur (a : ℕ) : List Bool := List.replicate a true ++ [false]

theorem skR_run (wk : Bool) : ∀ (a : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate a true ++ false :: r → Reach wk (.run .skR S) (.run .skS (Function.update S 0 r))
  | 0, r, S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | a + 1, r, S, h => by
    refine Reach.trans (b := .run .skR (Function.update S 0 (List.replicate a true ++ false :: r))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · refine (skR_run wk a r _ (by simp)).trans (Reach.of_eq ?_)
      simp

/-- Skipping `|rs|` unary records (the names). -/
theorem skS_run (wk : Bool) : ∀ (rs : List ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 6 = List.replicate rs.length true → S 0 = rs.flatMap ur ++ r →
    Reach wk (.run .skS S) (.run .mS (Function.update (Function.update S 6 []) 0 r))
  | [], r, S, h6, h0 => by
    apply Reach.single
    simp only [step, popS, spec, h6, List.length_nil, List.replicate_zero, List.head?_nil,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j
    by_cases hj : j = 0
    · subst hj; simp [P0, h0]
    · by_cases hj6 : j = 6
      · subst hj6; simp [P0]
      · simp [P0, Function.update_apply, hj, hj6]
  | a :: rs, r, S, h6, h0 => by
    refine Reach.trans (b := .run .skR (Function.update S 6 (List.replicate rs.length true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h6, List.length_cons, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · refine (skR_run wk a (rs.flatMap ur ++ r) _ (by simp [h0, ur])).trans ?_
      refine (skS_run wk rs r _ (by simp) (by simp)).trans (Reach.of_eq ?_)
      congr 1
      funext j
      simp only [Function.update_apply]
      split_ifs <;> simp_all

theorem mS_run (wk : Bool) : ∀ (m : ℕ) (r : List Bool) (S : Fin 14 → List Bool),
    S 0 = List.replicate m true ++ false :: r → Reach wk (.run .mS S) (.run .rowS (Function.update S 0 r))
  | 0, r, S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.replicate_zero, List.nil_append, List.head?_cons, List.tail_cons,
      Option.some.injEq, Cfg.run.injEq, true_and]
    funext j; simp [P0]
  | m + 1, r, S, h => by
    refine Reach.trans (b := .run .mS (Function.update S 0 (List.replicate m true ++ false :: r))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j; simp [P0]
    · refine (mS_run wk m r _ (by simp)).trans (Reach.of_eq ?_)
      simp

end DFConv

#print axioms DFConv.skS_run
#print axioms DFConv.mS_run
