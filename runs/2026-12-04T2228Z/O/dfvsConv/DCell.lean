import Closure.DFConvCellB

/-!
# O155 reader B, DFVS converter: one cell of the table (run 2026-12-04T2228Z)

`cell_run`: from `colS` with a column to do (`Cc = true :: _`), the arc records `arcsW as` on stack 0, `I = true^i`,
`J = true^j`, `T`, `E'` empty, the machine returns to `colS` with one column consumed, the bit
`decide ((i, j) ∈ as)` pushed on `O` (stack 12), `J = true^(j+1)`, everything else as before.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- The arc records as left on the input stack. -/
def arcsW (as : List (ℕ × ℕ)) : List Bool := as.flatMap fun e => ur e.1 ++ ur e.2

theorem recPart (wk fd : Bool) (a b i j : ℕ) (r : List Bool) (S : Fin 14 → List Bool)
    (h0 : S 0 = ur a ++ ur b ++ r) (h8 : S 8 = List.replicate i true) (h9 : S 9 = List.replicate j true)
    (h10 : S 10 = []) :
    Reach wk (.run (.aS fd) S) (.run (.aS (fd || (decide (a = i) && decide (b = j))))
      (Function.update (Function.update S 0 r) 11 ((ur a ++ ur b).reverse ++ S 11))) := by
  refine (aPart wk fd a i (ur b ++ r) S (by simp [h0]) h8 h10).trans ?_
  refine (bPart wk fd (decide (a = i)) b j r _ (by simp [Function.update_apply])
    (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans (Reach.of_eq ?_)
  congr 1
  funext k; fin_cases k <;> simp [Function.update_apply]

theorem arcLoop (wk : Bool) (i j : ℕ) : ∀ (as : List (ℕ × ℕ)) (fd : Bool) (S : Fin 14 → List Bool),
    S 0 = arcsW as → S 8 = List.replicate i true → S 9 = List.replicate j true → S 10 = [] →
    Reach wk (.run (.aS fd) S) (.run (.ce (fd || decide ((i, j) ∈ as)))
      (Function.update (Function.update S 0 []) 11 ((arcsW as).reverse ++ S 11)))
  | [], fd, S, h0, h8, h9, h10 => by
    apply Reach.single
    simp only [arcsW, List.flatMap_nil] at h0
    simp only [step, popS, spec, h0, List.head?_nil, Option.some.injEq, Cfg.run.injEq, List.not_mem_nil,
      decide_false, Bool.or_false, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h0, arcsW]
  | e :: as, fd, S, h0, h8, h9, h10 => by
    refine (recPart wk fd e.1 e.2 i j (arcsW as) S (by simp [h0, arcsW]) h8 h9 h10).trans ?_
    refine (arcLoop wk i j as _ _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h8])
      (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans (Reach.of_eq ?_)
    congr 1
    · congr 1
      rcases e with ⟨a, b⟩
      by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, Bool.or_assoc, eq_comm, Prod.ext_iff]
    · funext k; fin_cases k <;> simp [Function.update_apply, arcsW, h0]

theorem ce_run (wk fd : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 11 = l →
    Reach wk (.run (.ce fd) S) (.run .colS (Function.update (Function.update (Function.update
      (Function.update S 11 []) 0 (l.reverse ++ S 0)) 12 (fd :: S 12)) 9 (true :: S 9)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P2, Function.update_apply, h]
  | b :: l, S, h => by
    refine Reach.trans (b := .run (.ce fd) (Function.update (Function.update S 11 l) 0 (b :: S 0))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · refine (ce_run wk fd l _ (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

/-- **One cell.** -/
theorem cell_run (wk : Bool) (as : List (ℕ × ℕ)) (i j : ℕ) (c7 : List Bool) (S : Fin 14 → List Bool)
    (h7 : S 7 = true :: c7) (h0 : S 0 = arcsW as) (h8 : S 8 = List.replicate i true)
    (h9 : S 9 = List.replicate j true) (h10 : S 10 = []) (h11 : S 11 = []) :
    Reach wk (.run .colS S) (.run .colS (Function.update (Function.update (Function.update S 7 c7) 12
      (decide ((i, j) ∈ as) :: S 12)) 9 (List.replicate (j + 1) true))) := by
  refine Reach.trans (b := .run (.aS false) (Function.update S 7 c7)) ?_ ?_
  · apply Reach.single
    simp only [step, popS, spec, h7, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P0]
  refine (arcLoop wk i j as false _ (by simp [Function.update_apply, h0]) (by simp [Function.update_apply, h8])
    (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])).trans ?_
  refine (ce_run wk _ _ _ rfl).trans (Reach.of_eq ?_)
  congr 1
  funext k; fin_cases k <;> simp [Function.update_apply, h0, h9, h11, List.replicate_succ]

end DFConv

#print axioms DFConv.cell_run
