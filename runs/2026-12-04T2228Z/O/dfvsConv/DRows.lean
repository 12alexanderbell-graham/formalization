import Closure.DFConvCell

/-!
# O155 reader B, DFVS converter: the column and row loops (run 2026-12-04T2228Z)

`rowLoop`: from `rowS` with `R` rows to do (`Rr = true^R`), the column template `Cn = true^n`, `I = true^i` and the
other work stacks empty, the machine reaches `fin` with the rows `i, …, i+R-1` of the table pushed (reversed) on `O`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- Row `i` of the table, columns `j, …, j+c-1`. -/
def rowBits (as : List (ℕ × ℕ)) (i j c : ℕ) : List Bool := (List.range' j c).map fun j' => decide ((i, j') ∈ as)

theorem colLoop (wk : Bool) (as : List (ℕ × ℕ)) (i : ℕ) : ∀ (c j : ℕ) (S : Fin 14 → List Bool),
    S 7 = List.replicate c true → S 0 = arcsW as → S 8 = List.replicate i true →
    S 9 = List.replicate j true → S 10 = [] → S 11 = [] →
    Reach wk (.run .colS S) (.run .colS (Function.update (Function.update (Function.update S 7 []) 12
      ((rowBits as i j c).reverse ++ S 12)) 9 (List.replicate (j + c) true)))
  | 0, j, S, h7, h0, h8, h9, h10, h11 => by
    refine Reach.of_eq ?_
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, rowBits, h7, h9]
  | c + 1, j, S, h7, h0, h8, h9, h10, h11 => by
    refine (cell_run wk as i j (List.replicate c true) S (by simp [h7, List.replicate_succ]) h0 h8 h9 h10 h11).trans ?_
    refine (colLoop wk as i c (j + 1) _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h0])
      (by simp [Function.update_apply, h8]) (by simp [Function.update_apply])
      (by simp [Function.update_apply, h10]) (by simp [Function.update_apply, h11])).trans (Reach.of_eq ?_)
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, rowBits, List.range'_succ, show j + 1 + c = j + (c + 1) by omega]

theorem jC_run (wk : Bool) : ∀ (q : ℕ) (S : Fin 14 → List Bool), S 9 = List.replicate q true →
    Reach wk (.run .jC S) (.run .rowS (Function.update (Function.update S 9 []) 8 (true :: S 8)))
  | 0, S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P, Function.update_apply, h]
  | q + 1, S, h => by
    refine Reach.trans (b := .run .jC (Function.update S 9 (List.replicate q true))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons, Option.some.injEq,
        Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P0]
    · refine (jC_run wk q _ (by simp)).trans (Reach.of_eq ?_)
      congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem cp1_run (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 5 = l →
    Reach wk (.run .cp1 S) (.run .cp2 (Function.update (Function.update S 5 []) 10 (l.reverse ++ S 10)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h]
  | b :: l, S, h => by
    refine Reach.trans (b := .run .cp1 (Function.update (Function.update S 5 l) 10 (b :: S 10))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · refine (cp1_run wk l _ (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem cp2_run (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 10 = l →
    Reach wk (.run .cp2 S) (.run .colS (Function.update (Function.update (Function.update S 10 []) 5
      (l.reverse ++ S 5)) 7 (l.reverse ++ S 7)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h]
  | b :: l, S, h => by
    refine Reach.trans (b := .run .cp2 (Function.update (Function.update (Function.update S 10 l) 5 (b :: S 5))
      7 (b :: S 7))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P2, Function.update_apply]
    · refine (cp2_run wk l _ (by simp [Function.update_apply])).trans (Reach.of_eq ?_)
      congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem colS_end (wk : Bool) (S : Fin 14 → List Bool) (h7 : S 7 = []) :
    Reach wk (.run .colS S) (.run .jC S) := by
  apply Reach.single
  simp only [step, popS, spec, h7, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
  funext k; fin_cases k <;> simp [P0, Function.update_apply, h7]

/-- **One row.** -/
theorem row_run (wk : Bool) (as : List (ℕ × ℕ)) (n i : ℕ) (R : List Bool) (S : Fin 14 → List Bool)
    (h4 : S 4 = true :: R) (h5 : S 5 = List.replicate n true) (h7 : S 7 = []) (h0 : S 0 = arcsW as)
    (h8 : S 8 = List.replicate i true) (h9 : S 9 = []) (h10 : S 10 = []) (h11 : S 11 = []) :
    Reach wk (.run .rowS S) (.run .rowS (Function.update (Function.update (Function.update S 4 R) 8
      (List.replicate (i + 1) true)) 12 ((rowBits as i 0 n).reverse ++ S 12))) := by
  refine Reach.trans (b := .run .cp1 (Function.update S 4 R)) ?_ ?_
  · apply Reach.single
    simp only [step, popS, spec, h4, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0]
  refine (cp1_run wk _ _ rfl).trans ?_
  refine (cp2_run wk _ _ rfl).trans ?_
  refine (colLoop wk as i n 0 _ (by simp [Function.update_apply, h5, h7, h10]) (by simp [Function.update_apply, h0])
    (by simp [Function.update_apply, h8]) (by simp [Function.update_apply, h9])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h11])).trans ?_
  refine (colS_end wk _ (by simp [Function.update_apply])).trans ?_
  refine (jC_run wk (0 + n) _ (by simp)).trans (Reach.of_eq ?_)
  congr 1
  funext k; fin_cases k <;> simp [Function.update_apply, h5, h7, h8, h9, h10, List.replicate_succ]

/-- The table rows `i, …, i+R-1`. -/
def tableBits (as : List (ℕ × ℕ)) (n i R : ℕ) : List Bool := (List.range' i R).flatMap fun i' => rowBits as i' 0 n

theorem rowLoop (wk : Bool) (as : List (ℕ × ℕ)) (n : ℕ) : ∀ (R i : ℕ) (S : Fin 14 → List Bool),
    S 4 = List.replicate R true → S 5 = List.replicate n true → S 7 = [] → S 0 = arcsW as →
    S 8 = List.replicate i true → S 9 = [] → S 10 = [] → S 11 = [] →
    Reach wk (.run .rowS S) (.run .fin (Function.update (Function.update (Function.update S 4 [])
      8 (List.replicate (i + R) true)) 12
      ((tableBits as n i R).reverse ++ S 12)))
  | 0, i, S, h4, h5, h7, h0, h8, h9, h10, h11 => by
    apply Reach.single
    simp only [step, popS, spec, h4, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h4, h8, tableBits]
  | R + 1, i, S, h4, h5, h7, h0, h8, h9, h10, h11 => by
    refine (row_run wk as n i (List.replicate R true) S (by simp [h4, List.replicate_succ]) h5 h7 h0 h8 h9 h10
      h11).trans ?_
    refine (rowLoop wk as n R (i + 1) _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h5])
      (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h0]) (by simp [Function.update_apply])
      (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])
      (by simp [Function.update_apply, h11])).trans (Reach.of_eq ?_)
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, tableBits, List.range'_succ,
      show i + 1 + R = i + (R + 1) by omega]

end DFConv

#print axioms DFConv.rowLoop
