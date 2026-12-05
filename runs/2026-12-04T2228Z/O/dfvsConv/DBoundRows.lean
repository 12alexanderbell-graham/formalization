import Closure.DFConvBoundCell

/-!
# O155 reader B, DFVS converter: the table phase halts on ANY content of stack 0, with a step bound
(run 2026-12-04T2228Z)

`rowLoopN`: from `rowS` with `Rr = true^R`, `Cn = true^n`, `I = true^i`, any list `l` on stack 0 and the other work
stacks empty, the machine reaches `fin` within `R (n + 1) (|l| + 2) (2 (i + R) + 2 n + 24) + 4 R (n + 2) + 1` steps (some table
bits of length `R n` pushed on `O`).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem ce_runN (wk fd : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 11 = l →
    RN wk (.run (.ce fd) S) (.run .colS (Function.update (Function.update (Function.update
      (Function.update S 11 []) 0 (l.reverse ++ S 0)) 12 (fd :: S 12)) 9 (true :: S 9))) (l.length + 1)
  | [], S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P2, Function.update_apply, h]
  | b :: l, S, h => by
    refine RN.step (b := .run (.ce fd) (Function.update (Function.update S 11 l) 0 (b :: S 0))) ?_
      ((ce_runN wk fd l _ (by simp [Function.update_apply])).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem cellN (wk : Bool) (l : List Bool) (i j : ℕ) (c7 : List Bool) (S : Fin 14 → List Bool)
    (h7 : S 7 = true :: c7) (h0 : S 0 = l) (h8 : S 8 = List.replicate i true)
    (h9 : S 9 = List.replicate j true) (h10 : S 10 = []) (h11 : S 11 = []) :
    ∃ b, RN wk (.run .colS S) (.run .colS (Function.update (Function.update (Function.update S 7 c7) 12
      (b :: S 12)) 9 (List.replicate (j + 1) true))) ((l.length + 2) * (2 * i + 2 * j + 22)) := by
  have hstep : step (spec wk) (.run .colS S) = some (.run (.aS false) (Function.update S 7 c7)) := by
    simp only [step, popS, spec, h7, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P0]
  obtain ⟨fd', hs⟩ := scanN wk i j l.length l false (Function.update S 7 c7) le_rfl
    (by simp [Function.update_apply, h0]) (by simp [Function.update_apply, h8])
    (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])
  refine ⟨fd', RN.step hstep (hs.trans ((ce_runN wk fd' _ _ rfl).trans (RN.of_eq ?_))) ?_⟩
  · congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, h0, h9, h11, List.replicate_succ]
  · simp only [Function.update_apply, List.length_append, List.length_reverse, h11, List.length_nil]
    simp
    nlinarith

theorem colLoopN (wk : Bool) (l : List Bool) (i : ℕ) : ∀ (c j : ℕ) (S : Fin 14 → List Bool),
    S 7 = List.replicate c true → S 0 = l → S 8 = List.replicate i true →
    S 9 = List.replicate j true → S 10 = [] → S 11 = [] →
    ∃ bs : List Bool, bs.length = c ∧ RN wk (.run .colS S) (.run .colS (Function.update (Function.update
      (Function.update S 7 []) 12 (bs ++ S 12)) 9 (List.replicate (j + c) true)))
      (c * ((l.length + 2) * (2 * i + 2 * j + 2 * c + 22)))
  | 0, j, S, h7, h0, h8, h9, h10, h11 => by
    refine ⟨[], rfl, (RN.of_eq ?_).mono (by simp)⟩
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, h7, h9]
  | c + 1, j, S, h7, h0, h8, h9, h10, h11 => by
    obtain ⟨b, hc⟩ := cellN wk l i j (List.replicate c true) S (by simp [h7, List.replicate_succ]) h0 h8 h9 h10 h11
    obtain ⟨bs, hbs, hr⟩ := colLoopN wk l i c (j + 1) (Function.update (Function.update (Function.update S 7
      (List.replicate c true)) 12 (b :: S 12)) 9 (List.replicate (j + 1) true)) (by simp [Function.update_apply])
      (by simp [Function.update_apply, h0]) (by simp [Function.update_apply, h8]) (by simp [Function.update_apply])
      (by simp [Function.update_apply, h10]) (by simp [Function.update_apply, h11])
    refine ⟨bs ++ [b], by simp [hbs], ((hc.trans hr).trans (RN.of_eq ?_)).mono ?_⟩
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply, show j + 1 + c = j + (c + 1) by omega]
    · have h1 : (l.length + 2) * (2 * i + 2 * j + 22) ≤ (l.length + 2) * (2 * i + 2 * j + 2 * (c + 1) + 22) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (l.length + 2) * (2 * i + 2 * (j + 1) + 2 * c + 22) =
          (l.length + 2) * (2 * i + 2 * j + 2 * (c + 1) + 22) := by ring
      rw [h2]
      nlinarith

theorem jC_runN (wk : Bool) : ∀ (q : ℕ) (S : Fin 14 → List Bool), S 9 = List.replicate q true →
    RN wk (.run .jC S) (.run .rowS (Function.update (Function.update S 9 []) 8 (true :: S 8))) (q + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P, Function.update_apply, h]
  | q + 1, S, h => by
    refine RN.step (b := .run .jC (Function.update S 9 (List.replicate q true))) ?_
      ((jC_runN wk q _ (by simp)).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons, Option.some.injEq,
        Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P0]
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem cp1_runN (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 5 = l →
    RN wk (.run .cp1 S) (.run .cp2 (Function.update (Function.update S 5 []) 10 (l.reverse ++ S 10))) (l.length + 1)
  | [], S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h]
  | b :: l, S, h => by
    refine RN.step (b := .run .cp1 (Function.update (Function.update S 5 l) 10 (b :: S 10))) ?_
      ((cp1_runN wk l _ (by simp [Function.update_apply])).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem cp2_runN (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 10 = l →
    RN wk (.run .cp2 S) (.run .colS (Function.update (Function.update (Function.update S 10 []) 5
      (l.reverse ++ S 5)) 7 (l.reverse ++ S 7))) (l.length + 1)
  | [], S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h]
  | b :: l, S, h => by
    refine RN.step (b := .run .cp2 (Function.update (Function.update (Function.update S 10 l) 5 (b :: S 5))
      7 (b :: S 7))) ?_ ((cp2_runN wk l _ (by simp [Function.update_apply])).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P2, Function.update_apply]
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

theorem colS_endN (wk : Bool) (S : Fin 14 → List Bool) (h7 : S 7 = []) :
    RN wk (.run .colS S) (.run .jC S) 1 := by
  apply RN.single
  simp only [step, popS, spec, h7, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
  funext k; fin_cases k <;> simp [P0, Function.update_apply, h7]

/-- **One row, any stack 0.** -/
theorem rowN (wk : Bool) (l : List Bool) (n i : ℕ) (R : List Bool) (S : Fin 14 → List Bool)
    (h4 : S 4 = true :: R) (h5 : S 5 = List.replicate n true) (h7 : S 7 = []) (h0 : S 0 = l)
    (h8 : S 8 = List.replicate i true) (h9 : S 9 = []) (h10 : S 10 = []) (h11 : S 11 = []) :
    ∃ bs : List Bool, bs.length = n ∧ RN wk (.run .rowS S) (.run .rowS (Function.update (Function.update
      (Function.update S 4 R) 8 (List.replicate (i + 1) true)) 12 (bs ++ S 12)))
      (n * ((l.length + 2) * (2 * i + 2 * n + 22)) + 3 * n + 5) := by
  have hstep : step (spec wk) (.run .rowS S) = some (.run .cp1 (Function.update S 4 R)) := by
    simp only [step, popS, spec, h4, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; fin_cases k <;> simp [P0]
  set Sa := Function.update S 4 R with hSa
  set Sb := Function.update (Function.update Sa 5 []) 10 ((Sa 5).reverse ++ Sa 10) with hSb
  set Sc := Function.update (Function.update (Function.update Sb 10 []) 5 ((Sb 10).reverse ++ Sb 5)) 7
    ((Sb 10).reverse ++ Sb 7) with hSc
  have hc1 : RN wk (.run .cp1 Sa) (.run .cp2 Sb) ((Sa 5).length + 1) := cp1_runN wk (Sa 5) Sa rfl
  have hc2 : RN wk (.run .cp2 Sb) (.run .colS Sc) ((Sb 10).length + 1) := cp2_runN wk (Sb 10) Sb rfl
  obtain ⟨bs, hbs, hcol⟩ := colLoopN wk l i n 0 Sc (by simp [hSc, hSb, hSa, Function.update_apply, h5, h7, h10])
    (by simp [hSc, hSb, hSa, Function.update_apply, h0]) (by simp [hSc, hSb, hSa, Function.update_apply, h8])
    (by simp [hSc, hSb, hSa, Function.update_apply, h9])
    (by simp [hSc, hSb, hSa, Function.update_apply]) (by simp [hSc, hSb, hSa, Function.update_apply, h11])
  refine ⟨bs, hbs, RN.step hstep (hc1.trans (hc2.trans (hcol.trans ((colS_endN wk _ (by simp [Function.update_apply])).trans
    ((jC_runN wk (0 + n) _ (by simp [Function.update_apply])).trans (RN.of_eq ?_)))))) ?_⟩
  · congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, hSc, hSb, hSa, h5, h7, h8, h9, h10, List.replicate_succ]
  · simp [hSb, hSa, Function.update_apply, h5, h10]
    nlinarith

/-- The cost of one row at counter `i`. -/
def rowC (L n i : ℕ) : ℕ := n * ((L + 2) * (2 * i + 2 * n + 22)) + 3 * n + 5

theorem rowC_mono (L n : ℕ) {i i' : ℕ} (h : i ≤ i') : rowC L n i ≤ rowC L n i' := by
  unfold rowC
  have : (L + 2) * (2 * i + 2 * n + 22) ≤ (L + 2) * (2 * i' + 2 * n + 22) := Nat.mul_le_mul_left _ (by omega)
  have := Nat.mul_le_mul_left n this
  omega

/-- **The table, any stack 0.** -/
theorem rowLoopN (wk : Bool) (l : List Bool) (n : ℕ) : ∀ (R i : ℕ) (S : Fin 14 → List Bool),
    S 4 = List.replicate R true → S 5 = List.replicate n true → S 7 = [] → S 0 = l →
    S 8 = List.replicate i true → S 9 = [] → S 10 = [] → S 11 = [] →
    ∃ bs : List Bool, bs.length = R * n ∧ RN wk (.run .rowS S) (.run .fin (Function.update (Function.update (Function.update S 4 [])
      8 (List.replicate (i + R) true)) 12 (bs ++ S 12))) (R * rowC l.length n (i + R) + 1)
  | 0, i, S, h4, h5, h7, h0, h8, h9, h10, h11 => by
    refine ⟨[], by simp, (RN.single ?_).mono (by simp)⟩
    simp only [step, popS, spec, h4, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext k; fin_cases k <;> simp [P0, Function.update_apply, h4, h8]
  | R + 1, i, S, h4, h5, h7, h0, h8, h9, h10, h11 => by
    obtain ⟨bs, hbs, hr⟩ := rowN wk l n i (List.replicate R true) S (by simp [h4, List.replicate_succ]) h5 h7 h0 h8 h9
      h10 h11
    obtain ⟨bs', hbs', hr'⟩ := rowLoopN wk l n R (i + 1) (Function.update (Function.update (Function.update S 4
      (List.replicate R true)) 8 (List.replicate (i + 1) true)) 12 (bs ++ S 12)) (by simp [Function.update_apply])
      (by simp [Function.update_apply, h5]) (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h0])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, h9]) (by simp [Function.update_apply, h10])
      (by simp [Function.update_apply, h11])
    refine ⟨bs' ++ bs, by simp [hbs, hbs']; ring, ((hr.trans hr').trans (RN.of_eq ?_)).mono ?_⟩
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply, show i + 1 + R = i + (R + 1) by omega]
    · have e : i + 1 + R = i + (R + 1) := by omega
      rw [e]
      have := rowC_mono l.length n (show i ≤ i + (R + 1) by omega)
      unfold rowC at this ⊢
      nlinarith

end DFConv
