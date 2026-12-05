import Closure.DFConvBoundB

/-!
# O155 reader B, DFVS converter: the arc scan halts on ANY content of stack 0, with a step bound
(run 2026-12-04T2228Z)

`scanN`: from `aS fd` with an arbitrary list `l` on stack 0, `I = true^i`, `J = true^j`, `T` empty, the machine
reaches `ce fd'` (some `fd'`) with stack 0 empty, `E' = l.reverse ++ E'` and the counters restored, within
`(|l| + 1) (2i + 2j + 20)` steps. Malformed tails (the input ends inside a record) are covered.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem decomp : ∀ l : List Bool, (∃ a r, l = List.replicate a true ++ false :: r) ∨ (∃ a, l = List.replicate a true)
  | [] => Or.inr ⟨0, rfl⟩
  | false :: r => Or.inl ⟨0, r, rfl⟩
  | true :: l => match decomp l with
    | Or.inl ⟨a, r, h⟩ => Or.inl ⟨a + 1, r, by simp [h, List.replicate_succ]⟩
    | Or.inr ⟨a, h⟩ => Or.inr ⟨a + 1, by simp [h, List.replicate_succ]⟩

theorem aS_noneN (wk fd : Bool) (S : Fin 14 → List Bool) (h0 : S 0 = []) :
    RN wk (.run (.aS fd) S) (.run (.ce fd) S) 1 := by
  apply RN.single
  simp only [step, popS, spec, h0, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
  funext k; fin_cases k <;> simp [P0, Function.update_apply, h0]

theorem scanN (wk : Bool) (i j : ℕ) : ∀ (n : ℕ) (l : List Bool) (fd : Bool) (S : Fin 14 → List Bool),
    l.length ≤ n → S 0 = l → S 8 = List.replicate i true → S 9 = List.replicate j true → S 10 = [] →
    ∃ fd', RN wk (.run (.aS fd) S) (.run (.ce fd') (Function.update (Function.update S 0 [])
      11 (l.reverse ++ S 11))) ((l.length + 1) * (2 * i + 2 * j + 20)) := by
  intro n
  induction n with
  | zero =>
    intro l fd S hl h0 h8 h9 h10
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl0
    refine ⟨fd, ((aS_noneN wk fd S h0).trans (RN.of_eq ?_)).mono (by simp)⟩
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, h0]
  | succ n ih =>
    intro l fd S hl h0 h8 h9 h10
    rcases decomp l with ⟨a, r, rfl⟩ | ⟨a, rfl⟩
    · -- a complete first endpoint
      have hA := aPartN wk fd a i r S (by simp [h0, ur]) h8 h10
      set S1 := Function.update (Function.update S 0 r) 11 ((ur a).reverse ++ S 11) with hS1
      rcases decomp r with ⟨b, r', rfl⟩ | ⟨b, rfl⟩
      · have hB := bPartN wk fd (decide (a = i)) b j r' S1 (by simp [hS1, ur]) (by simp [hS1, h9])
          (by simp [hS1, h10])
        set S2 := Function.update (Function.update S1 0 r') 11 ((ur b).reverse ++ S1 11) with hS2
        obtain ⟨fd', hC⟩ := ih r' _ S2 (by simp at hl; omega) (by simp [hS2]) (by simp [hS2, hS1, h8])
          (by simp [hS2, hS1, h9]) (by simp [hS2, hS1, h10])
        refine ⟨fd', ((hA.trans (hB.trans hC)).trans (RN.of_eq ?_)).mono ?_⟩
        · congr 1; funext k; fin_cases k <;> simp [Function.update_apply, hS2, hS1, ur, rep_cons]
        · simp only [List.length_append, List.length_replicate, List.length_cons]
          nlinarith
      · rcases b with _ | b
        · refine ⟨fd, ((hA.trans ((bEmptyN wk fd _ j S1 (by simp [hS1]) (by simp [hS1, h9]) (by simp [hS1, h10])).trans
            (aS_noneN wk fd S1 (by simp [hS1])))).trans (RN.of_eq ?_)).mono ?_⟩
          · congr 1 <;> funext k <;> fin_cases k <;> simp [Function.update_apply, hS1, ur]
          · first | (simp only [List.length_append, List.length_replicate, List.length_cons, List.replicate_zero, List.length_nil]; nlinarith) | (simp; nlinarith) | simp
        · have hstep : step (spec wk) (.run (.bS fd (decide (a = i))) S1) = some (.run (.bT fd (decide (a = i)))
              (Function.update (Function.update S1 0 (List.replicate b true)) 11 (true :: S1 11))) := by
            simp only [step, popS, spec, hS1, Function.update_apply, List.replicate_succ, List.head?_cons,
              List.tail_cons]
            simp
            funext k; fin_cases k <;> simp [P, Function.update_apply]
          set S3 := Function.update (Function.update S1 0 (List.replicate b true)) 11 (true :: S1 11) with hS3
          have hT := bT_endN wk fd b j 0 (decide (a = i)) S3 (by simp [hS3]) (by simp [hS3, hS1, h9])
            (by simp [hS3, hS1, h10])
          refine ⟨fd, ((hA.trans ((RN.single hstep).trans (hT.trans
            ((bM_runN wk fd false (0 + j) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
            (aS_noneN wk _ _ (by simp [Function.update_apply])))))).trans (RN.of_eq ?_)).mono ?_⟩
          · congr 1
            · simp
            · funext k; fin_cases k <;> simp [Function.update_apply, hS3, hS1, h9, h10, ur, rep_cons,
                List.replicate_succ]
          · simp only [List.length_append, List.length_replicate, List.length_cons]
            nlinarith
    · rcases a with _ | a
      · refine ⟨fd, ((aS_noneN wk fd S (by simpa using h0)).trans (RN.of_eq ?_)).mono (by simp <;> omega)⟩
        congr 1; funext k; fin_cases k <;> simp [Function.update_apply, h0]
      · have hstep : step (spec wk) (.run (.aS fd) S) = some (.run (.aT fd true)
            (Function.update (Function.update S 0 (List.replicate a true)) 11 (true :: S 11))) := by
          simp only [step, popS, spec, h0, List.replicate_succ, List.head?_cons, List.tail_cons,
            Option.some.injEq, Cfg.run.injEq, true_and]
          funext k; fin_cases k <;> simp [P, Function.update_apply]
        set S3 := Function.update (Function.update S 0 (List.replicate a true)) 11 (true :: S 11) with hS3
        have hT := aT_endN wk fd a i 0 true S3 (by simp [hS3]) (by simp [hS3, h8]) (by simp [hS3, h10])
        refine ⟨fd, ((RN.single hstep).trans (hT.trans
          ((aM_runN wk fd false (0 + i) 0 _ (by simp [Function.update_apply]) (by simp [Function.update_apply])).trans
          ((bEmptyN wk fd false j _ (by simp [Function.update_apply]) (by simp [Function.update_apply, hS3, h9])
            (by simp [Function.update_apply])).trans
          (aS_noneN wk fd _ (by simp [Function.update_apply])))))).trans (RN.of_eq ?_) |>.mono ?_⟩
        · congr 1
          funext k; fin_cases k <;> simp [Function.update_apply, hS3, h8, h10, rep_cons, List.replicate_succ]
        · simp only [List.length_replicate]
          nlinarith

end DFConv

#print axioms DFConv.scanN
