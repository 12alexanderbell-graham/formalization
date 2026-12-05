import Closure.DFConvBoundEnd

/-!
# O155 reader B, DFVS converter: binary by halving, with step bounds (run 2026-12-04T2228Z)

Bounded copies of `runs/2026-12-04T2028Z/O/dfvsConv/DHalve.lean`: a pass costs `y + 1` steps, moving `Nh` back
`q + 1`, the whole halving of `true^x` at most `6 x + 12`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

/-- A first step, then the rest. -/
theorem RN.trans' {wk : Bool} {a b c : Cfg (Fin 14) DQ} {n : ℕ} (h1 : RN wk a b 1) (h2 : RN wk b c n) :
    RN wk a c (n + 1) := (h1.trans h2).mono (by omega)

theorem RN.trans_eq {wk : Bool} {a b c : Cfg (Fin 14) DQ} {n : ℕ} (h : RN wk a b n) (e : b = c) : RN wk a c n :=
  e ▸ h

/-- One halving pass (`h0`: parity even so far; `h1`: odd so far). -/
theorem pass_runN (wk : Bool) (p : Ph) : ∀ (y q : ℕ) (odd : Bool) (S : Fin 14 → List Bool),
    S (src p) = List.replicate y true → S 2 = List.replicate q true →
    RN wk (.run (if odd then .h1 p else .h0 p) S) (.run (.hm p)
      (Function.update (Function.update (Function.update S (src p) []) 2
        (List.replicate (q + (y + odd.toNat) / 2) true))
        12 ([decide ((y + odd.toNat) % 2 = 1), decide ((y + odd.toNat) % 2 = 1)] ++ S 12))) (y + 1)
  | 0, q, odd, S, hs, h2 => by
    apply RN.single
    cases odd <;>
    · simp only [step, popS, spec, hs, List.replicate_zero, List.head?_nil, if_true, if_false,
        Bool.false_eq_true, Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      by_cases hj : j = 12
      · subst hj; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, src_ne_twelve p]
      · by_cases hj2 : j = 2
        · subst hj2; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, src_ne_two p, h2]
        · by_cases hj3 : j = src p
          · subst hj3; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hs]
          · simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hj, hj2, hj3]
  | y + 1, q, odd, S, hs, h2 => by
    cases odd with
    | false =>
      refine RN.trans' (b := .run (.h1 p) (Function.update S (src p) (List.replicate y true))) ?_ ?_
      · apply RN.single
        simp only [step, popS, spec, hs, List.replicate_succ, List.head?_cons, List.tail_cons,
          Bool.false_eq_true, if_false, Option.some.injEq, Cfg.run.injEq, true_and]
        funext j; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P0]
      · have := pass_runN wk p y q true (Function.update S (src p) (List.replicate y true)) (by simp)
          (by rw [Function.update_of_ne (src_ne_two p).symm, h2])
        simp only [if_true] at this
        refine this.trans_eq ?_
        congr 1
        funext j
        simp only [Function.update_apply]
        split_ifs <;> simp_all [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Bool.toNat] <;> omega
    | true =>
      refine RN.trans' (b := .run (.h0 p) (Function.update (Function.update S (src p) (List.replicate y true))
        2 (List.replicate (q + 1) true))) ?_ ?_
      · apply RN.single
        simp only [step, popS, spec, hs, List.replicate_succ, List.head?_cons, List.tail_cons,
          if_true, Option.some.injEq, Cfg.run.injEq, true_and]
        funext j
        by_cases hj2 : j = 2
        · subst hj2; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, src_ne_two p, h2, List.replicate_succ]
        · simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hj2]
      · have := pass_runN wk p y (q + 1) false (Function.update (Function.update S (src p) (List.replicate y true))
          2 (List.replicate (q + 1) true))
          (by rw [Function.update_of_ne (src_ne_two p), Function.update_self])
          (by rw [Function.update_self])
        simp only [Bool.false_eq_true, if_false] at this
        refine this.trans_eq ?_
        congr 1
        funext j
        simp only [Function.update_apply]
        split_ifs <;> simp_all [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Bool.toNat] <;> omega

/-- Moving `Nh` back onto the source stack. -/
theorem hm_runN (wk : Bool) (p : Ph) : ∀ (q : ℕ) (S : Fin 14 → List Bool), S 2 = List.replicate q true →
    RN wk (.run (.hm p) S) (.run (.hS p)
      (Function.update (Function.update S 2 []) (src p) (List.replicate q true ++ S (src p)))) (q + 1)
  | 0, S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
      true_and]
    funext j
    by_cases hj : j = src p
    · subst hj; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P0, Function.update_apply, src_ne_two p]
    · by_cases hj2 : j = 2
      · subst hj2; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P0, h]
      · simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P0, Function.update_apply, hj, hj2]
  | q + 1, S, h => by
    refine RN.trans' (b := .run (.hm p) (Function.update (Function.update S 2 (List.replicate q true)) (src p)
      (true :: S (src p)))) ?_ ?_
    · apply RN.single
      simp only [step, popS, spec, h, List.replicate_succ, List.head?_cons, List.tail_cons,
        Option.some.injEq, Cfg.run.injEq, true_and]
      funext j
      by_cases hj : j = src p
      · subst hj; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, src_ne_two p]
      · simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hj]
    · refine (hm_runN wk p q _ (by simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Function.update_apply, src_ne_two p])).trans_eq ?_
      congr 1
      funext j
      simp only [Function.update_apply]
      split_ifs <;> simp_all [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, List.replicate_succ']

/-- **Binary by halving.** -/
theorem halve_runN (wk : Bool) (p : Ph) : ∀ (x : ℕ) (S : Fin 14 → List Bool),
    S (src p) = List.replicate x true → S 2 = [] →
    RN wk (.run (.hS p) S) (.run (after p)
      (Function.update (Function.update S (src p) []) 12 ((encN x).reverse ++ S 12))) (6 * x + 12) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro S hs h2
    rcases x with _ | x
    · refine (RN.single ?_).mono (by omega)
      simp only [step, popS, spec, hs, List.replicate_zero, List.head?_nil, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext j
      by_cases hj : j = 12
      · subst hj; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, src_ne_twelve p, encN]
      · by_cases hj3 : j = src p
        · subst hj3; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hs, hj]
        · simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P, Function.update_apply, hj, hj3]
    · -- first step: pop one, then a pass in state `h1`, then `hm`, then recursion on `(x+1)/2`
      have h1 : RN wk (.run (.hS p) S) (.run (.h1 p) (Function.update S (src p) (List.replicate x true))) 1 := by
        apply RN.single
        simp only [step, popS, spec, hs, List.replicate_succ, List.head?_cons, List.tail_cons,
          Option.some.injEq, Cfg.run.injEq, true_and]
        funext j; simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, P0]
      have h2' := pass_runN wk p x 0 true (Function.update S (src p) (List.replicate x true)) (by simp)
        (by rw [Function.update_of_ne (src_ne_two p).symm, h2]; rfl)
      simp only [if_true] at h2'
      set b := decide ((x + (true).toNat) % 2 = 1)
      set S1 := Function.update (Function.update (Function.update (Function.update S (src p)
        (List.replicate x true)) (src p) []) 2 (List.replicate (0 + (x + (true).toNat) / 2) true)) 12
        ([b, b] ++ Function.update S (src p) (List.replicate x true) 12) with hS1
      have h3 := hm_runN wk p ((x + (true).toNat) / 2) S1 (by simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, hS1, Function.update_apply])
      have hlt : (x + 1) / 2 < x + 1 := by omega
      have h4 := ih ((x + 1) / 2) hlt
        (Function.update (Function.update S1 2 []) (src p)
          (List.replicate ((x + (true).toNat) / 2) true ++ S1 (src p)))
        (by simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, hS1, Function.update_apply, src_ne_two p, src_ne_twelve p, Bool.toNat])
        (by simp [src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Function.update_apply, (src_ne_two p).symm])
      refine RN.mono (h1.trans (h2'.trans (h3.trans (h4.trans_eq ?_)))) ?_
      swap
      · simp only [Bool.toNat_true]; omega
      congr 1
      rw [encN_succ (x + 1) (by omega)]
      funext j
      by_cases hj12 : j = 12
      · subst hj12; simp [hS1, b, Function.update_apply, src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Bool.toNat]
      · by_cases hjs : j = src p
        · subst hjs; simp [hS1, Function.update_apply, src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, Bool.toNat]
        · by_cases hj2 : j = 2
          · subst hj2; simp [hS1, Function.update_apply, src_ne_twelve p, (src_ne_twelve p).symm, src_ne_two p, (src_ne_two p).symm, h2]
          · simp [hS1, Function.update_apply, hj12, hjs, hj2]

end DFConv

#print axioms DFConv.halve_runN
