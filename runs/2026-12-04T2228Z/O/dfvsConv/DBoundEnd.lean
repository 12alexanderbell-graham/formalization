import Closure.DFConvBoundRows

/-!
# O155 reader B, DFVS converter: every run that reaches the drain ends, with a bound (run 2026-12-04T2228Z)

`Ends wk c B`: from `c` the machine halts within `B` steps with every stack but 13 empty. `finishN`: from `dr 0` with
every stack of length at most `M` and stack 13 empty, `Ends` within `13 (M + 1) + 1` steps.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

def Ends (wk : Bool) (c : Cfg (Fin 14) DQ) (B : ℕ) : Prop :=
  ∃ S', RN wk c (.done S') B ∧ ∀ k : Fin 14, k ≠ 13 → S' k = []

theorem Ends.of_RN {wk : Bool} {c c' : Cfg (Fin 14) DQ} {m B : ℕ} (h : RN wk c c' m) (h' : Ends wk c' B) :
    Ends wk c (m + B) := by
  obtain ⟨S', hr, hS⟩ := h'; exact ⟨S', h.trans hr, hS⟩

theorem Ends.mono {wk : Bool} {c : Cfg (Fin 14) DQ} {B B' : ℕ} (h : Ends wk c B) (hB : B ≤ B') : Ends wk c B' := by
  obtain ⟨S', hr, hS⟩ := h; exact ⟨S', hr.mono hB, hS⟩

theorem dr_runN (wk : Bool) (j : Fin 12) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S ⟨j.val, by omega⟩ = l →
    RN wk (.run (.dr j) S) (.run (nextDr j) (Function.update S ⟨j.val, by omega⟩ [])) (l.length + 1)
  | [], S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k; simp [P0, Function.update_apply]
  | b :: l, S, h => by
    refine RN.step (b := .run (.dr j) (Function.update S ⟨j.val, by omega⟩ l)) ?_
      ((dr_runN wk j l _ (by simp)).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; simp [P0]
    · simp

theorem drain_auxN (wk : Bool) (M : ℕ) : ∀ (n j : ℕ) (hj : j + n = 11) (S : Fin 14 → List Bool),
    (∀ k, (S k).length ≤ M) →
    RN wk (.run (.dr ⟨j, by omega⟩) S) (.run .fl (fun k => if j ≤ k.val ∧ k.val < 12 then [] else S k))
      ((n + 1) * (M + 1))
  | 0, j, hj, S, hM => by
    refine ((dr_runN wk ⟨j, by omega⟩ _ S rfl).trans (RN.of_eq ?_)).mono (by have := hM ⟨j, by omega⟩; simp; omega)
    have : nextDr ⟨j, by omega⟩ = .fl := by simp [nextDr, show ¬ j + 1 < 12 by omega]
    rw [this]
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro h; exfalso; omega
    · rw [Function.update_of_ne hk]
      have : ¬ (j ≤ k.val ∧ k.val < 12) := by
        intro ⟨h1, h2⟩; exact hk (Fin.ext (by simp; omega))
      simp [this]
  | n + 1, j, hj, S, hM => by
    have hnx : nextDr ⟨j, by omega⟩ = .dr ⟨j + 1, by omega⟩ := by simp [nextDr, show j + 1 < 12 by omega]
    have h1 := dr_runN wk ⟨j, by omega⟩ _ S rfl
    rw [hnx] at h1
    have h2 := drain_auxN wk M n (j + 1) (by omega) (Function.update S ⟨j, by omega⟩ [])
      (fun k => by by_cases hk : k = ⟨j, by omega⟩ <;> simp [Function.update_apply, hk, hM k])
    refine ((h1.trans h2).trans (RN.of_eq ?_)).mono (by have := hM ⟨j, by omega⟩; simp at this ⊢; nlinarith)
    congr 1
    funext k
    by_cases hk : k = ⟨j, by omega⟩
    · subst hk; simp; intro h; exfalso; omega
    · rw [Function.update_of_ne hk]
      have : (j + 1 ≤ k.val ∧ k.val < 12) ↔ (j ≤ k.val ∧ k.val < 12) := by
        constructor
        · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · intro ⟨h1, h2⟩; refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge j k.val with h | h
          · omega
          · exact absurd (Fin.ext (by simp; omega)) hk
      simp only [this]

theorem fl_runN (wk : Bool) : ∀ (l : List Bool) (S : Fin 14 → List Bool), S 12 = l →
    RN wk (.run .fl S) (.done (Function.update (Function.update S 12 []) 13 (l.reverse ++ S 13))) (l.length + 1)
  | [], S, h => by
    apply RN.single
    simp only [step, popS, spec, h, List.head?_nil, Option.some.injEq]
    congr 1
    funext k; fin_cases k <;> simp [Function.update_apply, h]
  | b :: l, S, h => by
    refine RN.step (b := .run .fl (Function.update (Function.update S 12 l) 13 (b :: S 13))) ?_
      ((fl_runN wk l _ (by simp [Function.update_apply])).trans (RN.of_eq ?_)) (by simp)
    · simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq, true_and]
      funext k; fin_cases k <;> simp [P, Function.update_apply]
    · congr 1
      funext k; fin_cases k <;> simp [Function.update_apply]

/-- **From the drain, the run ends.** -/
theorem finishN (wk : Bool) (M : ℕ) (S : Fin 14 → List Bool) (hM : ∀ k, (S k).length ≤ M) (h13 : S 13 = []) :
    Ends wk (.run (.dr 0) S) (13 * (M + 1) + 1) := by
  have h1 := drain_auxN wk M 11 0 rfl S hM
  have h2 := fl_runN wk _ (fun k : Fin 14 => if 0 ≤ k.val ∧ k.val < 12 then [] else S k) rfl
  refine ⟨_, (h1.trans h2).mono ?_, ?_⟩
  · have := hM 12; simp at this ⊢; omega
  · intro k hk
    by_cases h12 : k = 12
    · subst h12; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne h12]
      have : k.val < 12 := by
        have := k.isLt
        have h13' : k.val ≠ 13 := fun e => hk (Fin.ext e)
        have h12' : k.val ≠ 12 := fun e => h12 (Fin.ext e)
        omega
      simp [this]

end DFConv
