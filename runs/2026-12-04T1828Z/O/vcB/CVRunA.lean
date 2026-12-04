import Closure.VCBConvMachine

/-!
# O155 reader B, `reading_vc_gap` converter: the run on valid words, part A (generic loops, header, names)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

def Reach (c c' : Cfg (Fin 15) VQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 15) VQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 15) VQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 15) VQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

theorem Reach.of_eq {a b : Cfg (Fin 15) VQ} (h : a = b) : Reach a b := h ▸ Reach.refl a

macro "cv" : tactic => `(tactic| (
  apply VCBConv.Reach.single
  simp [step, popS, spec, P, P2, P0, nextDr, nxt]
  try (funext k; fin_cases k <;> simp [P, P2, P0])))

/-- OpenAI's `frame`. -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

/-! ## Generic loops -/

theorem upd_push (S : Fin 15 → List Bool) (src dst : Fin 15) (hsd : src ≠ dst) (b : Bool) (l : List Bool) :
    (fun k => P dst [b] k ++ Function.update S src l k) =
      Function.update (Function.update S src l) dst (b :: S dst) := by
  funext k
  by_cases hk : k = dst
  · subst hk; simp [P, Function.update_of_ne (Ne.symm hsd)]
  · simp [P, hk, Function.update_of_ne hk]

/-- A loop moving stack `src` onto stack `dst` (reversing it), then going to `q'`. -/
theorem mv {q q' : VQ} {src dst : Fin 15} (hsd : src ≠ dst) (hrd : spec.rd q = some src)
    (hs : ∀ b, spec.δ q (some b) = some (q, P dst [b])) (hn : spec.δ q none = some (q', P0)) :
    ∀ (l : List Bool) (S : Fin 15 → List Bool), S src = l →
      Reach (.run q S) (.run q' (Function.update (Function.update S src []) dst (l.reverse ++ S dst)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, hrd, h, List.head?_nil, hn, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k
    by_cases hk : k = dst
    · subst hk; simp [P0, Function.update_of_ne (Ne.symm hsd)]
    · by_cases hk' : k = src
      · subst hk'; simp [P0, hk, h]
      · simp [P0, hk, hk']
  | b :: l, S, h => by
    refine Reach.trans (b := .run q (Function.update (Function.update S src l) dst (b :: S dst))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, hrd, h, List.head?_cons, List.tail_cons, hs, Option.some.injEq, Cfg.run.injEq,
        true_and]
      exact upd_push S src dst hsd b l
    · refine (mv hsd hrd hs hn l _ (by simp [Function.update_of_ne hsd])).trans (Reach.of_eq ?_)
      congr 1
      funext k
      by_cases hk : k = dst
      · subst hk; simp
      · by_cases hk' : k = src
        · subst hk'; simp [hk]
        · simp [hk, hk']

/-- A loop emptying stack `src`, then going to `q'`. -/
theorem clr {q q' : VQ} {src : Fin 15} (hrd : spec.rd q = some src)
    (hs : ∀ b, spec.δ q (some b) = some (q, P0)) (hn : spec.δ q none = some (q', P0)) :
    ∀ (l : List Bool) (S : Fin 15 → List Bool), S src = l →
      Reach (.run q S) (.run q' (Function.update S src []))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, hrd, h, List.head?_nil, hn, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k
    by_cases hk : k = src
    · subst hk; simp [P0, h]
    · simp [P0, hk]
  | b :: l, S, h => by
    refine Reach.trans (b := .run q (Function.update S src l)) ?_ ?_
    · apply Reach.single
      simp only [step, popS, hrd, h, List.head?_cons, List.tail_cons, hs, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext k; simp [P0]
    · refine (clr hrd hs hn l _ (by simp)).trans (Reach.of_eq ?_)
      congr 1; funext k; by_cases hk : k = src
      · subst hk; simp
      · simp [hk]

/-- A loop copying stack `src` onto `d1` and `d2` (both reversed), then going to `q'`. -/
theorem mv2 {q q' : VQ} {src d1 d2 : Fin 15} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (hrd : spec.rd q = some src)
    (hs : ∀ b, spec.δ q (some b) = some (q, P2 d1 [b] d2 [b])) (hn : spec.δ q none = some (q', P0)) :
    ∀ (l : List Bool) (S : Fin 15 → List Bool), S src = l →
      Reach (.run q S) (.run q' (Function.update (Function.update (Function.update S src [])
        d1 (l.reverse ++ S d1)) d2 (l.reverse ++ S d2)))
  | [], S, h => by
    apply Reach.single
    simp only [step, popS, hrd, h, List.head?_nil, hn, Option.some.injEq, Cfg.run.injEq, true_and]
    funext k
    by_cases hk : k = d2
    · subst hk; simp [P0, Function.update_of_ne (Ne.symm h2)]
    · by_cases hk1 : k = d1
      · subst hk1; simp [P0, hk, Function.update_of_ne (Ne.symm h1)]
      · by_cases hk' : k = src
        · subst hk'; simp [P0, hk, hk1, h]
        · simp [P0, hk, hk1, hk']
  | b :: l, S, h => by
    refine Reach.trans (b := .run q (Function.update (Function.update (Function.update S src l)
      d1 (b :: S d1)) d2 (b :: S d2))) ?_ ?_
    · apply Reach.single
      simp only [step, popS, hrd, h, List.head?_cons, List.tail_cons, hs, Option.some.injEq, Cfg.run.injEq,
        true_and]
      funext k
      by_cases hk : k = d2
      · subst hk; simp [P2, h12.symm, Function.update_of_ne (Ne.symm h2)]
      · by_cases hk1 : k = d1
        · subst hk1; simp [P2, hk, Function.update_of_ne (Ne.symm h1)]
        · simp [P2, hk, hk1]
    · refine (mv2 h1 h2 h12 hrd hs hn l _ (by simp [Function.update_of_ne h1, Function.update_of_ne h2])).trans
        (Reach.of_eq ?_)
      congr 1
      funext k
      by_cases hk : k = d2
      · subst hk; simp
      · by_cases hk1 : k = d1
        · subst hk1; simp [hk]
        · by_cases hk' : k = src
          · subst hk'; simp [hk, hk1]
          · simp [hk, hk1, hk']

end VCBConv
