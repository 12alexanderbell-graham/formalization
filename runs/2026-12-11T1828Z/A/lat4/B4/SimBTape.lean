import B4.SimBMachine

/-! # W2, part 2: a tape as two stacks, and one head move (run 2026-12-11T1828Z)

`Side g St`: the stack `St` is `wordBits l` for a list `l` of symbols that reads `g` (blank past its end).
`TRB f h Lt Rt`: the stacks represent the `ℤ`-indexed tape `f` with the head on cell `h`: `Lt` reads cells
`h - 1, h - 2, …`, `Rt` reads cells `h + 1, h + 2, …` (the head cell itself is kept in the control state).
`mv_runs`: one head move of tape `k` (after the head cell was overwritten) takes at most three stack steps. -/

namespace B4.SB

open ReaderLat4B StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def Side (g : ℕ → Sym) (St : List Bool) : Prop :=
  ∃ l : List Sym, St = wordBits l ∧ ∀ j, l.getD j .blank = g j

def TRB (f : ℤ → Sym) (h : ℤ) (Lt Rt : List Bool) : Prop :=
  Side (fun j => f (h - 1 - j)) Lt ∧ Side (fun j => f (h + 1 + j)) Rt

theorem wordBits_inj {a b : List Sym} (h : wordBits a = wordBits b) : a = b := by
  have := congrArg bitsWord h
  simpa [bitsWord_wordBits] using this

@[simp] theorem wordBits_nil : wordBits [] = [] := rfl

theorem wordBits_cons (c : Sym) (l : List Sym) : wordBits (c :: l) = symBits c ++ wordBits l := by
  simp [wordBits]

@[simp] theorem symBits_len (c : Sym) : (symBits c).length = 3 := by cases c <;> rfl

theorem symBits_eq (c : Sym) : ∃ a b d, symBits c = [a, b, d] ∧ sym3 a b d = c := by
  cases c <;> exact ⟨_, _, _, rfl, rfl⟩

theorem wordBits_tail_len (l : List Sym) : (wordBits l.tail).length ≤ (wordBits l).length := by
  cases l with
  | nil => simp
  | cons c l => simp [wordBits_cons]

theorem side_congr {g g' : ℕ → Sym} {St : List Bool} (h : Side g St) (e : ∀ j, g j = g' j) :
    Side g' St := by
  obtain ⟨l, hl, hg⟩ := h
  exact ⟨l, hl, fun j => (hg j).trans (e j)⟩

theorem side_nil : Side (fun _ => .blank) [] := ⟨[], rfl, fun j => by simp⟩

theorem side_push {g g' : ℕ → Sym} {B : List Bool} (v : Sym) (h : Side g B) (h0 : g' 0 = v)
    (hs : ∀ j, g' (j + 1) = g j) : Side g' (symBits v ++ B) := by
  obtain ⟨l, hl, hg⟩ := h
  refine ⟨v :: l, by rw [wordBits_cons, hl], fun j => ?_⟩
  cases j with
  | zero => simp [h0]
  | succ j => rw [hs, ← hg j]; simp

theorem side_pop {g : ℕ → Sym} {l : List Sym} (h : Side g (wordBits l)) :
    l.headD .blank = g 0 ∧ Side (fun j => g (j + 1)) (wordBits l.tail) := by
  obtain ⟨l', hl, hg⟩ := h
  obtain rfl := wordBits_inj hl
  refine ⟨?_, l.tail, rfl, fun j => ?_⟩
  · rw [← hg 0]; cases l <;> rfl
  · show l.tail.getD j .blank = g (j + 1)
    rw [← hg (j + 1)]; cases l <;> simp

variable (M : OracleTM)

theorem get_runs (k : Fin 3) (q : M.Q) (s : Fin 3 → Sym) (m : Fin 3 → Mv) (hm : m k ≠ .stay)
    (S : Stk → List Bool) (l : List Sym) (hS : S (src (m k) k) = wordBits l) :
    ∃ t ≤ 3, Runs (spec M) (.run (.mv k q s m .b0) S)
      (.run (nxt k q (Function.update s k (l.headD .blank)) m)
        (Function.update (Function.update S (src (m k) k) (wordBits l.tail)) (dst (m k) k)
          (symBits (s k) ++ S (dst (m k) k)))) t := by
  have hsd : dst (m k) k ≠ src (m k) k := by
    cases hmk : m k <;> simp [src, dst]
  have hrd : rd' M (.mv k q s m .b0) = some (src (m k) k) := by
    cases hmk : m k <;> simp [rd', src, hmk] at hm ⊢
  have hδn : δ' M (.mv k q s m .b0) none =
      some (nxt k q (Function.update s k .blank) m, dst (m k) k, symBits (s k)) := by
    cases hmk : m k <;> simp [δ', dst, hmk] at hm ⊢
  have hδs : ∀ a, δ' M (.mv k q s m .b0) (some a) =
      some (.mv k q s m (.b1 a), dst (m k) k, symBits (s k)) := by
    intro a
    cases hmk : m k <;> simp [δ', dst, hmk] at hm ⊢
  have hr1 : ∀ u : Buf, u ≠ .b0 → rd' M (.mv k q s m u) = some (src (m k) k) := by
    intro u hu; cases u <;> simp [rd'] at hu ⊢
  cases l with
  | nil =>
    have h1 := run_pop M (S := S) (j := src (m k) k) (k := dst (m k) k) (l := symBits (s k)) hrd
      (by rw [hS]; exact hδn) (by simp) hsd
    refine ⟨1, by norm_num, ?_⟩
    have e : (S (src (m k) k)).tail = wordBits ([] : List Sym).tail := by rw [hS]; rfl
    rw [e] at h1
    exact h1
  | cons c l' =>
    obtain ⟨a, b, d, hc, hsym⟩ := symBits_eq c
    have hS' : S (src (m k) k) = a :: b :: d :: wordBits l' := by rw [hS, wordBits_cons, hc]; rfl
    have h1 := run_pop M (S := S) (j := src (m k) k) (k := dst (m k) k) (l := symBits (s k)) hrd
      (by rw [hS']; exact hδs a) (by simp) hsd
    set S1 := Function.update (Function.update S (src (m k) k) (S (src (m k) k)).tail) (dst (m k) k)
      (symBits (s k) ++ S (dst (m k) k)) with hS1
    have e1 : S1 (src (m k) k) = b :: d :: wordBits l' := by
      rw [hS1, Function.update_of_ne hsd.symm, Function.update_self, hS']; rfl
    have h2 := run_pop0 M (S := S1) (j := src (m k) k) (k := .inp) (q := .mv k q s m (.b1 a))
      (q' := .mv k q s m (.b2 a b)) (hr1 (.b1 a) (by simp)) (by rw [e1]; simp [δ'])
    have e2 : (Function.update S1 (src (m k) k) (S1 (src (m k) k)).tail) (src (m k) k) =
        d :: wordBits l' := by rw [Function.update_self, e1]; rfl
    have h3 := run_pop0 M (S := Function.update S1 (src (m k) k) (S1 (src (m k) k)).tail)
      (j := src (m k) k) (k := .inp) (q := .mv k q s m (.b2 a b))
      (q' := nxt k q (Function.update s k (sym3 a b d)) m) (hr1 (.b2 a b) (by simp)) (by rw [e2]; simp [δ'])
    have h := (h1.trans h2).trans h3
    have e3 : Function.update (Function.update S1 (src (m k) k) (S1 (src (m k) k)).tail) (src (m k) k)
        (Function.update S1 (src (m k) k) (S1 (src (m k) k)).tail (src (m k) k)).tail =
        Function.update (Function.update S (src (m k) k) (wordBits (c :: l').tail)) (dst (m k) k)
          (symBits (s k) ++ S (dst (m k) k)) := by
      funext i
      by_cases hi : i = src (m k) k
      · subst hi
        simp only [Function.update_self, Function.update_of_ne hsd.symm, e1, List.tail_cons]
      · simp [hS1, Function.update_apply, hi]
    rw [e3, hsym] at h
    exact ⟨1 + 1 + 1, le_rfl, h⟩

/-- The head cell, overwritten by `v`, is not on either stack. -/
theorem TRB_update {f : ℤ → Sym} {h : ℤ} {Lt Rt : List Bool} (hT : TRB f h Lt Rt) (v : Sym) :
    TRB (Function.update f h v) h Lt Rt :=
  ⟨side_congr hT.1 fun j => (Function.update_of_ne (by omega) _ _).symm,
    side_congr hT.2 fun j => (Function.update_of_ne (by omega) _ _).symm⟩

theorem mv_runs (k : Fin 3) (q : M.Q) (s : Fin 3 → Sym) (m : Fin 3 → Mv) (S : Stk → List Bool)
    (f : ℤ → Sym) (h : ℤ) (hT : TRB f h (S (.L k)) (S (.R k))) :
    ∃ t ≤ 3, ∃ (S' : Stk → List Bool) (v : Sym),
      Runs (spec M) (.run (.mv k q s m .b0) S) (.run (nxt k q (Function.update s k v) m) S') t ∧
      TRB (Function.update f h (s k)) (h + (m k).val) (S' (.L k)) (S' (.R k)) ∧
      v = Function.update f h (s k) (h + (m k).val) ∧
      (S' (.L k)).length + (S' (.R k)).length ≤ (S (.L k)).length + (S (.R k)).length + 3 ∧
      (∀ j, j ≠ .L k → j ≠ .R k → S' j = S j) := by
  have hLR : (Stk.L k) ≠ Stk.R k := by simp
  rcases hmk : m k with _ | _ | _
  · -- left
    obtain ⟨⟨lL, hL, hlL⟩, hRs⟩ := hT
    obtain ⟨t, ht, hr⟩ := get_runs M k q s m (by simp [hmk]) S lL (by simp [src, hmk, hL])
    simp only [src, dst, hmk] at hr
    have hp := side_pop (g := fun j => f (h - 1 - j)) (l := lL) ⟨lL, rfl, hlL⟩
    refine ⟨t, ht, _, _, hr, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hLR, Function.update_self]
      refine side_congr hp.2 fun j => ?_
      simp only [Mv.val]
      rw [Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · rw [Function.update_self]
      refine side_push (s k) hRs ?_ ?_
      · simp only [Mv.val]
        rw [show h + -1 + 1 + ((0 : ℕ) : ℤ) = h by push_cast; ring, Function.update_self]
      · intro j
        simp only [Mv.val]
        rw [Function.update_of_ne (by omega)]
        congr 1; push_cast; ring
    · simp only [Mv.val]
      rw [hp.1, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · rw [Function.update_of_ne hLR, Function.update_self, Function.update_self,
        List.length_append, symBits_len, hL]
      have := wordBits_tail_len lL
      omega
    · intro j h1 h2
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
  · -- right
    obtain ⟨hLs, ⟨lR, hR, hlR⟩⟩ := hT
    obtain ⟨t, ht, hr⟩ := get_runs M k q s m (by simp [hmk]) S lR (by simp [src, hmk, hR])
    simp only [src, dst, hmk] at hr
    have hp := side_pop (g := fun j => f (h + 1 + j)) (l := lR) ⟨lR, rfl, hlR⟩
    refine ⟨t, ht, _, _, hr, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Function.update_self]
      refine side_push (s k) hLs ?_ ?_
      · simp only [Mv.val]
        rw [show h + 1 - 1 - ((0 : ℕ) : ℤ) = h by push_cast; ring, Function.update_self]
      · intro j
        simp only [Mv.val]
        rw [Function.update_of_ne (by omega)]
        congr 1; push_cast; ring
    · rw [Function.update_of_ne hLR.symm, Function.update_self]
      refine side_congr hp.2 fun j => ?_
      simp only [Mv.val]
      rw [Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · simp only [Mv.val]
      rw [hp.1, Function.update_of_ne (by omega)]
      congr 1; push_cast; ring
    · rw [Function.update_of_ne hLR.symm, Function.update_self, Function.update_self,
        List.length_append, symBits_len, hR]
      have := wordBits_tail_len lR
      omega
    · intro j h1 h2
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · -- stay
    have hrd : rd' M (.mv k q s m .b0) = none := by simp [rd', hmk]
    have h1 := run_nopop0 M (S := S) (q' := nxt k q s m) (k := .inp) hrd (by simp [δ', hmk])
    refine ⟨1, by norm_num, S, s k, by rw [Function.update_eq_self]; exact h1, ?_, ?_, by omega,
      fun _ _ _ => rfl⟩
    · simp only [Mv.val, add_zero]; exact TRB_update hT _
    · simp [Mv.val]

end B4.SB
