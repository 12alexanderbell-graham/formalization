import B4.SimBStep

/-! # W2, part 4: reading the input and setting up reader B's initial configuration (run 2026-12-11T1828Z)

Parse (`p0`, `p1`, `dr`): read reader A's self-delimited string `s` (`Rev4.splitSD`) from the input stack, three bits
at a time, decoding each group with `sym3` onto `L 0` (as the reversed `symBits`, so `L 0` ends as the reversed
`wordBits (bitsWord s)`); the coins stay on the input stack. Transfer (`t0`): `L 0` onto `R 0` bit by bit. Load
(`ld`): pop the first symbol of the word into the control state. `rep_init`: the result represents `initCfg M`. -/

namespace B4.SB

open ReaderLat4B StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Stacks with only the input stack, `L 0`, `R 0` possibly non-empty. -/
def stk3 (r a b : List Bool) : Stk → List Bool :=
  fun j => if j = .inp then r else if j = .L 0 then a else if j = .R 0 then b else []

@[simp] theorem stk3_inp (r a b : List Bool) : stk3 r a b .inp = r := by simp [stk3]
@[simp] theorem stk3_L0 (r a b : List Bool) : stk3 r a b (.L 0) = a := by simp [stk3]
@[simp] theorem stk3_R0 (r a b : List Bool) : stk3 r a b (.R 0) = b := by simp [stk3]

@[simp] theorem stk3_upd_inp (r a b r' : List Bool) :
    Function.update (stk3 r a b) .inp r' = stk3 r' a b := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk3_upd_L0 (r a b a' : List Bool) :
    Function.update (stk3 r a b) (.L 0) a' = stk3 r a' b := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk3_upd_R0 (r a b b' : List Bool) :
    Function.update (stk3 r a b) (.R 0) b' = stk3 r a b' := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all

theorem bitsWord_buf (u : Buf) : bitsWord u.toList = [] := by cases u <;> rfl

theorem bitsWord_len : ∀ l : List Bool, 3 * (bitsWord l).length ≤ l.length
  | [] => by simp [bitsWord]
  | [_] => by simp [bitsWord]
  | [_, _] => by simp [bitsWord]
  | a :: b :: c :: l => by have := bitsWord_len l; simp [bitsWord]; omega

variable (M : OracleTM)

theorem dr_runs (a b : List Bool) : ∀ w : List Bool,
    Runs (spec M) (.run .dr (stk3 w a b)) (.run .t0 (stk3 [] a b)) (w.length + 1)
  | [] => by
    have := run_pop0 M (q := .dr) (q' := .t0) (j := .inp) (k := .inp) (S := stk3 [] a b) rfl
      (by simp [δ'])
    simpa using this
  | c :: w => by
    have h1 := run_pop0 M (q := .dr) (q' := .dr) (j := .inp) (k := .inp) (S := stk3 (c :: w) a b) rfl
      (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have := h1.trans (dr_runs a b w)
    simpa [Nat.add_comm] using this

theorem parse_runs : ∀ (x : List Bool) (u : Buf) (acc : List Bool), ∃ t ≤ x.length + 3,
    Runs (spec M) (.run (.p0 u) (stk3 x acc []))
      (.run .t0 (stk3 (Rev4.splitSD x).2
        ((wordBits (bitsWord (u.toList ++ (Rev4.splitSD x).1))).reverse ++ acc) [])) t
  | [], u, acc => by
    have h1 := run_pop0 M (q := .p0 u) (q' := .dr) (j := .inp) (k := .inp) (S := stk3 [] acc []) rfl
      (by simp [δ'])
    simp only [stk3_inp, List.tail_nil, stk3_upd_inp] at h1
    have h2 := dr_runs M acc [] []
    exact ⟨2, by simp, by simpa [Rev4.splitSD, bitsWord_buf] using h1.trans h2⟩
  | [f], u, acc => by
    have h1 := run_pop0 M (q := .p0 u) (q' := .p1 f u) (j := .inp) (k := .inp) (S := stk3 [f] acc []) rfl
      (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 f u) (q' := .dr) (j := .inp) (k := .inp) (S := stk3 [] acc []) rfl
      (by cases f <;> simp [δ'])
    simp only [stk3_inp, List.tail_nil, stk3_upd_inp] at h2
    have h3 := dr_runs M acc [] []
    exact ⟨3, by simp, by simpa [Rev4.splitSD, bitsWord_buf] using (h1.trans h2).trans h3⟩
  | false :: false :: w, u, acc => by
    have h1 := run_pop0 M (q := .p0 u) (q' := .p1 false u) (j := .inp) (k := .inp)
      (S := stk3 (false :: false :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 false u) (q' := .t0) (j := .inp) (k := .inp)
      (S := stk3 (false :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
    exact ⟨1 + 1, by simp, by simpa [Rev4.splitSD, bitsWord_buf] using h1.trans h2⟩
  | false :: true :: w, u, acc => by
    have h1 := run_pop0 M (q := .p0 u) (q' := .p1 false u) (j := .inp) (k := .inp)
      (S := stk3 (false :: true :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 false u) (q' := .dr) (j := .inp) (k := .inp)
      (S := stk3 (true :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
    have h3 := dr_runs M acc [] w
    exact ⟨1 + 1 + (w.length + 1), by simp; omega,
      by simpa [Rev4.splitSD, bitsWord_buf] using (h1.trans h2).trans h3⟩
  | true :: b :: w, u, acc => by
    have h1 := run_pop0 M (q := .p0 u) (q' := .p1 true u) (j := .inp) (k := .inp)
      (S := stk3 (true :: b :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have e2 : (Rev4.splitSD (true :: b :: w)).2 = (Rev4.splitSD w).2 := by simp [Rev4.splitSD]
    have e1 : (Rev4.splitSD (true :: b :: w)).1 = b :: (Rev4.splitSD w).1 := by simp [Rev4.splitSD]
    rw [e1, e2]
    cases u with
    | b0 =>
      have h2 := run_pop0 M (q := .p1 true .b0) (q' := .p0 (.b1 b)) (j := .inp) (k := .inp)
        (S := stk3 (b :: w) acc []) rfl (by simp [δ'])
      simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
      obtain ⟨t, ht, h3⟩ := parse_runs w (.b1 b) acc
      refine ⟨1 + 1 + t, by simp at ht ⊢; omega, ?_⟩
      have e : (Buf.b1 b).toList ++ (Rev4.splitSD w).1 = Buf.b0.toList ++ b :: (Rev4.splitSD w).1 := rfl
      rw [← e]
      exact (h1.trans h2).trans h3
    | b1 a =>
      have h2 := run_pop0 M (q := .p1 true (.b1 a)) (q' := .p0 (.b2 a b)) (j := .inp) (k := .inp)
        (S := stk3 (b :: w) acc []) rfl (by simp [δ'])
      simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
      obtain ⟨t, ht, h3⟩ := parse_runs w (.b2 a b) acc
      refine ⟨1 + 1 + t, by simp at ht ⊢; omega, ?_⟩
      have e : (Buf.b2 a b).toList ++ (Rev4.splitSD w).1 = (Buf.b1 a).toList ++ b :: (Rev4.splitSD w).1 :=
        rfl
      rw [← e]
      exact (h1.trans h2).trans h3
    | b2 a₁ a₂ =>
      have h2 := run_pop M (q := .p1 true (.b2 a₁ a₂)) (q' := .p0 .b0) (j := .inp) (k := .L 0)
        (l := (symBits (sym3 a₁ a₂ b)).reverse) (S := stk3 (b :: w) acc []) rfl (by simp [δ'])
        (by simp) (by simp)
      simp only [stk3_inp, List.tail_cons, stk3_upd_inp, stk3_L0, stk3_upd_L0] at h2
      obtain ⟨t, ht, h3⟩ := parse_runs w .b0 ((symBits (sym3 a₁ a₂ b)).reverse ++ acc)
      refine ⟨1 + 1 + t, by simp at ht ⊢; omega, ?_⟩
      have e : (wordBits (bitsWord ((Buf.b2 a₁ a₂).toList ++ b :: (Rev4.splitSD w).1))).reverse ++ acc =
          (wordBits (bitsWord (Buf.b0.toList ++ (Rev4.splitSD w).1))).reverse ++
            ((symBits (sym3 a₁ a₂ b)).reverse ++ acc) := by
        simp [Buf.toList, bitsWord, wordBits_cons]
      rw [e]
      exact (h1.trans h2).trans h3

theorem tr_runs : ∀ (l r b : List Bool),
    Runs (spec M) (.run .t0 (stk3 r l b)) (.run (.ld .b0) (stk3 r [] (l.reverse ++ b))) (l.length + 1)
  | [], r, b => by
    have := run_pop0 M (q := .t0) (q' := .ld .b0) (j := .L 0) (k := .inp) (S := stk3 r [] b) rfl
      (by simp [δ'])
    simpa using this
  | c :: l, r, b => by
    have h1 := run_pop M (q := .t0) (q' := .t0) (j := .L 0) (k := .R 0) (l := [c])
      (S := stk3 r (c :: l) b) rfl (by simp [δ']) (by simp) (by simp)
    simp only [stk3_L0, List.tail_cons, stk3_upd_L0, stk3_R0, stk3_upd_R0] at h1
    have h2 := tr_runs l r ([c] ++ b)
    have := h1.trans h2
    have e : l.reverse ++ ([c] ++ b) = (c :: l).reverse ++ b := by simp
    rw [e] at this
    refine this.cast ?_
    simp; ring

theorem ld_runs (r : List Bool) : ∀ w : List Sym, ∃ t ≤ 3,
    Runs (spec M) (.run (.ld .b0) (stk3 r [] (wordBits w)))
      (.run (.run M.init ![w.headD .blank, .blank, .blank]) (stk3 r [] (wordBits w.tail))) t
  | [] => by
    have := run_pop0 M (q := .ld .b0) (q' := .run M.init ![.blank, .blank, .blank]) (j := .R 0)
      (k := .inp) (S := stk3 r [] []) rfl (by simp [δ'])
    exact ⟨1, by norm_num, by simpa using this⟩
  | c :: w => by
    obtain ⟨a, b, d, hc, hsym⟩ := symBits_eq c
    have hw : wordBits (c :: w) = a :: b :: d :: wordBits w := by rw [wordBits_cons, hc]; rfl
    have h1 := run_pop0 M (q := .ld .b0) (q' := .ld (.b1 a)) (j := .R 0) (k := .inp)
      (S := stk3 r [] (wordBits (c :: w))) rfl (by rw [stk3_R0, hw]; simp [δ'])
    simp only [stk3_R0, hw, List.tail_cons, stk3_upd_R0] at h1
    have h2 := run_pop0 M (q := .ld (.b1 a)) (q' := .ld (.b2 a b)) (j := .R 0) (k := .inp)
      (S := stk3 r [] (b :: d :: wordBits w)) rfl (by simp [δ'])
    simp only [stk3_R0, List.tail_cons, stk3_upd_R0] at h2
    have h3 := run_pop0 M (q := .ld (.b2 a b)) (q' := .run M.init ![sym3 a b d, .blank, .blank])
      (j := .R 0) (k := .inp) (S := stk3 r [] (d :: wordBits w)) rfl (by simp [δ'])
    simp only [stk3_R0, List.tail_cons, stk3_upd_R0] at h3
    rw [hsym] at h3
    simp only [List.headD_cons, List.tail_cons]
    rw [hw]
    exact ⟨1 + 1 + 1, le_rfl, (h1.trans h2).trans h3⟩

theorem inputTape_nat (w : List Sym) (i : ℕ) : inputTape w (i : ℤ) = w.getD i .blank := by
  unfold inputTape
  split_ifs with h
  · simp
  · rw [List.getD_eq_default]; omega

theorem inputTape_neg (w : List Sym) (i : ℤ) (h : i < 0) : inputTape w i = .blank := by
  unfold inputTape; rw [if_neg (by omega)]

theorem rep_init (w : List Sym) (r : List Bool) :
    Rep M w r (initCfg M) (stk3 r [] (wordBits w.tail)) ![w.headD .blank, .blank, .blank] := by
  have hb : TRB (fun _ => Sym.blank) 0 [] [] :=
    ⟨side_congr side_nil fun _ => rfl, side_congr side_nil fun _ => rfl⟩
  refine ⟨⟨side_congr side_nil fun j => ?_, w.tail, by simp, fun j => ?_⟩, ?_,
    by simpa [initCfg, stk3] using hb, by simp [initCfg],
    by simpa [initCfg, stk3] using hb, by simp [initCfg], by simp, by simp [stk3]⟩
  · simp only [initCfg]
    rw [inputTape_neg w _ (by omega)]
  · simp only [initCfg]
    rw [show (0 : ℤ) + 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, inputTape_nat]
    cases w <;> simp
  · simp only [initCfg, Matrix.cons_val_zero]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, inputTape_nat]
    cases w <;> rfl

end B4.SB
