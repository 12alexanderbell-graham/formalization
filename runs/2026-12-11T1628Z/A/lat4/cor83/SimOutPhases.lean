import Cor83.SimOutStep

/-! # Writer S, part 3: the phases before and after the simulation (run 2026-12-11T1628Z)

Front end: count the `true`s of the input on a binary counter (`cnt_runs`), lay out reader A's input `encNat n` on
the stacks of the input tape (`lay_runs`, `tr_runs`, `ld_runs`, `rep_init`). Back end: from a represented halted
configuration, write `true :: code (tapeContent work)` on the output stack (`back_runs`) and empty every other
stack (`cleanup`). -/

namespace Cor83.SimW

open ReaderLat4A StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The binary counter -/

/-- Increment of a bit list, least significant bit first. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: inc l

theorem inc_len : ∀ l : List Bool, (inc l).length ≤ l.length + 1
  | [] => by simp [inc]
  | false :: l => by simp [inc]
  | true :: l => by have := inc_len l; simp [inc]; omega

theorem bits_succ (n : ℕ) : Nat.bits (n + 1) = inc (Nat.bits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Nat.zero_bits, inc, Nat.one_bits]
      · rw [Nat.bit0_bits m (by omega), Nat.bit1_bits m]; rfl
    · rw [Nat.bit1_bits m, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.bit0_bits (m + 1) (by omega),
        ih m (by omega)]
      rfl

theorem bits_iter (k : ℕ) : inc^[k] [] = Nat.bits k := by
  induction k with
  | zero => simp [Nat.zero_bits]
  | succ k ih => rw [Function.iterate_succ_apply', ih, bits_succ]

theorem iter_len (k : ℕ) : (inc^[k] []).length ≤ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; have := inc_len (inc^[k] []); omega

/-! ## Stacks of the front end -/

/-- Stacks with only `inp`, `L 0`, `R 0`, `L 1`, `R 1` possibly non-empty. -/
def stk5 (i a b c d : List Bool) : Stk → List Bool :=
  fun j => if j = .inp then i else if j = .L 0 then a else if j = .R 0 then b else
    if j = .L 1 then c else if j = .R 1 then d else []

@[simp] theorem stk5_inp (i a b c d : List Bool) : stk5 i a b c d .inp = i := by simp [stk5]
@[simp] theorem stk5_L0 (i a b c d : List Bool) : stk5 i a b c d (.L 0) = a := by simp [stk5]
@[simp] theorem stk5_R0 (i a b c d : List Bool) : stk5 i a b c d (.R 0) = b := by simp [stk5]
@[simp] theorem stk5_L1 (i a b c d : List Bool) : stk5 i a b c d (.L 1) = c := by simp [stk5]
@[simp] theorem stk5_R1 (i a b c d : List Bool) : stk5 i a b c d (.R 1) = d := by simp [stk5]

@[simp] theorem stk5_upd_inp (i a b c d v : List Bool) :
    Function.update (stk5 i a b c d) .inp v = stk5 v a b c d := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk5_upd_L0 (i a b c d v : List Bool) :
    Function.update (stk5 i a b c d) (.L 0) v = stk5 i v b c d := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk5_upd_R0 (i a b c d v : List Bool) :
    Function.update (stk5 i a b c d) (.R 0) v = stk5 i a v c d := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk5_upd_L1 (i a b c d v : List Bool) :
    Function.update (stk5 i a b c d) (.L 1) v = stk5 i a b v d := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk5_upd_R1 (i a b c d v : List Bool) :
    Function.update (stk5 i a b c d) (.R 1) v = stk5 i a b c v := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all

theorem stk5_init (w : List Bool) : Function.update (fun _ => []) .inp w = stk5 w [] [] [] [] := by
  funext j; simp only [stk5, Function.update_apply]; split_ifs <;> simp_all

theorem csize_init {Q : Type} (q : SQ Q) (w : List Bool) :
    csize (StackMachine.Cfg.run q (stk5 w [] [] [] [])) = w.length := by
  have e : stk5 w [] [] [] [] = push1 .inp w := by
    funext j; simp only [stk5, push1]; split_ifs <;> simp_all
  simp only [csize, e, push1_len]

variable (M : POTM)

/-! ## Counting -/

theorem bk_runs (i a b : List Bool) : ∀ (j : ℕ) (u : List Bool),
    Runs (spec M) (.run .bk (stk5 i a b u (List.replicate j false)))
      (.run .cnt (stk5 i a b (List.replicate j false ++ u) [])) (j + 1)
  | 0, u => by
    have := run_pop0 M (q := .bk) (q' := .cnt) (j := .R 1) (k := .inp)
      (S := stk5 i a b u []) rfl (by simp [δ'])
    simpa using this
  | j + 1, u => by
    have h1 := run_pop M (q := .bk) (q' := .bk) (j := .R 1) (k := .L 1) (l := [false])
      (S := stk5 i a b u (false :: List.replicate j false)) rfl (by simp [δ']) (by simp) (by simp)
    simp only [stk5_R1, List.tail_cons, stk5_upd_R1, stk5_L1, stk5_upd_L1] at h1
    have h2 := bk_runs i a b j ([false] ++ u)
    have e : List.replicate j false ++ ([false] ++ u) = List.replicate (j + 1) false ++ u := by
      rw [List.replicate_succ', List.append_assoc]
    rw [e] at h2
    have := h1.trans h2
    rw [List.replicate_succ]
    exact this.cast (by omega)

theorem incr_runs (i a b : List Bool) : ∀ (l : List Bool) (j : ℕ), ∃ t ≤ 2 * l.length + j + 2,
    Runs (spec M) (.run .incr (stk5 i a b l (List.replicate j false)))
      (.run .cnt (stk5 i a b (List.replicate j false ++ inc l) [])) t
  | [], j => by
    have h1 := run_pop_self M (q := .incr) (q' := .bk) (j := .L 1) (l := [true])
      (S := stk5 i a b [] (List.replicate j false)) rfl (by simp [δ']) (by simp)
    simp only [stk5_L1, List.tail_nil, List.append_nil, stk5_upd_L1] at h1
    exact ⟨1 + (j + 1), by simp; omega, h1.trans (bk_runs M i a b j [true])⟩
  | false :: l, j => by
    have h1 := run_pop_self M (q := .incr) (q' := .bk) (j := .L 1) (l := [true])
      (S := stk5 i a b (false :: l) (List.replicate j false)) rfl (by simp [δ']) (by simp)
    simp only [stk5_L1, List.tail_cons, stk5_upd_L1] at h1
    exact ⟨1 + (j + 1), by simp; omega, h1.trans (bk_runs M i a b j ([true] ++ l))⟩
  | true :: l, j => by
    have h1 := run_pop M (q := .incr) (q' := .incr) (j := .L 1) (k := .R 1) (l := [false])
      (S := stk5 i a b (true :: l) (List.replicate j false)) rfl (by simp [δ']) (by simp) (by simp)
    simp only [stk5_L1, List.tail_cons, stk5_upd_L1, stk5_R1, stk5_upd_R1] at h1
    simp only [List.singleton_append] at h1
    obtain ⟨t, ht, h2⟩ := incr_runs i a b l (j + 1)
    have e : List.replicate (j + 1) false ++ inc l = List.replicate j false ++ inc (true :: l) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e, List.replicate_succ] at h2
    exact ⟨1 + t, by simp at ht ⊢; omega, h1.trans h2⟩

theorem cnt_runs : ∀ (w l : List Bool), ∃ t ≤ (w.length + 1) * (2 * l.length + 2 * w.length + 4),
    Runs (spec M) (.run .cnt (stk5 w [] [] l [])) (.run .lay (stk5 [] [] [] (inc^[w.count true] l) [])) t
  | [], l => by
    have := run_pop0 M (q := .cnt) (q' := .lay) (j := .inp) (k := .inp) (S := stk5 [] [] [] l []) rfl
      (by simp [δ'])
    refine ⟨1, by simp only [List.length_nil]; nlinarith, by simpa using this⟩
  | false :: w, l => by
    have h1 := run_pop0 M (q := .cnt) (q' := .cnt) (j := .inp) (k := .inp)
      (S := stk5 (false :: w) [] [] l []) rfl (by simp [δ'])
    simp only [stk5_inp, List.tail_cons, stk5_upd_inp] at h1
    obtain ⟨t, ht, h2⟩ := cnt_runs w l
    refine ⟨1 + t, ?_, by simpa using h1.trans h2⟩
    simp only [List.length_cons]
    nlinarith
  | true :: w, l => by
    have h1 := run_pop0 M (q := .cnt) (q' := .incr) (j := .inp) (k := .inp)
      (S := stk5 (true :: w) [] [] l []) rfl (by simp [δ'])
    simp only [stk5_inp, List.tail_cons, stk5_upd_inp] at h1
    obtain ⟨t2, ht2, h2⟩ := incr_runs M w [] [] l 0
    simp only [List.replicate_zero, List.nil_append] at h2
    obtain ⟨t3, ht3, h3⟩ := cnt_runs w (inc l)
    have hl := inc_len l
    refine ⟨1 + t2 + t3, ?_, ?_⟩
    · simp only [List.length_cons]
      have : t3 ≤ (w.length + 1) * (2 * l.length + 2 * w.length + 6) :=
        ht3.trans (Nat.mul_le_mul_left _ (by omega))
      nlinarith
    · have e : inc^[(true :: w).count true] l = inc^[w.count true] (inc l) := by
        rw [List.count_cons_self, Function.iterate_succ_apply]
      rw [e]
      exact (h1.trans h2).trans h3

/-! ## Laying out `encNat n` -/


theorem lay_runs : ∀ (l acc : List Bool),
    Runs (spec M) (.run .lay (stk5 [] acc [] l []))
      (.run .t0 (stk5 [] (encL ((selfDelim l).map some).reverse ++ acc) [] [] [])) (l.length + 1)
  | [], acc => by
    have := run_pop M (q := .lay) (q' := .t0) (j := .L 1) (k := .L 0) (l := [true, false, true, false])
      (S := stk5 [] acc [] [] []) rfl (by simp [δ']) (by simp) (by simp)
    simpa [selfDelim, encL, enc] using this
  | b :: l, acc => by
    have h1 := run_pop M (q := .lay) (q' := .lay) (j := .L 1) (k := .L 0) (l := [true, b, true, true])
      (S := stk5 [] acc [] (b :: l) []) rfl (by simp [δ']) (by simp) (by simp)
    simp only [stk5_L1, List.tail_cons, stk5_upd_L1, stk5_L0, stk5_upd_L0] at h1
    have h2 := lay_runs l ([true, b, true, true] ++ acc)
    have e : encL ((selfDelim l).map some).reverse ++ ([true, b, true, true] ++ acc) =
        encL ((selfDelim (b :: l)).map some).reverse ++ acc := by
      simp [selfDelim, encL_append, enc]
    rw [e] at h2
    exact (h1.trans h2).cast (by simp; omega)

theorem tr_runs : ∀ (l : List Sym) (b : List Bool),
    Runs (spec M) (.run .t0 (stk5 [] (encL l) b [] [])) (.run .ld0 (stk5 [] [] (encL l.reverse ++ b) [] []))
      (2 * l.length + 1)
  | [], b => by
    have := run_pop0 M (q := .t0) (q' := .ld0) (j := .L 0) (k := .inp) (S := stk5 [] [] b [] []) rfl
      (by simp [δ'])
    simpa using this
  | c :: l, b => by
    have hc : encL (c :: l) = c.isSome :: c.getD false :: encL l := by simp [enc]
    have h1 := run_pop0 M (q := .t0) (q' := .t1 c.isSome) (j := .L 0) (k := .inp)
      (S := stk5 [] (encL (c :: l)) b [] []) rfl (by simp [hc, δ'])
    simp only [stk5_L0, hc, List.tail_cons, stk5_upd_L0] at h1
    have h2 := run_pop M (q := .t1 c.isSome) (q' := .t0) (j := .L 0) (k := .R 0)
      (l := [c.isSome, c.getD false]) (S := stk5 [] (c.getD false :: encL l) b [] []) rfl (by simp [δ'])
      (by simp) (by simp)
    simp only [stk5_L0, List.tail_cons, stk5_upd_L0, stk5_R0, stk5_upd_R0] at h2
    have h3 := tr_runs l ([c.isSome, c.getD false] ++ b)
    have := (h1.trans h2).trans h3
    have e : encL l.reverse ++ ([c.isSome, c.getD false] ++ b) = encL (c :: l).reverse ++ b := by
      simp [encL_append, enc]
    rw [e] at this
    refine this.cast ?_
    simp; ring

theorem ld_runs : ∀ x : List Bool, ∃ t ≤ 2,
    Runs (spec M) (.run .ld0 (stk5 [] [] (encL (x.map some)) [] []))
      (.run (.run M.start ![x[0]?, none, none]) (stk5 [] [] (encL (x.tail.map some)) [] [])) t
  | [] => by
    have := run_pop0 M (q := .ld0) (q' := .run M.start ![none, none, none]) (j := .R 0) (k := .inp)
      (S := stk5 [] [] [] [] []) rfl (by simp [δ'])
    exact ⟨1, by norm_num, by simpa using this⟩
  | b :: x => by
    have hc : encL ((b :: x).map some) = true :: b :: encL (x.map some) := by simp [enc]
    have h1 := run_pop0 M (q := .ld0) (q' := .ld1 true) (j := .R 0) (k := .inp)
      (S := stk5 [] [] (encL ((b :: x).map some)) [] []) rfl
      (by rw [stk5_R0, hc, List.head?_cons]; simp [δ'])
    simp only [stk5_R0, hc, List.tail_cons, stk5_upd_R0] at h1
    have h2 := run_pop0 M (q := .ld1 true) (q' := .run M.start ![some b, none, none]) (j := .R 0)
      (k := .inp) (S := stk5 [] [] (b :: encL (x.map some)) [] []) rfl (by simp [δ', cell])
    simp only [stk5_R0, List.tail_cons, stk5_upd_R0] at h2
    simp only [List.getElem?_cons_zero, List.tail_cons]
    rw [hc]
    exact ⟨1 + 1, le_rfl, h1.trans h2⟩

theorem rep_init (x : List Bool) :
    Rep M x (initCfg M) (stk5 [] [] (encL (x.tail.map some)) [] []) ![x[0]?, none, none] := by
  refine ⟨⟨by simp [initCfg, lftL], x.tail.map some, by simp, fun j => ?_⟩, by simp [initCfg],
    ⟨by simp [initCfg, lftL], [], by simp, fun j => by simp [initCfg, readT]⟩,
    by simp [initCfg, readT],
    ⟨by simp [initCfg, lftL, stk5], [], by simp [stk5], fun j => by simp [initCfg, readT]⟩,
    by simp [initCfg, readT], by simp, by simp [stk5]⟩
  cases x with
  | nil => simp
  | cons b x =>
    simp only [initCfg, List.tail_cons, List.getElem?_map]
    rw [show 0 + 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    cases x[j]? <;> rfl

/-! ## The back end -/

theorem gl_runs : ∀ (ls cs : List Sym) (S : Stk → List Bool), S (.L 1) = encL ls → S (.R 1) = encL cs →
    ∃ S' : Stk → List Bool, Runs (spec M) (.run .gl0 S) (.run .sc0 S') (2 * ls.length + 1) ∧
      S' (.R 1) = encL (ls.reverse ++ cs) ∧ S' .inp = S .inp ∧ S' .out = S .out
  | [], cs, S, h1, h2 => by
    have := run_pop0 M (q := .gl0) (q' := .sc0) (j := .L 1) (k := .inp) (S := S) rfl
      (by simp [h1, δ'])
    exact ⟨_, this, by simp [h2], by simp, by simp⟩
  | c :: ls, cs, S, h1, h2 => by
    have hc : S (.L 1) = c.isSome :: c.getD false :: encL ls := by rw [h1]; simp [enc]
    have r1 := run_pop0 M (q := .gl0) (q' := .gl1 c.isSome) (j := .L 1) (k := .inp) (S := S) rfl
      (by simp [hc, δ'])
    set S1 := Function.update S (.L 1) (S (.L 1)).tail with hS1
    have hc1 : S1 (.L 1) = c.getD false :: encL ls := by simp [S1, hc]
    have r2 := run_pop M (q := .gl1 c.isSome) (q' := .gl0) (j := .L 1) (k := .R 1)
      (l := [c.isSome, c.getD false]) (S := S1) rfl (by simp [hc1, δ']) (by simp) (by simp)
    set S2 := Function.update (Function.update S1 (.L 1) (S1 (.L 1)).tail) (.R 1)
      ([c.isSome, c.getD false] ++ S1 (.R 1)) with hS2
    have e1 : S2 (.L 1) = encL ls := by simp [S2, hc1]
    have e2 : S2 (.R 1) = encL (c :: cs) := by simp [S2, S1, h2, enc]
    obtain ⟨S', r3, h3, h4, h5⟩ := gl_runs ls (c :: cs) S2 e1 e2
    refine ⟨S', ((r1.trans r2).trans r3).cast (by simp; omega), by simp [h3], ?_, ?_⟩
    · rw [h4]; simp [S2, S1]
    · rw [h5]; simp [S2, S1]

theorem sc_runs : ∀ (cs : List Sym) (S : Stk → List Bool), S (.R 1) = encL cs →
    ∃ t ≤ 2 * cs.length + 1, ∃ S' : Stk → List Bool, Runs (spec M) (.run .sc0 S) (.run .em S') t ∧
      S' .inp = (tapeContent cs).reverse ++ S .inp ∧ S' .out = false :: S .out
  | [], S, h => by
    have := run_pop M (q := .sc0) (q' := .em) (j := .R 1) (k := .out) (l := [false]) (S := S) rfl
      (by simp [h, δ', encL]) (by simp) (by simp)
    exact ⟨1, by simp, _, this, by simp [tapeContent], by simp⟩
  | none :: cs, S, h => by
    have hc : S (.R 1) = false :: false :: encL cs := by rw [h]; simp [enc]
    have := run_pop M (q := .sc0) (q' := .em) (j := .R 1) (k := .out) (l := [false]) (S := S) rfl
      (by simp [hc, δ']) (by simp) (by simp)
    exact ⟨1, by simp, _, this, by simp [tapeContent], by simp⟩
  | some b :: cs, S, h => by
    have hc : S (.R 1) = true :: b :: encL cs := by rw [h]; simp [enc]
    have r1 := run_pop0 M (q := .sc0) (q' := .sc1) (j := .R 1) (k := .inp) (S := S) rfl
      (by simp [hc, δ'])
    set S1 := Function.update S (.R 1) (S (.R 1)).tail with hS1
    have hc1 : S1 (.R 1) = b :: encL cs := by simp [S1, hc]
    have r2 := run_pop M (q := .sc1) (q' := .sc0) (j := .R 1) (k := .inp) (l := [b]) (S := S1) rfl
      (by simp [hc1, δ']) (by simp) (by simp)
    set S2 := Function.update (Function.update S1 (.R 1) (S1 (.R 1)).tail) .inp ([b] ++ S1 .inp) with hS2
    have e1 : S2 (.R 1) = encL cs := by simp [S2, hc1]
    obtain ⟨t, ht, S', r3, h3, h4⟩ := sc_runs cs S2 e1
    refine ⟨1 + 1 + t, by simp; omega, S', (r1.trans r2).trans r3, ?_, ?_⟩
    · rw [h3]; simp [S2, S1, tapeContent]
    · rw [h4]; simp [S2, S1]

theorem em_runs : ∀ (l u : List Bool) (S : Stk → List Bool), S .inp = l → S .out = Rev4.TauM.code u →
    ∃ S' : Stk → List Bool, Runs (spec M) (.run .em S) (.run (.cl .inp) S') (l.length + 1) ∧
      S' .out = true :: Rev4.TauM.code (l.reverse ++ u)
  | [], u, S, h1, h2 => by
    have := run_pop M (q := .em) (q' := .cl .inp) (j := .inp) (k := .out) (l := [true]) (S := S) rfl
      (by simp [h1, δ']) (by simp) (by simp)
    exact ⟨_, this, by simp [h2]⟩
  | b :: l, u, S, h1, h2 => by
    have r1 := run_pop M (q := .em) (q' := .em) (j := .inp) (k := .out) (l := true :: Rev4.TauM.bitCode b)
      (S := S) rfl (by simp [h1, δ']) (by cases b <;> simp [Rev4.TauM.bitCode]) (by simp)
    set S1 := Function.update (Function.update S .inp (S .inp).tail) .out
      ((true :: Rev4.TauM.bitCode b) ++ S .out) with hS1
    have e1 : S1 .inp = l := by simp [S1, h1]
    have e2 : S1 .out = Rev4.TauM.code (b :: u) := by simp [S1, h2, Rev4.TauM.code]
    obtain ⟨S', r2, h3⟩ := em_runs l (b :: u) S1 e1 e2
    refine ⟨S', (r1.trans r2).cast (by simp; omega), ?_⟩
    rw [h3]; simp

/-- Cells `0, …, h-1` of a tape, in order. -/
theorem lftL_rev (f : ℕ → Sym) : ∀ h, (lftL f h).reverse = (List.range h).map f
  | 0 => rfl
  | h + 1 => by simp [lftL, lftL_rev f h, List.range_succ]

theorem cells_eq (f : ℕ → Sym) (h : ℕ) (l : List Sym) (hl : ∀ j, (l[j]?).getD none = f (h + 1 + j)) :
    ∀ j, ((((List.range h).map f) ++ f h :: l)[j]?).getD none = f j := by
  intro j
  rcases lt_trichotomy j h with hj | rfl | hj
  · rw [List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    rw [show j - h = (j - h - 1) + 1 by omega, List.getElem?_cons_succ, hl]
    congr 1; omega

theorem tapeContent_congr : ∀ (cs t : List Sym), (∀ j : ℕ, (cs[j]?).getD none = (t[j]?).getD none) →
    tapeContent cs = tapeContent t
  | [], [], _ => rfl
  | [], a :: t, H => by
    have := H 0
    simp at this
    simp [tapeContent, ← this]
  | a :: cs, [], H => by
    have := H 0
    simp at this
    simp [tapeContent, this]
  | a :: cs, b :: t, H => by
    have h0 := H 0
    simp only [List.getElem?_cons_zero, Option.getD_some] at h0
    subst h0
    have ih := tapeContent_congr cs t (fun j => by simpa using H (j + 1))
    cases a with
    | none => simp [tapeContent]
    | some v => simpa [tapeContent] using ih

theorem back_runs (x : List Bool) (c : Cfg M) (S : Stk → List Bool) (s : Fin 3 → Sym) (hR : Rep M x c S s)
    (hk : M.kind c.q = .accept ∨ M.kind c.q = .reject) :
    ∃ t ≤ 3 * ((S (.L 1)).length + (S (.R 1)).length) + 8, ∃ S' : Stk → List Bool,
      Runs (spec M) (.run (.run c.q s) S) (.run (.cl .inp) S') t ∧
      S' .out = true :: Rev4.TauM.code (tapeContent c.work) := by
  obtain ⟨_, _, ⟨hL, l, hRt, hl⟩, hs1, _, _, hin, hout⟩ := hR
  have r1 : Runs (spec M) (.run (.run c.q s) S)
      (.run .gl0 (Function.update S (.R 1) (enc (s 1) ++ S (.R 1)))) 1 := by
    apply run_nopop M (by simp [rd']) _ (by simp)
    rcases hk with hk | hk <;> simp [δ', hk]
  set S1 := Function.update S (.R 1) (enc (s 1) ++ S (.R 1)) with hS1
  have e1 : S1 (.L 1) = encL (lftL (readT c.work) c.workHead) := by simp [S1, hL]
  have e2 : S1 (.R 1) = encL (s 1 :: l) := by simp [S1, hRt]
  obtain ⟨S2, r2, h2R, h2in, h2out⟩ := gl_runs M _ _ S1 e1 e2
  obtain ⟨t3, ht3, S3, r3, h3in, h3out⟩ := sc_runs M _ S2 h2R
  have hcells := cells_eq (readT c.work) c.workHead l hl
  rw [← lftL_rev, ← hs1] at hcells
  have htc : tapeContent ((lftL (readT c.work) c.workHead).reverse ++ s 1 :: l) = tapeContent c.work :=
    tapeContent_congr _ _ (fun j => by rw [hcells j]; rfl)
  rw [htc] at h3in
  have hin3 : S3 .inp = (tapeContent c.work).reverse := by rw [h3in, h2in]; simp [S1, hin]
  have hout3 : S3 .out = Rev4.TauM.code [] := by rw [h3out, h2out]; simp [S1, hout, Rev4.TauM.code]
  obtain ⟨S4, r4, h4⟩ := em_runs M _ [] S3 hin3 hout3
  refine ⟨1 + (2 * (lftL (readT c.work) c.workHead).length + 1) + t3 +
    ((tapeContent c.work).reverse.length + 1), ?_, S4, ((r1.trans r2).trans r3).trans r4, by simp [h4]⟩
  -- the time bound
  have hlen1 : (S (.L 1)).length = 2 * (lftL (readT c.work) c.workHead).length := by
    rw [hL]; simp [encL]; omega
  have hlen2 : (S (.R 1)).length = 2 * l.length := by rw [hRt]; simp [encL]; omega
  have htc_len : (tapeContent c.work).length ≤ (lftL (readT c.work) c.workHead).length + 1 + l.length := by
    rw [← htc]
    simp only [tapeContent]
    refine (List.length_filterMap_le _ _).trans ((List.takeWhile_sublist _).length_le.trans ?_)
    simp; omega
  simp only [List.length_reverse, List.length_append, List.length_cons] at ht3 ⊢
  omega

theorem cl_runs (j j' : Stk) (hj : nextCl j = some j') : ∀ (l : List Bool) (S : Stk → List Bool),
    S j = l → Runs (spec M) (.run (.cl j) S) (.run (.cl j') (Function.update S j [])) (l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .cl j) (q' := .cl j') (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ', hj])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .cl j) (q' := .cl j) (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := cl_runs j j' hj l (Function.update S j (S j).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem cl_halt (j : Stk) (hj : nextCl j = none) : ∀ (l : List Bool) (S : Stk → List Bool),
    S j = l → Runs (spec M) (.run (.cl j) S) (.done (Function.update S j [])) (l.length + 1)
  | [], S, hS => by
    have := run_halt M (q := .cl j) (j := j) (S := S) rfl (by simp [hS, δ', hj])
    simpa [hS] using this
  | a :: l, S, hS => by
    have h1 := run_pop0 M (q := .cl j) (q' := .cl j) (j := j) (k := .inp) (S := S) rfl
      (by simp [hS, δ'])
    have h2 := cl_halt j hj l (Function.update S j (S j).tail) (by simp [hS])
    have := h1.trans h2
    simp only [Function.update_idem] at this
    simpa [Nat.add_comm] using this

theorem sum7_le (g : Stk → ℕ) :
    g .inp + g (.L 0) + g (.R 0) + g (.L 1) + g (.R 1) + g (.L 2) + g (.R 2) ≤ ∑ k, g k := by
  have h := Finset.sum_le_sum_of_subset (f := g)
    (Finset.subset_univ ({.inp, .L 0, .R 0, .L 1, .R 1, .L 2, .R 2} : Finset Stk))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  omega

theorem cleanup (S : Stk → List Bool) : ∃ t ≤ csize (StackMachine.Cfg.run (SQ.cl (Q := M.Q) .inp) S) + 7,
    Runs (spec M) (.run (.cl .inp) S) (.done (Function.update (fun _ => []) .out (S .out))) t := by
  have h1 := cl_runs M .inp (.L 0) rfl _ S rfl
  set S1 := Function.update S .inp []
  have h2 := cl_runs M (.L 0) (.R 0) rfl _ S1 rfl
  set S2 := Function.update S1 (.L 0) []
  have h3 := cl_runs M (.R 0) (.L 1) rfl _ S2 rfl
  set S3 := Function.update S2 (.R 0) []
  have h4 := cl_runs M (.L 1) (.R 1) rfl _ S3 rfl
  set S4 := Function.update S3 (.L 1) []
  have h5 := cl_runs M (.R 1) (.L 2) rfl _ S4 rfl
  set S5 := Function.update S4 (.R 1) []
  have h6 := cl_runs M (.L 2) (.R 2) rfl _ S5 rfl
  set S6 := Function.update S5 (.L 2) []
  have h7 := cl_halt M (.R 2) rfl _ S6 rfl
  have := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
  have e : Function.update S6 (.R 2) [] = Function.update (fun _ => []) .out (S .out) := by
    simp only [S1, S2, S3, S4, S5, S6]
    funext i
    rcases i with _ | _ | k | k <;> try fin_cases k
    all_goals simp [Function.update_apply]
  rw [e] at this
  refine ⟨_, ?_, this⟩
  have := sum7_le (fun k => (S k).length)
  simp only [S1, S2, S3, S4, S5, S6, csize, Function.update_apply]
  simp
  omega

end Cor83.SimW
