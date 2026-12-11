import Rev4.RevDefs
import Rev4.StackMachine
import Rev4.SimStep

/-! # W2: reader A's machines are simulated by polynomial-time `TM2` machines (run 2026-12-11T1228Z)

Phases of the stack machine `spec M` (file `SimMachine.lean`):
1. parse (`p0`, `p1`, `dr`): read the self-delimited `x` from the input stack onto `L 0` (reversed),
   leaving the coins on the input stack (malformed input: drain the rest);
2. transfer (`t0`, `t1`): move `x` from `L 0` to `R 0`, then load the head cell (`ld0`, `ld1`);
3. simulate (`run`, `mv`; `SimStep.lean`, `sim_loop`), at most `7` machine steps per step of `M`;
4. write `outBits b` and empty every other stack (`cl`). -/

namespace Rev4

open ReaderLat4A StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Stacks with only the input stack, `L 0`, `R 0` possibly non-empty. -/
def stk3 (r a b : List Bool) : Stk → List Bool :=
  fun j => if j = .inp then r else if j = .L 0 then a else if j = .R 0 then b else []

@[simp] theorem stk3_inp (r a b : List Bool) : stk3 r a b .inp = r := by simp [stk3]
@[simp] theorem stk3_L0 (r a b : List Bool) : stk3 r a b (.L 0) = a := by simp [stk3]
@[simp] theorem stk3_R0 (r a b : List Bool) : stk3 r a b (.R 0) = b := by simp [stk3]

@[simp] theorem stk3_upd_inp (r a b r' : List Bool) : Function.update (stk3 r a b) .inp r' = stk3 r' a b := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk3_upd_L0 (r a b a' : List Bool) : Function.update (stk3 r a b) (.L 0) a' = stk3 r a' b := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all
@[simp] theorem stk3_upd_R0 (r a b b' : List Bool) : Function.update (stk3 r a b) (.R 0) b' = stk3 r a b' := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all

variable (M : POTM)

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

theorem parse_runs : ∀ (w acc : List Bool), ∃ t ≤ w.length + 3,
    Runs (spec M) (.run .p0 (stk3 w acc []))
      (.run .t0 (stk3 (splitSD w).2 (encL ((splitSD w).1.reverse.map some) ++ acc) [])) t
  | [], acc => by
    have h1 := run_pop0 M (q := .p0) (q' := .dr) (j := .inp) (k := .inp) (S := stk3 [] acc []) rfl
      (by simp [δ'])
    simp only [stk3_inp, List.tail_nil, stk3_upd_inp] at h1
    have h2 := dr_runs M acc [] []
    exact ⟨2, by simp, by simpa [splitSD] using h1.trans h2⟩
  | [f], acc => by
    have h1 := run_pop0 M (q := .p0) (q' := .p1 f) (j := .inp) (k := .inp) (S := stk3 [f] acc []) rfl
      (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 f) (q' := .dr) (j := .inp) (k := .inp) (S := stk3 [] acc []) rfl
      (by cases f <;> simp [δ'])
    simp only [stk3_inp, List.tail_nil, stk3_upd_inp] at h2
    have h3 := dr_runs M acc [] []
    exact ⟨3, by simp, by simpa [splitSD] using (h1.trans h2).trans h3⟩
  | false :: false :: w, acc => by
    have h1 := run_pop0 M (q := .p0) (q' := .p1 false) (j := .inp) (k := .inp)
      (S := stk3 (false :: false :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 false) (q' := .t0) (j := .inp) (k := .inp)
      (S := stk3 (false :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
    exact ⟨1 + 1, by simp, by simpa [splitSD] using h1.trans h2⟩
  | false :: true :: w, acc => by
    have h1 := run_pop0 M (q := .p0) (q' := .p1 false) (j := .inp) (k := .inp)
      (S := stk3 (false :: true :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop0 M (q := .p1 false) (q' := .dr) (j := .inp) (k := .inp)
      (S := stk3 (true :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h2
    have h3 := dr_runs M acc [] w
    exact ⟨1 + 1 + (w.length + 1), by simp; omega, by simpa [splitSD] using (h1.trans h2).trans h3⟩
  | true :: b :: w, acc => by
    have h1 := run_pop0 M (q := .p0) (q' := .p1 true) (j := .inp) (k := .inp)
      (S := stk3 (true :: b :: w) acc []) rfl (by simp [δ'])
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp] at h1
    have h2 := run_pop M (q := .p1 true) (q' := .p0) (j := .inp) (k := .L 0) (l := [true, b])
      (S := stk3 (b :: w) acc []) rfl (by simp [δ']) (by simp) (by simp)
    simp only [stk3_inp, List.tail_cons, stk3_upd_inp, stk3_L0, stk3_upd_L0] at h2
    obtain ⟨t, ht, h3⟩ := parse_runs w ([true, b] ++ acc)
    refine ⟨1 + 1 + t, by simp at ht ⊢; omega, ?_⟩
    have e : encL ((splitSD (true :: b :: w)).1.reverse.map some) ++ acc =
        encL ((splitSD w).1.reverse.map some) ++ ([true, b] ++ acc) := by
      simp [splitSD, encL_append, enc]
    have e2 : (splitSD (true :: b :: w)).2 = (splitSD w).2 := by simp [splitSD]
    rw [e, e2]
    exact (h1.trans h2).trans h3

theorem tr_runs : ∀ (l : List Sym) (r b : List Bool),
    Runs (spec M) (.run .t0 (stk3 r (encL l) b)) (.run .ld0 (stk3 r [] (encL l.reverse ++ b)))
      (2 * l.length + 1)
  | [], r, b => by
    have := run_pop0 M (q := .t0) (q' := .ld0) (j := .L 0) (k := .inp) (S := stk3 r [] b) rfl
      (by simp [δ'])
    simpa using this
  | c :: l, r, b => by
    have hc : encL (c :: l) = c.isSome :: c.getD false :: encL l := by simp [enc]
    have h1 := run_pop0 M (q := .t0) (q' := .t1 c.isSome) (j := .L 0) (k := .inp)
      (S := stk3 r (encL (c :: l)) b) rfl (by simp [hc, δ'])
    simp only [stk3_L0, hc, List.tail_cons, stk3_upd_L0] at h1
    have h2 := run_pop M (q := .t1 c.isSome) (q' := .t0) (j := .L 0) (k := .R 0)
      (l := [c.isSome, c.getD false]) (S := stk3 r (c.getD false :: encL l) b) rfl (by simp [δ'])
      (by simp) (by simp)
    simp only [stk3_L0, List.tail_cons, stk3_upd_L0, stk3_R0, stk3_upd_R0] at h2
    have h3 := tr_runs l r ([c.isSome, c.getD false] ++ b)
    have := (h1.trans h2).trans h3
    have e : encL l.reverse ++ ([c.isSome, c.getD false] ++ b) = encL (c :: l).reverse ++ b := by
      simp [encL_append, enc]
    rw [e] at this
    refine this.cast ?_
    simp; ring

theorem ld_runs (r : List Bool) : ∀ x : List Bool, ∃ t ≤ 2,
    Runs (spec M) (.run .ld0 (stk3 r [] (encL (x.map some))))
      (.run (.run M.start ![x[0]?, none, none]) (stk3 r [] (encL (x.tail.map some)))) t
  | [] => by
    have := run_pop0 M (q := .ld0) (q' := .run M.start ![none, none, none]) (j := .R 0) (k := .inp)
      (S := stk3 r [] []) rfl (by simp [δ'])
    exact ⟨1, by norm_num, by simpa using this⟩
  | b :: x => by
    have hc : encL ((b :: x).map some) = true :: b :: encL (x.map some) := by simp [enc]
    have h1 := run_pop0 M (q := .ld0) (q' := .ld1 true) (j := .R 0) (k := .inp)
      (S := stk3 r [] (encL ((b :: x).map some))) rfl
      (by rw [stk3_R0, hc, List.head?_cons]; simp [δ'])
    simp only [stk3_R0, hc, List.tail_cons, stk3_upd_R0] at h1
    have h2 := run_pop0 M (q := .ld1 true) (q' := .run M.start ![some b, none, none]) (j := .R 0)
      (k := .inp) (S := stk3 r [] (b :: encL (x.map some))) rfl (by simp [δ', cell])
    simp only [stk3_R0, List.tail_cons, stk3_upd_R0] at h2
    simp only [List.getElem?_cons_zero, List.tail_cons]
    rw [hc]
    exact ⟨1 + 1, le_rfl, h1.trans h2⟩

theorem rep_init (x r : List Bool) :
    Rep M x r (initCfg M) (stk3 r [] (encL (x.tail.map some))) ![x[0]?, none, none] := by
  refine ⟨⟨by simp [initCfg, lftL], x.tail.map some, by simp, fun j => ?_⟩, by simp [initCfg],
    ⟨by simp [initCfg, lftL, stk3], [], by simp [stk3], fun j => by simp [initCfg, readT]⟩,
    by simp [initCfg, readT],
    ⟨by simp [initCfg, lftL, stk3], [], by simp [stk3], fun j => by simp [initCfg, readT]⟩,
    by simp [initCfg, readT], by simp, by simp [stk3]⟩
  cases x with
  | nil => simp
  | cons b x =>
    simp only [initCfg, List.tail_cons, List.getElem?_map]
    rw [show 0 + 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    cases x[j]? <;> rfl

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

theorem eval_mono_nat (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)

theorem splitSD_len : ∀ w : List Bool, (splitSD w).1.length ≤ w.length
  | [] => by simp [splitSD]
  | [_] => by simp [splitSD]
  | true :: b :: w => by have := splitSD_len w; simp [splitSD]; omega
  | false :: false :: w => by simp [splitSD]
  | false :: true :: w => by simp [splitSD]

theorem stk3_init (w : List Bool) : Function.update (fun _ => []) .inp w = stk3 w [] [] := by
  funext i; simp only [stk3, Function.update_apply]; split_ifs <;> simp_all

theorem csize_init (w : List Bool) :
    csize (StackMachine.Cfg.run (SQ.p0 (Q := M.Q)) (stk3 w [] [])) = w.length := by
  have e : stk3 w [] [] = push1 .inp w := by
    funext i; simp only [stk3, push1]; split_ifs <;> simp_all
  simp only [csize, e, push1_len]

theorem main_runs (P : Polynomial ℕ) (hP : ∀ x, haltsWithin M x (P.eval x.length) (initCfg M))
    (w : List Bool) : ∃ t ≤ 35 * P.eval w.length + 16 * w.length + 42,
      Runs (spec M) (.run .p0 (Function.update (fun _ => []) .inp w))
        (.done (Function.update (fun _ => []) .out (simOut M P w))) t := by
  rw [stk3_init]
  obtain ⟨t1, ht1, hp⟩ := parse_runs M w []
  have htr := tr_runs M ((splitSD w).1.reverse.map some) (splitSD w).2 []
  rw [List.append_nil] at hp
  have e : encL (((splitSD w).1.reverse.map some).reverse) ++ [] = encL ((splitSD w).1.map some) := by
    simp [List.map_reverse]
  rw [e] at htr
  obtain ⟨t3, ht3, hld⟩ := ld_runs M (splitSD w).2 (splitSD w).1
  obtain ⟨b, t4, S', ht4, hsim, hout, hdr⟩ := sim_loop M (splitSD w).1 (P.eval (splitSD w).1.length)
    (initCfg M) (splitSD w).2 _ _ (hP _) (rep_init M (splitSD w).1 (splitSD w).2)
  have hall := ((hp.trans htr).trans hld).trans hsim
  have hsize := spec_size M _ _ _ hall
  rw [csize_init] at hsize
  obtain ⟨t5, ht5, hcl⟩ := cleanup M S'
  have hx := splitSD_len w
  have hN := eval_mono_nat P hx
  have hres : simOut M P w = outBits b := by simp [simOut, detAcc, hdr]
  rw [hres, ← hout]
  refine ⟨_, ?_, hall.trans hcl⟩
  simp only [List.length_map, List.length_reverse] at hsize ⊢
  nlinarith

theorem sim (M : POTM) (P : Polynomial ℕ) (hP : ∀ x, haltsWithin M x (P.eval x.length) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (simOut M P)) := by
  have := M.fintypeQ
  refine ⟨StackMachine.computable (spec M) .p0 .inp .out (simOut M P)
    (Polynomial.C 35 * P + Polynomial.C 16 * Polynomial.X + Polynomial.C 42) fun w => ?_⟩
  obtain ⟨t, ht, h⟩ := main_runs M P hP w
  refine ⟨t, ?_, h⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact ht

end Rev4

#print axioms Rev4.sim
