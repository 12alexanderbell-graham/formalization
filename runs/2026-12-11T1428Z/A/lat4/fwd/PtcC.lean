import Rev4.RevDefs
import Rev4.StackMachine
import Fwd4.PtcB

/-! # W2: reader A's machines are simulated by polynomial-time `TM2` machines (run 2026-12-11T1228Z)

Phases of the stack machine `spec M` (file `SimMachine.lean`):
1. parse (`p0`, `p1`, `dr`): read the self-delimited `x` from the input stack onto `L 0` (reversed),
   leaving the coins on the input stack (malformed input: drain the rest);
2. transfer (`t0`, `t1`): move `x` from `L 0` to `R 0`, then load the head cell (`ld0`, `ld1`);
3. simulate (`run`, `mv`; `SimStep.lean`, `sim_loop`), at most `7` machine steps per step of `M`;
4. write `outBits b` and empty every other stack (`cl`). -/

namespace Fwd4.PtcS
open Rev4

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

theorem splitSD_len2 : ∀ w : List Bool, (splitSD w).2.length ≤ w.length
  | [] => by simp [splitSD]
  | [_] => by simp [splitSD]
  | true :: b :: w => by have := splitSD_len2 w; simp [splitSD]; omega
  | false :: false :: w => by simp [splitSD]; omega
  | false :: true :: w => by simp [splitSD]

/-! ## Extraction of the work tape -/

theorem ea_runs : ∀ (l : List Sym) (S : Stk → List Bool), S (.R 1) = encL l →
    Runs (spec M) (.run .ea S) (.run .ec (Function.update (Function.update S (.R 1) []) (.L 1)
      (encL l.reverse ++ S (.L 1)))) (2 * l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .ea) (q' := .ec) (j := .R 1) (k := .inp) (S := S) rfl (by simp [hS, δ'])
    convert this using 2
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  | c :: l, S, hS => by
    have hc : encL (c :: l) = c.isSome :: c.getD false :: encL l := by simp [enc]
    have h1 := run_pop0 M (q := .ea) (q' := .eb c.isSome) (j := .R 1) (k := .inp) (S := S) rfl
      (by simp [hS, hc, δ'])
    have h2 := run_pop M (q := .eb c.isSome) (q' := .ea) (j := .R 1) (k := .L 1)
      (l := [c.isSome, c.getD false]) (S := Function.update S (.R 1) (S (.R 1)).tail) rfl
      (by simp [hS, hc, δ']) (by simp) (by decide)
    have h3 := ea_runs l (Function.update (Function.update (Function.update S (.R 1) (S (.R 1)).tail)
      (.R 1) (Function.update S (.R 1) (S (.R 1)).tail (.R 1)).tail) (.L 1)
      ([c.isSome, c.getD false] ++ Function.update S (.R 1) (S (.R 1)).tail (.L 1))) (by simp [hS, hc])
    have := (h1.trans h2).trans h3
    refine Runs.cast ?_ (show 1 + 1 + (2 * l.length + 1) = 2 * (c :: l).length + 1 by
      simp only [List.length_cons]; ring)
    convert this using 2
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all [encL_append, enc]

theorem ec_runs : ∀ (l : List Bool) (S : Stk → List Bool), S (.L 1) = l →
    Runs (spec M) (.run .ec S) (.run (.cl .inp) (Function.update (Function.update S (.L 1) []) .out
      (l.reverse ++ S .out))) (l.length + 1)
  | [], S, hS => by
    have := run_pop0 M (q := .ec) (q' := .cl .inp) (j := .L 1) (k := .inp) (S := S) rfl (by simp [hS, δ'])
    convert this using 2
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  | f :: l, S, hS => by
    have h1 := run_pop M (q := .ec) (q' := .ec) (j := .L 1) (k := .out) (l := [f]) (S := S) rfl
      (by simp [hS, δ']) (by simp) (by decide)
    have h2 := ec_runs l (Function.update (Function.update S (.L 1) (S (.L 1)).tail) .out ([f] ++ S .out))
      (by simp [hS])
    have := h1.trans h2
    refine Runs.cast ?_ (show 1 + (l.length + 1) = (f :: l).length + 1 by simp; ring)
    convert this using 2
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem lftL_rev (f : ℕ → Sym) : ∀ h, (lftL f h).reverse = (List.range h).map f
  | 0 => rfl
  | h + 1 => by simp [lftL, lftL_rev f h, List.range_succ]

theorem lftL_length (f : ℕ → Sym) : ∀ h, (lftL f h).length = h
  | 0 => rfl
  | h + 1 => by simp [lftL, lftL_length f h]

theorem encL_length (l : List Sym) : (encL l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]; ring

theorem cells_get (f : ℕ → Sym) (h : ℕ) (l : List Sym) (hl : ∀ j, (l[j]?).getD none = f (h + 1 + j))
    (i : ℕ) : ((((List.range h).map f ++ f h :: l))[i]?).getD none = f i := by
  rcases lt_trichotomy i h with hi | rfl | hi
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega)]
    obtain ⟨j, rfl⟩ : ∃ j, i = h + 1 + j := ⟨i - h - 1, by omega⟩
    rw [show h + 1 + j - (List.map f (List.range h)).length = j + 1 by simp; omega]
    simpa using hl j

theorem ext_runs (x r : List Bool) (c : Cfg M) (S : Stk → List Bool) (s : Fin 3 → Sym)
    (hR : Rep M x r c S s) (hk : M.kind c.q = .accept ∨ M.kind c.q = .reject) :
    ∃ C : List Sym, (∀ i, (C[i]?).getD none = readT c.work i) ∧
    ∃ t ≤ 2 * ((S (.L 1)).length + (S (.R 1)).length) + 5, ∃ S' : Stk → List Bool,
      Runs (spec M) (.run (.run c.q s) S) (.run (.cl .inp) S') t ∧ S' .out = (encL C.reverse).reverse := by
  obtain ⟨_, _, ⟨hL, l, hRt, hl⟩, hs1, _, _, _, hout⟩ := hR
  have h0 : Runs (spec M) (.run (.run c.q s) S)
      (.run .ea (Function.update S (.L 1) (enc (s 1) ++ S (.L 1)))) 1 :=
    run_nopop M (q' := .ea) (k := .L 1) (l := enc (s 1))
      (by rcases hk with hk | hk <;> simp [rd', hk]) (by rcases hk with hk | hk <;> simp [δ', hk]) (by simp)
  have h1 := ea_runs M l (Function.update S (.L 1) (enc (s 1) ++ S (.L 1))) (by simp [hRt])
  have h2 := ec_runs M (encL (l.reverse ++ s 1 :: lftL (readT c.work) c.workHead))
    (Function.update (Function.update (Function.update S (.L 1) (enc (s 1) ++ S (.L 1))) (.R 1) []) (.L 1)
      (encL l.reverse ++ Function.update S (.L 1) (enc (s 1) ++ S (.L 1)) (.L 1)))
    (by simp [encL_append, hL])
  refine ⟨(l.reverse ++ s 1 :: lftL (readT c.work) c.workHead).reverse, ?_, _, ?_, _,
    (h0.trans h1).trans h2, ?_⟩
  · intro i
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, lftL_rev, List.append_assoc,
      List.singleton_append]
    rw [hs1]
    exact cells_get _ _ _ hl i
  · simp only [hL, hRt, encL_length, lftL_length, List.length_append, List.length_reverse,
      List.length_cons]
    omega
  · simp [hout]

theorem crun_halt (x : List Bool) : ∀ (r : List Bool) (c c' : Cfg M), crun M x r c = some c' →
    M.kind c'.q = .accept ∨ M.kind c'.q = .reject
  | [], c, c', h => by
    rcases hk : M.kind c.q with _ | _ | _ | _ | _ <;> simp [crun, hk] at h <;> (subst h; simp [hk])
  | b :: r, c, c', h => by
    rcases hk : M.kind c.q with _ | _ | _ | _ | _ <;> simp [crun, hk] at h <;>
      first | exact crun_halt x r _ _ h | (subst h; simp [hk])

theorem main_runs (w : List Bool) : ∃ o : List Bool,
    (∃ t ≤ 1000 * w.length + 1000, Runs (spec M) (.run .p0 (Function.update (fun _ => []) .inp w))
        (.done (Function.update (fun _ => []) .out o)) t) ∧
    (∀ c', crun M (splitSD w).1 (splitSD w).2 (initCfg M) = some c' →
      ∃ C : List Sym, (∀ i, (C[i]?).getD none = readT c'.work i) ∧ o = (encL C.reverse).reverse) := by
  rw [stk3_init]
  obtain ⟨t1, ht1, hp⟩ := parse_runs M w []
  have htr := tr_runs M ((splitSD w).1.reverse.map some) (splitSD w).2 []
  rw [List.append_nil] at hp
  have e : encL (((splitSD w).1.reverse.map some).reverse) ++ [] = encL ((splitSD w).1.map some) := by
    simp [List.map_reverse]
  rw [e] at htr
  obtain ⟨t3, ht3, hld⟩ := ld_runs M (splitSD w).2 (splitSD w).1
  obtain ⟨t4, ht4, q', S', hsim, hnone, hsome⟩ := sim_loop M (splitSD w).1 (splitSD w).2 (initCfg M) _ _
    (rep_init M (splitSD w).1 (splitSD w).2)
  have hall := ((hp.trans htr).trans hld).trans hsim
  have hsize := spec_size M _ _ _ hall
  rw [csize_init] at hsize
  have hx := splitSD_len w
  have hr := splitSD_len2 w
  simp only [List.length_map, List.length_reverse] at hsize
  rcases hc : crun M (splitSD w).1 (splitSD w).2 (initCfg M) with _ | c'
  · obtain ⟨rfl, _⟩ := hnone hc
    obtain ⟨t5, ht5, hcl⟩ := cleanup M S'
    refine ⟨S' .out, ⟨_, ?_, hall.trans hcl⟩, fun c' h => by cases h⟩
    simp only [csize, List.length_map, List.length_reverse] at hsize ht5 ⊢
    omega
  · obtain ⟨s', r', rfl, hR'⟩ := hsome c' hc
    have hk := crun_halt M _ _ _ _ hc
    obtain ⟨C, hC, t5, ht5, S'', hex, hout⟩ := ext_runs M _ _ c' S' s' hR' hk
    have hall2 := hall.trans hex
    have hsize2 := spec_size M _ _ _ hall2
    rw [csize_init] at hsize2
    simp only [List.length_map, List.length_reverse] at hsize2
    obtain ⟨t6, ht6, hcl⟩ := cleanup M S''
    have h7 := sum7_le (fun k => (S' k).length)
    refine ⟨S'' .out, ⟨_, ?_, hall2.trans hcl⟩, fun c'' h => ?_⟩
    · simp only [csize, List.length_map, List.length_reverse] at hsize hsize2 ht6 ⊢
      omega
    · cases h
      exact ⟨C, hC, hout⟩

end Fwd4.PtcS
