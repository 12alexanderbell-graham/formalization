import Fwd4.PtcA

/-! # W2, part 2: one simulated step of reader A's machine (run 2026-12-11T1228Z)

`TR f h L R`: the stacks `L`, `R` represent the tape `f` (cell `i` reads `f i`) with the head on cell
`h` (the head cell itself is kept in the control state). `Rep`: the stacks and head cells
represent a configuration, the input stack holds the coins still unread, the output stack is
empty. `sim_loop`: from a represented configuration that halts within `N` steps, the machine
reaches the clean-up phase within `7 N + 1` steps with the accept bit's string on the output
stack. -/

namespace Fwd4.PtcS
open Rev4

open ReaderLat4A StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[simp] theorem enc_len (c : Sym) : (enc c).length = 2 := rfl

theorem enc_eq (c : Sym) (l : List Bool) : enc c ++ l = c.isSome :: c.getD false :: l := rfl

@[simp] theorem cell_enc (c : Sym) : cell c.isSome (some (c.getD false)) = c := by
  cases c <;> rfl

@[simp] theorem encL_nil : encL [] = [] := rfl

@[simp] theorem encL_cons (c : Sym) (l : List Sym) : encL (c :: l) = enc c ++ encL l := by
  simp [encL]

theorem encL_append (a b : List Sym) : encL (a ++ b) = encL a ++ encL b := by
  simp [encL]

theorem lftL_congr (f g : ℕ → Sym) : ∀ h, (∀ i < h, f i = g i) → lftL f h = lftL g h
  | 0, _ => rfl
  | h + 1, H => by
    simp only [lftL]
    rw [H h (by omega), lftL_congr f g h (fun i hi => H i (by omega))]

theorem lftL_update (f : ℕ → Sym) (h h' : ℕ) (hh : h' ≤ h) (w : Sym) :
    lftL (Function.update f h w) h' = lftL f h' :=
  lftL_congr _ _ h' (fun i hi => Function.update_of_ne (by omega) _ _)

/-- Stacks `L`, `R` represent the tape `f` with the head on cell `h`. -/
def TR (f : ℕ → Sym) (h : ℕ) (Lt Rt : List Bool) : Prop :=
  Lt = encL (lftL f h) ∧ ∃ l : List Sym, Rt = encL l ∧ ∀ j, (l[j]?).getD none = f (h + 1 + j)

theorem nxt0 {Q : Type} (q : Q) s m : nxt 0 q s m = .mv 1 none q s m := rfl
theorem nxt1 {Q : Type} (q : Q) s m : nxt 1 q s m = .mv 2 none q s m := rfl
theorem nxt2 {Q : Type} (q : Q) s m : nxt 2 q s m = .run q s := rfl

variable (M : POTM)

/-- Moving tape `k` after writing `s k` on its head cell. -/
theorem mv_runs (k : Fin 3) (q : M.Q) (s : Fin 3 → Sym) (m : Fin 3 → Move) (S : Stk → List Bool)
    (f : ℕ → Sym) (h : ℕ) (hT : TR f h (S (.L k)) (S (.R k))) :
    ∃ t ≤ 2, ∃ (S' : Stk → List Bool) (v : Sym),
      Runs (spec M) (.run (.mv k none q s m) S) (.run (nxt k q (Function.update s k v) m) S') t ∧
      TR (Function.update f h (s k)) ((m k).apply h) (S' (.L k)) (S' (.R k)) ∧
      v = Function.update f h (s k) ((m k).apply h) ∧
      (∀ j, j ≠ .L k → j ≠ .R k → S' j = S j) := by
  obtain ⟨hL, l, hR, hl⟩ := hT
  rcases hm : m k with _ | _ | _
  · -- left
    cases h with
    | zero =>
      have hL0 : S (.L k) = [] := by simp [hL, lftL]
      refine ⟨1, by norm_num, Function.update S (.L k) (S (.L k)).tail, s k, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_eq_self]
        exact run_pop0 M (q := .mv k none q s m) (k := .inp) (by simp [rd', hm]) (by simp [hL0, δ', hm])
      · refine ⟨by simp [hL0, lftL, Move.apply], l, by simp [hR], fun j => ?_⟩
        rw [hl j, Move.apply, Function.update_of_ne (by omega)]
      · simp [Move.apply]
      · intro j h1 _; simp [Function.update_of_ne h1]
    | succ h' =>
      have hL1 : S (.L k) = (f h').isSome :: (f h').getD false :: encL (lftL f h') := by
        simp [hL, lftL, enc]
      have h1 := run_pop M (S := S) (j := .L k) (k := .R k) (l := enc (s k))
        (q := .mv k none q s m) (q' := .mv k (some (f h').isSome) q s m) (by simp [rd', hm]) (by simp [hL1, δ', hm])
        (by simp) (by simp)
      have h2 := run_pop0 M (S := Function.update (Function.update S (.L k) (S (.L k)).tail) (.R k)
          (enc (s k) ++ S (.R k))) (j := .L k) (k := .inp)
        (q := .mv k (some (f h').isSome) q s m) (q' := nxt k q (Function.update s k (f h')) m) (by simp [rd', hm]) (by simp [hL1, δ'])
      refine ⟨1 + 1, le_rfl, _, f h', h1.trans h2, ?_, ?_, ?_⟩
      · refine ⟨?_, s k :: l, ?_, fun j => ?_⟩
        · simp only [Move.apply, Nat.add_sub_cancel]
          rw [lftL_update f (h' + 1) h' (by omega)]
          simp [hL1]
        · simp [hR]
        · simp only [Move.apply, Nat.add_sub_cancel]
          cases j with
          | zero => simp
          | succ j =>
            simp only [List.getElem?_cons_succ]
            rw [hl j, Function.update_of_ne (by omega)]
            congr 1; omega
      · simp [Move.apply]
      · intro j h1 h2; simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · -- stay
    refine ⟨1, by norm_num, S, s k, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_eq_self]
      exact run_nopop0 M (q := .mv k none q s m) (k := .inp) (by simp [rd', hm]) (by simp [δ', hm])
    · refine ⟨?_, l, hR, fun j => ?_⟩
      · simp only [Move.apply]; rw [lftL_update f h h le_rfl]; exact hL
      · simp only [Move.apply]; rw [hl j, Function.update_of_ne (by omega)]
    · simp [Move.apply]
    · intro j _ _; rfl
  · -- right
    cases l with
    | nil =>
      have hR0 : S (.R k) = [] := by simp [hR]
      have h1 := run_pop M (S := S) (j := .R k) (k := .L k) (l := enc (s k))
        (q := .mv k none q s m) (q' := nxt k q (Function.update s k none) m) (by simp [rd', hm]) (by simp [hR0, δ', hm])
        (by simp) (by simp)
      refine ⟨1, by norm_num, _, none, h1, ?_, ?_, ?_⟩
      · refine ⟨?_, [], by simp [hR0], fun j => ?_⟩
        · simp only [Move.apply, lftL]
          rw [lftL_update f h h le_rfl]
          simp [hL, enc]
        · simp only [Move.apply]
          have := hl (j + 1)
          simp only [List.getElem?_nil, Option.getD_none] at this ⊢
          rw [this, Function.update_of_ne (by omega)]
          congr 1; omega
      · have := hl 0
        simp only [List.getElem?_nil, Option.getD_none] at this
        simp only [Move.apply]
        rw [Function.update_of_ne (by omega), ← this]
      · intro j h1 h2; simp [Function.update_of_ne h1, Function.update_of_ne h2]
    | cons c l' =>
      have hR1 : S (.R k) = c.isSome :: c.getD false :: encL l' := by simp [hR, enc]
      have h1 := run_pop M (S := S) (j := .R k) (k := .L k) (l := enc (s k))
        (q := .mv k none q s m) (q' := .mv k (some c.isSome) q s m) (by simp [rd', hm]) (by simp [hR1, δ', hm])
        (by simp) (by simp)
      have h2 := run_pop0 M (S := Function.update (Function.update S (.R k) (S (.R k)).tail) (.L k)
          (enc (s k) ++ S (.L k))) (j := .R k) (k := .inp)
        (q := .mv k (some c.isSome) q s m) (q' := nxt k q (Function.update s k c) m) (by simp [rd', hm]) (by simp [hR1, δ'])
      refine ⟨1 + 1, le_rfl, _, c, h1.trans h2, ?_, ?_, ?_⟩
      · refine ⟨?_, l', ?_, fun j => ?_⟩
        · simp only [Move.apply, lftL]
          rw [lftL_update f h h le_rfl]
          simp [hL, enc]
        · simp [hR1]
        · simp only [Move.apply]
          have := hl (j + 1)
          simp only [List.getElem?_cons_succ] at this
          rw [this, Function.update_of_ne (by omega)]
          congr 1; omega
      · have := hl 0
        simp only [List.getElem?_cons_zero, Option.getD_some] at this
        simp only [Move.apply]
        rw [Function.update_of_ne (by omega), ← this]
      · intro j h1 h2; simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem readT_writeT (t : List Sym) (i : ℕ) (s : Sym) :
    readT (writeT t i s) = Function.update (readT t) i s := by
  funext j
  unfold readT writeT
  split_ifs with h
  · rw [List.getElem?_set]
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [Function.update_of_ne hj, Ne.symm hj]
  · rw [Function.update_apply]
    have hlen : (t ++ List.replicate (i - t.length) none).length = i := by simp; omega
    split_ifs with hj
    · subst hj
      rw [List.getElem?_append_right (by omega), hlen]; simp
    · rcases Nat.lt_or_ge j i with hji | hji
      · rw [List.getElem?_append_left (by omega)]
        rcases Nat.lt_or_ge j t.length with hjt | hjt
        · rw [List.getElem?_append_left hjt]
        · rw [List.getElem?_append_right hjt, List.getElem?_replicate, List.getElem?_eq_none hjt]
          split_ifs <;> rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- The stacks and the head cells `s` represent the configuration `c` on input `x`, with coins
`r` left. -/
def Rep (x r : List Bool) (c : Cfg M) (S : Stk → List Bool) (s : Fin 3 → Sym) : Prop :=
  TR (fun i => x[i]?) c.inHead (S (.L 0)) (S (.R 0)) ∧ s 0 = x[c.inHead]? ∧
  TR (readT c.work) c.workHead (S (.L 1)) (S (.R 1)) ∧ s 1 = readT c.work c.workHead ∧
  TR (readT c.qry) c.qryHead (S (.L 2)) (S (.R 2)) ∧ s 2 = readT c.qry c.qryHead ∧
  S .inp = r ∧ S .out = []

theorem compute_runs (x r : List Bool) (c : Cfg M) (S : Stk → List Bool) (s : Fin 3 → Sym)
    (b : Bool) (hR : Rep M x (b :: r) c S s) (hk : M.kind c.q = .compute) :
    ∃ t ≤ 8, ∃ S' s', Runs (spec M) (.run (.run c.q s) S) (.run (.run (stepCompute M x c).q s') S') t ∧
      Rep M x r (stepCompute M x c) S' s' := by
  obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
  set S0 := Function.update S .inp r with hS0
  have hin0 : S0 .inp = r := by simp [S0]
  have hout0 : S0 .out = [] := by simp [S0, hout]
  replace hT0 : TR (fun i => x[i]?) c.inHead (S0 (.L 0)) (S0 (.R 0)) := by simpa [S0] using hT0
  replace hT1 : TR (readT c.work) c.workHead (S0 (.L 1)) (S0 (.R 1)) := by simpa [S0] using hT1
  replace hT2 : TR (readT c.qry) c.qryHead (S0 (.L 2)) (S0 (.R 2)) := by simpa [S0] using hT2
  rcases hd : M.delta c.q (s 0) (s 1) (s 2) with ⟨q', w, y, mi, mw, mq⟩
  have hsc : stepCompute M x c = ⟨q', mi.apply c.inHead, writeT c.work c.workHead w,
      mw.apply c.workHead, writeT c.qry c.qryHead y, mq.apply c.qryHead⟩ := by
    rw [hs0, hs1, hs2] at hd
    unfold stepCompute
    rw [hd]
  rw [hsc]
  have h0 : Runs (spec M) (.run (.run c.q s) S) (.run (.mv 0 none q' ![s 0, w, y] ![mi, mw, mq]) S0) 1 := by
    have := run_pop0 M (q := .run c.q s) (q' := SQ.mv 0 none q' ![s 0, w, y] ![mi, mw, mq]) (j := .inp) (k := .inp) (S := S) (by simp [rd', hk])
      (by simp [δ', hk, hd, hin])
    simpa [hin, S0] using this
  obtain ⟨t1, ht1, S1, v0, h1, hT0', hv0, hS1⟩ :=
    mv_runs M 0 q' ![s 0, w, y] ![mi, mw, mq] S0 (fun i => x[i]?) c.inHead hT0
  obtain ⟨t2, ht2, S2, v1, h2, hT1', hv1, hS2⟩ :=
    mv_runs M 1 q' (Function.update ![s 0, w, y] 0 v0) ![mi, mw, mq] S1 (readT c.work) c.workHead
      (by rw [hS1 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]; exact hT1)
  obtain ⟨t3, ht3, S3, v2, h3, hT2', hv2, hS3⟩ :=
    mv_runs M 2 q' (Function.update (Function.update ![s 0, w, y] 0 v0) 1 v1) ![mi, mw, mq] S2
      (readT c.qry) c.qryHead
      (by rw [hS2 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
        hS1 _ (by decide) (by decide), hS1 _ (by decide) (by decide)]; exact hT2)
  rw [nxt0] at h1
  rw [nxt1] at h2
  rw [nxt2] at h3
  refine ⟨1 + t1 + t2 + t3, by omega, S3,
    Function.update (Function.update (Function.update ![s 0, w, y] 0 v0) 1 v1) 2 v2,
    ((h0.trans h1).trans h2).trans h3, ?_⟩
  have e0 : Function.update (fun i => x[i]?) c.inHead (s 0) = fun i => x[i]? := by
    rw [hs0]; exact Function.update_eq_self _ _
  simp only [Matrix.cons_val_zero, e0] at hT0' hv0
  simp only [Matrix.cons_val_one, Matrix.head_cons, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
    at hT1' hv1
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] at hT2' hv2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS3 _ (by decide) (by decide), hS3 _ (by decide) (by decide),
      hS2 _ (by decide) (by decide), hS2 _ (by decide) (by decide)]
    exact hT0'
  · simp [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide), hv0]
  · rw [hS3 _ (by decide) (by decide), hS3 _ (by decide) (by decide), readT_writeT]
    exact hT1'
  · simp [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), hv1, readT_writeT]
  · rw [readT_writeT]; exact hT2'
  · simp [hv2, readT_writeT]
  · rw [hS3 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
      hS1 _ (by decide) (by decide)]; exact hin0
  · rw [hS3 _ (by decide) (by decide), hS2 _ (by decide) (by decide),
      hS1 _ (by decide) (by decide)]; exact hout0

theorem Rep_q (x r : List Bool) (c : Cfg M) (S : Stk → List Bool) (s : Fin 3 → Sym) (q : M.Q)
    (h : Rep M x r c S s) : Rep M x r { c with q := q } S s := h

/-- Reader A's machine run with the clock `r` (one tick per step), coins `false`, answers `false`:
the halted configuration, or `none` when the clock runs out first. -/
def crun (x : List Bool) : List Bool → Cfg M → Option (Cfg M)
  | [], c => match M.kind c.q with
    | .accept => some c
    | .reject => some c
    | _ => none
  | _ :: r, c => match M.kind c.q with
    | .accept => some c
    | .reject => some c
    | .compute => crun x r (stepCompute M x c)
    | .flip => crun x r { c with q := M.onFlip c.q false }
    | .query => crun x r { c with q := M.onAnswer c.q false }

theorem sim_loop (x : List Bool) : ∀ (r : List Bool) (c : Cfg M) (S : Stk → List Bool)
    (s : Fin 3 → Sym), Rep M x r c S s →
    ∃ t ≤ 8 * r.length + 1, ∃ (q' : SQ M.Q) (S' : Stk → List Bool),
      Runs (spec M) (.run (.run c.q s) S) (.run q' S') t ∧
      (crun M x r c = none → q' = .cl .inp ∧ S' .out = []) ∧
      (∀ c', crun M x r c = some c' → ∃ s' r', q' = .run c'.q s' ∧ Rep M x r' c' S' s')
  | [], c, S, s, hR => by
    have hin : S .inp = [] := hR.2.2.2.2.2.2.1
    have hout : S .out = [] := hR.2.2.2.2.2.2.2
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · refine ⟨1, by omega, .cl .inp, _, run_pop0 M (j := .inp) (k := .inp) (by simp [rd', hk])
        (by simp [δ', hk, hin]), fun _ => ⟨rfl, by simp [hout]⟩, fun c' h => ?_⟩
      simp [crun, hk] at h
    · refine ⟨1, by omega, .cl .inp, _, run_pop0 M (j := .inp) (k := .inp) (by simp [rd', hk])
        (by simp [δ', hk, hin]), fun _ => ⟨rfl, by simp [hout]⟩, fun c' h => ?_⟩
      simp [crun, hk] at h
    · refine ⟨1, by omega, .cl .inp, _, run_pop0 M (j := .inp) (k := .inp) (by simp [rd', hk])
        (by simp [δ', hk, hin]), fun _ => ⟨rfl, by simp [hout]⟩, fun c' h => ?_⟩
      simp [crun, hk] at h
    · refine ⟨0, by omega, _, S, Runs.refl _ _, fun h => by simp [crun, hk] at h, fun c' h => ?_⟩
      simp [crun, hk] at h; subst h; exact ⟨s, [], rfl, hR⟩
    · refine ⟨0, by omega, _, S, Runs.refl _ _, fun h => by simp [crun, hk] at h, fun c' h => ?_⟩
      simp [crun, hk] at h; subst h; exact ⟨s, [], rfl, hR⟩
  | b :: r, c, S, s, hR => by
    have hin : S .inp = b :: r := hR.2.2.2.2.2.2.1
    rcases hk : M.kind c.q with _ | _ | _ | _ | _
    · -- compute
      obtain ⟨t, ht, S', s', h1, hR'⟩ := compute_runs M x r c S s b hR hk
      obtain ⟨t', ht', q', S'', h2, hn, hs⟩ := sim_loop x r _ S' s' hR'
      have e : crun M x (b :: r) c = crun M x r (stepCompute M x c) := by simp [crun, hk]
      refine ⟨t + t', by simp; omega, q', S'', h1.trans h2, by rw [e]; exact hn, by rw [e]; exact hs⟩
    · -- flip
      have h1 : Runs (spec M) (.run (.run c.q s) S)
          (.run (.run (M.onFlip c.q false) s) (Function.update S .inp (S .inp).tail)) 1 :=
        run_pop0 M (k := .inp) (by simp [rd', hk]) (by simp [δ', hk, hin])
      have hR' : Rep M x r { c with q := M.onFlip c.q false }
          (Function.update S .inp (S .inp).tail) s := by
        obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
        refine ⟨?_, hs0, ?_, hs1, ?_, hs2, ?_, ?_⟩ <;> simp [hT0, hT1, hT2, hin, hout]
      obtain ⟨t', ht', q', S'', h2, hn, hs⟩ := sim_loop x r _ _ s hR'
      have e : crun M x (b :: r) c = crun M x r { c with q := M.onFlip c.q false } := by
        simp [crun, hk]
      refine ⟨1 + t', by simp; omega, q', S'', h1.trans h2, by rw [e]; exact hn, by rw [e]; exact hs⟩
    · -- query
      have h1 : Runs (spec M) (.run (.run c.q s) S)
          (.run (.run (M.onAnswer c.q false) s) (Function.update S .inp (S .inp).tail)) 1 :=
        run_pop0 M (k := .inp) (by simp [rd', hk]) (by simp [δ', hk, hin])
      have hR' : Rep M x r { c with q := M.onAnswer c.q false }
          (Function.update S .inp (S .inp).tail) s := by
        obtain ⟨hT0, hs0, hT1, hs1, hT2, hs2, hin, hout⟩ := hR
        refine ⟨?_, hs0, ?_, hs1, ?_, hs2, ?_, ?_⟩ <;> simp [hT0, hT1, hT2, hin, hout]
      obtain ⟨t', ht', q', S'', h2, hn, hs⟩ := sim_loop x r _ _ s hR'
      have e : crun M x (b :: r) c = crun M x r { c with q := M.onAnswer c.q false } := by
        simp [crun, hk]
      refine ⟨1 + t', by simp; omega, q', S'', h1.trans h2, by rw [e]; exact hn, by rw [e]; exact hs⟩
    · refine ⟨0, by omega, _, S, Runs.refl _ _, fun h => by simp [crun, hk] at h, fun c' h => ?_⟩
      simp [crun, hk] at h; subst h; exact ⟨s, b :: r, rfl, hR⟩
    · refine ⟨0, by omega, _, S, Runs.refl _ _, fun h => by simp [crun, hk] at h, fun c' h => ?_⟩
      simp [crun, hk] at h; subst h; exact ⟨s, b :: r, rfl, hR⟩

end Fwd4.PtcS
