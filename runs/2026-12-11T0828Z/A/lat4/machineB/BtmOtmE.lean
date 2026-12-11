import Machine4.BtmOtmD

/-!
# Writer O, part E: the boundary step, the turn-around (halt or turn), the last step (step, flip, ask), the
sweeps as runs, and the macro step (run 2026-12-11T0828Z; adapted from run 2026-12-11T0428Z's `OneTapeE.lean`)

`macroStep`: from a boundary configuration, at most `2 (3K+1) Jc + 1` deterministic steps of `toOTM` lead to a
configuration whose successor corresponds to the `BTM`'s successor (`NRel2 Rep`): the same halting output, a
represented successor, represented coin successors, or the same query word with represented answer successors.
-/

noncomputable section

namespace Machine4
namespace BO

open ReaderLat4A (Move)

attribute [local instance] moveDecEq

/-- A successor of a `BTM` configuration and a successor of a configuration of reader B's machine, related. -/
def NRel2 {C D : Type} (R : C → ReaderLat4B.Cfg D → Prop) : BNext C → ReaderLat4B.Next D → Prop
  | .halted b, .halted b' => b = b'
  | .det c, .det d => R c d
  | .coin f, .coin g => ∀ b, R (f b) (g b)
  | .ask u f, .ask u' g => u = u' ∧ ∀ b, R (f b) (g b)
  | _, _ => False

variable {M : BTM Bool} {w : List BSym}

theorem btm_next_eq (c : M.Cfg) :
    M.next w c = match dact w c with
      | .halt b => .halted b
      | .step q' wv b mi mq =>
          .det { st := q', ip := c.ip + mi.val, work := fun i => wr (c.work i) (c.wh i) (wv i).1,
                 wh := fun i => (wv i).2.apply (c.wh i), qt := Function.update c.qt c.qp b, qp := c.qp + mq.val }
      | .flip k => .coin (fun b => { c with st := k b })
      | .ask k => .ask (ReaderLat4B.wordFrom c.qt)
          (fun b => { c with st := k b, qt := fun _ => ReaderLat4B.Sym.blank, qp := 0 }) := by
  unfold BTM.next dact symOf
  rcases M.δ c.st (ReaderLat4B.inputTape w c.ip) (fun i => rd (c.work i) (c.wh i)) (c.qt c.qp) with
    _ | _ | _ | _ <;> rfl

/-- The first step of a simulated step. -/
theorem bstep {c : M.Cfg} {c' : OCfg M} (hR : Rep c c') :
    ∃ c1, ReaderLat4B.next (toOTM M) w c' = .det c1 ∧ RInv c (view c'.work) 0 0 c1 := by
  obtain ⟨hq, hin, hwh, hqt, hqp, hT⟩ := hR
  have hwh' : c'.wp = (((3 * M.K + 1) * 0 + 0 : ℕ) : ℤ) := by rw [hwh]; simp
  have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * 0 + 0)) (c'.qt c'.qp) =
      .step (St.rd c.st ⟨0, by omega⟩ true none (fun _ => .nf) (fun _ => none) (fun _ => false))
        (enc (view c'.work ((3 * M.K + 1) * 0 + 0))) (c'.qt c'.qp) .stay .stay .stay := by
    rw [hq]; rfl
  refine ⟨_, otm_step w c' hwh' hd, ?_⟩
  have hstg : stgAt c 0 0 = fun _ => .nf := funext fun i => stgAt_nf (by omega)
  refine ⟨by omega, by simp only [add_stay]; exact hin, by simp only [Function.update_eq_self]; exact hqt,
    by simp only [add_stay]; exact hqp, by simp only [add_stay]; exact hwh', ?_, ⟨0, by omega⟩, none,
    fun _ => none, fun _ => false, rfl, ?_, by intro h; omega, by intro i h; simp only [lexlt] at h; omega⟩
  · intro j' r' hr'
    simp only
    rw [hwh', view_upd, if_neg (show ¬ lexlt j' r' 0 0 by simp only [lexlt]; omega)]
    split_ifs with h
    · rw [h]
    · rfl
  · rw [hstg]; rfl

theorem rrun {c : M.Cfg} {f0 : ℕ → Option Bool} (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) :
    ∀ (n j r : ℕ) (c' : OCfg M), RInv c f0 j r c' →
      (3 * M.K + 1) * j + r + n ≤ (3 * M.K + 1) * Jc c →
      ∃ j2 r2 c'', CRun (toOTM M) w n c' c'' ∧
        (3 * M.K + 1) * j2 + r2 = (3 * M.K + 1) * j + r + n ∧ RInv c f0 j2 r2 c'' := by
  intro n
  induction n with
  | zero => intro j r c' hI _; exact ⟨j, r, c', rfl, rfl, hI⟩
  | succ n ih =>
    intro j r c' hI hle
    have hr := hI.1
    have hj : j < Jc c := by
      have := (lex_iff (K := M.K) (j := j) (r := r) (j' := Jc c) (r' := 0) hr (by omega)).2 (by omega)
      rcases this with h | ⟨_, h⟩
      · exact h
      · omega
    obtain ⟨c1, hn, j2, r2, hr2, hpos, hI2⟩ := rstep w hT hI hj
    obtain ⟨j3, r3, c'', hrun, hpos3, hI3⟩ := ih j2 r2 _ hI2 (by omega)
    exact ⟨j3, r3, c'', ⟨c1, hn, hrun⟩, by omega, hI3⟩

theorem lrun {c : M.Cfg} {f0 : ℕ → Option Bool} (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) :
    ∀ (n j r : ℕ) (c' : OCfg M), LInv w c f0 j r c' → n ≤ (3 * M.K + 1) * j + r →
      ∃ j2 r2 c'', CRun (toOTM M) w n c' c'' ∧
        (3 * M.K + 1) * j2 + r2 + n = (3 * M.K + 1) * j + r ∧ LInv w c f0 j2 r2 c'' := by
  intro n
  induction n with
  | zero => intro j r c' hI _; exact ⟨j, r, c', rfl, rfl, hI⟩
  | succ n ih =>
    intro j r c' hI hle
    have h00 : ¬ (j = 0 ∧ r = 0) := by
      rintro ⟨rfl, rfl⟩; simp at hle
    obtain ⟨c1, hn, j2, r2, hr2, hpos, hI2⟩ := lstep hT hI h00
    obtain ⟨j3, r3, c'', hrun, hpos3, hI3⟩ := ih j2 r2 _ hI2 (by omega)
    exact ⟨j3, r3, c'', ⟨c1, hn, hrun⟩, by omega, hI3⟩

/-- The turn-around: `M.δ` is evaluated on the collected symbols. -/
theorem rturn_pd {c : M.Cfg} {f0 : ℕ → Option Bool} {c' : OCfg M} (hI : RInv c f0 (Jc c) 0 c') :
    pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * Jc c + 0)) (c'.qt c'.qp) =
      turnAct M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (zOf c) (f0 ((3 * M.K + 1) * Jc c + 0))
        (c.qt c.qp) := by
  obtain ⟨hr, hin, hqt, hqp, hwh, htape, rr, buf, sym, z, hrr, hq, hbuf, hsym⟩ := hI
  have hJ := Jc_pos c
  have hsw : view c'.work ((3 * M.K + 1) * Jc c + 0) = f0 ((3 * M.K + 1) * Jc c + 0) := by
    rw [htape _ _ hr, if_neg (by simp only [lexlt]; omega)]
  have hcond : (∀ i, stgAt c (Jc c) 0 i = .done) ∧ decide (Jc c = 0) = false := by
    refine ⟨fun i => ?_, by simp; omega⟩
    have := Jc_ge c i
    exact stgAt_done (by omega) (by omega) (by omega)
  have hsym' : sym = symOf c :=
    funext fun i => (hsym i (by have := Jc_ge c i; simp only [lexlt]; omega)).1
  have hz : z = zOf c :=
    funext fun i => (hsym i (by have := Jc_ge c i; simp only [lexlt]; omega)).2
  rw [hq, hsw]
  simp only [pdelta, hrr, roleOf_zero]
  rw [if_pos hcond, hsym', hz, hin, hqt, hqp]

theorem rhalt {c : M.Cfg} {f0 : ℕ → Option Bool} {c' : OCfg M} (hI : RInv c f0 (Jc c) 0 c') {b : Bool}
    (hda : dact w c = .halt b) : ReaderLat4B.next (toOTM M) w c' = .halted b := by
  refine otm_halt w c' hI.2.2.2.2.1 ?_
  rw [rturn_pd hI]
  unfold turnAct
  rw [show M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) = dact w c from rfl, hda]

theorem rturn {c : M.Cfg} {f0 : ℕ → Option Bool} {c' : OCfg M} (hI : RInv c f0 (Jc c) 0 c')
    (hnh : ∀ b, dact w c ≠ .halt b) :
    ∃ c1, ReaderLat4B.next (toOTM M) w c' = .det c1 ∧ LInv w c f0 (Jc c - 1) (3 * M.K) c1 := by
  have hI' := hI
  obtain ⟨hr, hin, hqt, hqp, hwh, htape, rr, buf, sym, z, hrr, hq, hbuf, hsym⟩ := hI
  have hJ := Jc_pos c
  have hpend : (fun _ => false) = pendAt w c (Jc c - 1) (3 * M.K) := by
    funext i
    have := Jc_ge c i
    have := i.2
    cases hm : mvOf w c i with
    | left => rw [pendAt_of_left hm]; symm; rw [decide_eq_false_iff_not]; omega
    | stay => rw [pendAt_of_stay hm]
    | right => rw [pendAt_of_right hm]; symm; rw [decide_eq_false_iff_not]; omega
  have hwf : false = wfAt c (Jc c - 1) (3 * M.K) := by
    unfold wfAt
    symm
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i' h; have := i'.2; omega
  have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * Jc c + 0))
      (c'.qt c'.qp) =
      .step (St.lf c.st (symOf c) (zOf c) (pendAt w c (Jc c - 1) (3 * M.K)) (wfAt c (Jc c - 1) (3 * M.K))
        (rlast M.K)) (enc (f0 ((3 * M.K + 1) * Jc c + 0))) (c'.qt c'.qp) .stay .left .stay := by
    rw [rturn_pd hI', ← hpend, ← hwf, hqt, hqp]
    unfold turnAct
    rw [show M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) = dact w c from rfl]
    cases hda : dact w c with
    | halt b => exact absurd hda (hnh b)
    | _ => rfl
  refine ⟨_, otm_step w c' hwh hd, ?_⟩
  have hsw : view c'.work ((3 * M.K + 1) * Jc c + 0) = f0 ((3 * M.K + 1) * Jc c + 0) := by
    rw [htape _ _ hr, if_neg (by simp only [lexlt]; omega)]
  have hm : (3 * M.K + 1) * Jc c = (3 * M.K + 1) * (Jc c - 1) + (3 * M.K + 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨by omega, by omega, by simp only [add_stay]; exact hin,
    by simp only [Function.update_eq_self]; exact hqt, by simp only [add_stay]; exact hqp, ?_, ?_, rlast M.K, rfl, rfl⟩
  · simp only; rw [hwh]; exact cast_left (by omega)
  · intro j' r' hr'
    simp only
    rw [hwh, view_upd]
    by_cases he : (3 * M.K + 1) * j' + r' = (3 * M.K + 1) * Jc c + 0
    · rw [if_pos he]
      obtain ⟨e1, e2⟩ := (pos_inj hr' hr).1 he
      subst e1 e2
      rw [if_pos (show lexlt (Jc c - 1) (3 * M.K) (Jc c) 0 by simp only [lexlt]; omega), T2,
        if_neg (show ¬ Jc c < Jc c by omega)]
    · rw [if_neg he, htape j' r' hr']
      by_cases hj' : j' < Jc c
      · rw [if_pos (by simp only [lexlt]; omega), if_neg (by simp only [lexlt]; omega), T1, if_pos hj']
      · have : lexlt (Jc c - 1) (3 * M.K) j' r' := by simp only [lexlt]; omega
        rw [if_neg (by simp only [lexlt]; omega), if_pos this, T2, if_neg hj']

/-- The cells after the left sweep represent the new tapes and heads. -/
theorem lend_tape {c : M.Cfg} {f0 : ℕ → Option Bool} {c' : OCfg M}
    (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) (hI : LInv w c f0 0 0 c') :
    TapeRep M.K (fun i j => if j = c.wh i then wsOf w c i else rd (c.work i) j) (hN w c) (view c'.work) := by
  obtain ⟨hr, hj, hin, hqt, hqp, hwh, htape, rr, hrr, hq⟩ := hI
  have hfin : ∀ j' r', r' < 3 * M.K + 1 → view c'.work ((3 * M.K + 1) * j' + r') = T2 w c f0 j' r' := by
    intro j' r' hr'
    rw [htape j' r' hr']
    by_cases h0 : j' = 0 ∧ r' = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [if_neg (by simp [lexlt])]
      simp [T1, T2, hj, f1, f2, roleOf_zero]
    · rw [if_pos (by simp only [lexlt]; omega)]
  refine ⟨fun i j' => ?_, fun i j' => ?_, fun i j' => ?_, fun j' hj' => ?_⟩
  · show _ = if j' = c.wh i then wsOf w c i else rd (c.work i) j'
    rw [hfin _ _ (by omega)]
    have hge := Jc_ge c i
    unfold T2
    split_ifs with h1 h2 h2
    · simp [f2, roleOf_d, h2]
    · simp only [f2, roleOf_d, h2, if_false]; exact hT.1 i j'
    · exfalso; omega
    · exact hT.1 i j'
  · rw [hfin _ _ (by omega)]
    have hge := Jc_ge c i
    have hle := hN_le (w := w) c i
    unfold T2
    split_ifs with h1
    · simp [f2, roleOf_a]
    · rw [hT.2.1 i j']
      constructor <;> intro h <;> omega
  · rw [hfin _ _ (by omega)]
    unfold T2
    split_ifs with h1
    · simp only [f2, roleOf_c]
      split_ifs
      · simp
      · exact hT.2.2.1 i j'
    · exact hT.2.2.1 i j'
  · rw [hfin _ _ (by omega)]
    unfold T2
    split_ifs with h1
    · simp [f2, roleOf_zero, hj']
    · exact hT.2.2.2 j' hj'

theorem tapeRep_congr {K : ℕ} {tp tp' : Fin K → ℕ → Option Bool} {hd hd' : Fin K → ℕ} {f f' : ℕ → Option Bool}
    (h : TapeRep K tp hd f) (h1 : tp = tp') (h2 : hd = hd') (h3 : f = f') : TapeRep K tp' hd' f' := by
  subst h1 h2 h3; exact h

/-- The last step of a simulated step (at cell 0): the action is done. -/
theorem lend {c : M.Cfg} {f0 : ℕ → Option Bool} {c' : OCfg M}
    (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) (hI : LInv w c f0 0 0 c')
    (hnh : ∀ b, dact w c ≠ .halt b) :
    NRel2 Rep (M.next w c) (ReaderLat4B.next (toOTM M) w c') := by
  have hTn := lend_tape hT hI
  have hsw := hsw_L hI
  obtain ⟨hr, hj, hin, hqt, hqp, hwh, htape, rr, hrr, hq⟩ := hI
  have hsw' : view c'.work ((3 * M.K + 1) * 0 + 0) = some true := by rw [hsw]; simp [f1, roleOf_zero]
  have hpd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * 0 + 0)) (c'.qt c'.qp) =
      endAct M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (some true) (c.qt c.qp) := by
    rw [hq, hsw', hin, hqt, hqp]
    simp only [pdelta, hrr, roleOf_zero, ↓reduceIte]
  have hwp0 : c'.wp = 0 := by rw [hwh]; simp
  have hview : view (Function.update c'.work c'.wp (enc (some true))) = view c'.work := by
    funext n
    rw [hwh, view_upd]
    split_ifs with h
    · rw [h, hsw']
    · rfl
  rw [btm_next_eq]
  unfold endAct at hpd
  rw [show M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) = dact w c from rfl] at hpd
  have hws : wsOf w c = lfWs M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) := rfl
  have hmv : mvOf w c = lfMv M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (zOf c) (c.qt c.qp) := rfl
  unfold lfWs at hws
  unfold lfMv at hmv
  rw [show M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) = dact w c from rfl] at hws hmv
  cases hda : dact w c with
  | halt b => exact absurd hda (hnh b)
  | step q' wv b mi mq =>
    rw [hda] at hpd hws hmv
    rw [otm_step w c' hwh hpd]
    refine ⟨rfl, by simp only; rw [hin], by simp only [add_stay]; exact hwp0, by simp only; rw [hqt, hqp],
      by simp only; rw [hqp], ?_⟩
    refine tapeRep_congr hTn ?_ ?_ hview.symm
    · funext i j; simp only; rw [rd_wr, hws]; rfl
    · funext i
      simp only [hN, hmv, actMv, zOf]
      exact eff_apply _ _
  | flip k =>
    rw [hda] at hpd hws hmv
    rw [otm_flip w c' hwh hpd]
    intro b
    refine ⟨rfl, hin, hwp0, hqt, hqp, ?_⟩
    refine tapeRep_congr hTn ?_ ?_ rfl
    · funext i j; simp only [hws, actWs, symOf]; split_ifs with h <;> simp [h]
    · funext i; simp only [hN, hmv, actMv, Move.apply]
  | ask k =>
    rw [hda] at hpd hws hmv
    rw [otm_ask w c' hwh hpd]
    refine ⟨by rw [hqt], fun b => ⟨rfl, hin, hwp0, rfl, rfl, ?_⟩⟩
    refine tapeRep_congr hTn ?_ ?_ rfl
    · funext i j; simp only [hws, actWs, symOf]; split_ifs with h <;> simp [h]
    · funext i; simp only [hN, hmv, actMv, Move.apply]

/-- The macro step: at most `2 (3K+1) Jc + 1` deterministic steps, then a successor corresponding to `M`'s. -/
theorem macroStep {c : M.Cfg} {c' : OCfg M} (hR : Rep c c') :
    ∃ n d, n + 1 ≤ 2 * ((3 * M.K + 1) * Jc c) + 2 ∧ CRun (toOTM M) w n c' d ∧
      NRel2 Rep (M.next w c) (ReaderLat4B.next (toOTM M) w d) := by
  have hT : TapeRep M.K (fun i => rd (c.work i)) c.wh (view c'.work) := hR.2.2.2.2.2
  obtain ⟨c1, hn1, hI1⟩ := bstep (w := w) hR
  obtain ⟨j2, r2, c2, hrun2, hpos2, hI2⟩ :=
    rrun (w := w) hT ((3 * M.K + 1) * Jc c) 0 0 _ hI1 (by simp)
  have hr2 := hI2.1
  obtain ⟨hj2, hr2'⟩ : j2 = Jc c ∧ r2 = 0 := (pos_inj hr2 (by omega)).1 (by simp at hpos2; omega)
  subst hj2 hr2'
  have h1 : CRun (toOTM M) w 1 c' c1 := CRun.one hn1
  by_cases hh : ∃ b, dact w c = .halt b
  · obtain ⟨b, hda⟩ := hh
    refine ⟨1 + (3 * M.K + 1) * Jc c, c2, by omega, h1.trans hrun2, ?_⟩
    rw [btm_next_eq, rhalt hI2 hda, hda]
    rfl
  · have hnh : ∀ b, dact w c ≠ .halt b := fun b h => hh ⟨b, h⟩
    obtain ⟨c3, hn3, hI3⟩ := rturn hI2 hnh
    have hJ := Jc_pos c
    have hm : (3 * M.K + 1) * Jc c = (3 * M.K + 1) * (Jc c - 1) + (3 * M.K + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    obtain ⟨j4, r4, c4, hrun4, hpos4, hI4⟩ :=
      lrun hT ((3 * M.K + 1) * (Jc c - 1) + 3 * M.K) _ _ _ hI3 le_rfl
    have hr4 := hI4.1
    have hz : (3 * M.K + 1) * j4 + r4 = 0 := by omega
    have hj4 : j4 = 0 := by
      rcases Nat.eq_zero_or_pos j4 with h | h
      · exact h
      · have := Nat.mul_le_mul_left (3 * M.K + 1) h; omega
    have hr4' : r4 = 0 := by subst hj4; omega
    subst hj4 hr4'
    refine ⟨1 + (3 * M.K + 1) * Jc c + 1 + ((3 * M.K + 1) * (Jc c - 1) + 3 * M.K), c4, by omega,
      ((h1.trans hrun2).trans (CRun.one hn3)).trans hrun4, ?_⟩
    exact lend hT hI4 hnh

end BO
end Machine4
