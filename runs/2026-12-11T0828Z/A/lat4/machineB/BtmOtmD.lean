import Machine4.BtmOtmC

/-!
# Writer O, part D: the left sweep (run 2026-12-11T0828Z; adapted from run 2026-12-11T0428Z's `OneTapeD.lean`)

The left sweep writes `wsOf w c` and moves the head marks by `mvOf w c`, both computed from the action
`M.δ c.st s sym sq` (`lfWs`, `lfMv`): for a `step`, its symbols and effective moves; otherwise the scanned symbols
and no moves.
-/

noncomputable section

namespace Machine4
namespace BO

open ReaderLat4A (Move)

attribute [local instance] moveDecEq

variable {M : BTM Bool} (w : List BSym)

/-- The scanned work symbols. -/
def symOf (c : M.Cfg) : Fin M.K → Option Bool := fun i => rd (c.work i) (c.wh i)

/-- The cell-0 flags of the heads. -/
def zOf (c : M.Cfg) : Fin M.K → Bool := fun i => decide (c.wh i = 0)

/-- The action of `M` at `c`. -/
def dact (c : M.Cfg) : BAct Bool M.K M.Q := M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp)

/-- The symbols written by the left sweep. -/
def wsOf (c : M.Cfg) : Fin M.K → Option Bool := lfWs M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp)

/-- The head moves performed by the left sweep. -/
def mvOf (c : M.Cfg) : Fin M.K → Move := lfMv M c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (zOf c) (c.qt c.qp)

/-- The new head position of tape `i`. -/
def hN (c : M.Cfg) (i : Fin M.K) : ℕ := (mvOf w c i).apply (c.wh i)

variable {w}

theorem mvOf_left {c : M.Cfg} {i : Fin M.K} (h : mvOf w c i = .left) : c.wh i ≠ 0 := by
  unfold mvOf lfMv at h
  cases hd : M.δ c.st (ReaderLat4B.inputTape w c.ip) (symOf c) (c.qt c.qp) with
  | step q' wv b mi mq =>
    rw [hd] at h
    simp only [actMv] at h
    have := (eff_left h).2
    simpa [zOf] using this
  | halt b => rw [hd] at h; simp [actMv] at h
  | flip k => rw [hd] at h; simp [actMv] at h
  | ask k => rw [hd] at h; simp [actMv] at h

theorem hN_le (c : M.Cfg) (i : Fin M.K) : hN w c i ≤ c.wh i + 1 := by
  unfold hN
  cases mvOf w c i <;> simp only [Move.apply] <;> omega

/-- The pending flag of tape `i` (a head mark to be set at the next head-mark cell of tape `i`). -/
def pendAt (w : List BSym) (c : M.Cfg) (j r : ℕ) (i : Fin M.K) : Bool :=
  match mvOf w c i with
  | .right => decide (j = c.wh i + 1 ∧ r = 3 * i.1 + 2)
  | .left => decide ((c.wh i - 1 < j ∨ (c.wh i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
      (j < c.wh i ∨ (j = c.wh i ∧ r < 3 * i.1 + 2)))
  | .stay => false

/-- The write flag (the next cell is the symbol cell under a head). -/
def wfAt (c : M.Cfg) (j r : ℕ) : Bool := decide (∃ i : Fin M.K, r = 3 * i.1 + 1 ∧ j = c.wh i)

/-- The cells after the left sweep, on the swept region. -/
def f2 (w : List BSym) (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) : Option Bool :=
  match roleOf M.K r with
  | .flag => some (decide (j = 0))
  | .d i => if j = c.wh i then wsOf w c i else f0 ((3 * M.K + 1) * j + r)
  | .a i => some (decide (hN w c i = j))
  | .c i => if j = c.wh i + 1 then some false else f0 ((3 * M.K + 1) * j + r)

def T1 (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) : Option Bool :=
  if j < Jc c then f1 c f0 j r else f0 ((3 * M.K + 1) * j + r)

def T2 (w : List BSym) (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) : Option Bool :=
  if j < Jc c then f2 w c f0 j r else f0 ((3 * M.K + 1) * j + r)

/-- The invariant of the left sweep, about to process cell `(j, r)`. -/
def LInv (w : List BSym) (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) (c' : OCfg M) : Prop :=
  r < 3 * M.K + 1 ∧ j < Jc c ∧ c'.ip = c.ip ∧ c'.qt = c.qt ∧ c'.qp = c.qp ∧
  c'.wp = (((3 * M.K + 1) * j + r : ℕ) : ℤ) ∧
  (∀ j' r', r' < 3 * M.K + 1 → view c'.work ((3 * M.K + 1) * j' + r') =
     if lexlt j r j' r' then T2 w c f0 j' r' else T1 c f0 j' r') ∧
  ∃ rr : Fin (3 * M.K + 1), rr.1 = r ∧
    c'.st = St.lf c.st (symOf c) (zOf c) (pendAt w c j r) (wfAt c j r) rr

theorem ladv {c : M.Cfg} {f0 : ℕ → Option Bool} {j r j2 r2 : ℕ} {c' : OCfg M}
    (hI : LInv w c f0 j r c') (hr2 : r2 < 3 * M.K + 1)
    (hpos : (3 * M.K + 1) * j2 + r2 + 1 = (3 * M.K + 1) * j + r)
    (rr2 : Fin (3 * M.K + 1)) (hrr : rr2.1 = r2)
    (pend' : Fin M.K → Bool) (wf' : Bool) (wv : Option Bool)
    (hwv : wv = f2 w c f0 j r) (hpend : pend' = pendAt w c j2 r2) (hwf : wf' = wfAt c j2 r2) :
    LInv w c f0 j2 r2 ⟨St.lf c.st (symOf c) (zOf c) pend' wf' rr2,
      c'.ip + ReaderLat4B.Mv.stay.val, Function.update c'.work c'.wp (enc wv),
      c'.wp + ReaderLat4B.Mv.left.val, Function.update c'.qt c'.qp (c'.qt c'.qp),
      c'.qp + ReaderLat4B.Mv.stay.val⟩ := by
  obtain ⟨hr, hj, hin, hqt, hqp, hwh, htape, -⟩ := hI
  have hj2 : j2 ≤ j := by
    by_contra h
    have := (lex_iff (K := M.K) (j := j) (r := r) (j' := j2) (r' := r2) hr hr2).1 (Or.inl (by omega))
    omega
  refine ⟨hr2, by omega, ?_, ?_, ?_, ?_, ?_, rr2, hrr, ?_⟩
  · simp only [add_stay]; exact hin
  · simp only [Function.update_eq_self]; exact hqt
  · simp only [add_stay]; exact hqp
  · simp only; rw [hwh]; exact cast_left hpos
  · intro j' r' hr'
    simp only
    rw [hwh, view_upd]
    by_cases he : (3 * M.K + 1) * j' + r' = (3 * M.K + 1) * j + r
    · obtain ⟨e1, e2⟩ := (pos_inj hr' hr).1 he
      rw [if_pos he, if_pos ((lex_iff hr2 hr').2 (by omega)), e1, e2, hwv, T2, if_pos hj]
    · rw [if_neg he, htape j' r' hr']
      have : lexlt j2 r2 j' r' ↔ lexlt j r j' r' := by
        rw [lex_iff hr2 hr', lex_iff hr hr']; iffomega
      simp only [this]
  · rw [hpend, hwf]

theorem hsw_L {c : M.Cfg} {f0 : ℕ → Option Bool} {j r : ℕ} {c' : OCfg M}
    (hI : LInv w c f0 j r c') : view c'.work ((3 * M.K + 1) * j + r) = f1 c f0 j r := by
  obtain ⟨hr, hj, hin, hqt, hqp, hwh, htape, -⟩ := hI
  rw [htape j r hr, if_neg (by simp only [lexlt]; omega), T1, if_pos hj]

macro "decomega" : tactic =>
  `(tactic| (constructor <;> intro h <;> first | rfl | omega | (exfalso; omega) | (cases h)))

theorem pendAt_of_right {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf w c i = .right) :
    pendAt w c j r i = decide (j = c.wh i + 1 ∧ r = 3 * i.1 + 2) := by
  unfold pendAt; rw [h]

theorem pendAt_of_left {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf w c i = .left) :
    pendAt w c j r i = decide ((c.wh i - 1 < j ∨ (c.wh i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
      (j < c.wh i ∨ (j = c.wh i ∧ r < 3 * i.1 + 2))) := by
  unfold pendAt; rw [h]

theorem pendAt_of_stay {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf w c i = .stay) :
    pendAt w c j r i = false := by
  unfold pendAt; rw [h]

theorem pendAt_congr {c : M.Cfg} {j r j' r' : ℕ} {i : Fin M.K}
    (hR : (j = c.wh i + 1 ∧ r = 3 * i.1 + 2) ↔ (j' = c.wh i + 1 ∧ r' = 3 * i.1 + 2))
    (hL : c.wh i ≠ 0 →
      (((c.wh i - 1 < j ∨ (c.wh i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
        (j < c.wh i ∨ (j = c.wh i ∧ r < 3 * i.1 + 2))) ↔
       ((c.wh i - 1 < j' ∨ (c.wh i - 1 = j' ∧ 3 * i.1 + 2 ≤ r')) ∧
        (j' < c.wh i ∨ (j' = c.wh i ∧ r' < 3 * i.1 + 2))))) :
    pendAt w c j r i = pendAt w c j' r' i := by
  cases hm : mvOf w c i with
  | left => rw [pendAt_of_left hm, pendAt_of_left hm, decide_eq_decide]; exact hL (mvOf_left hm)
  | stay => rw [pendAt_of_stay hm, pendAt_of_stay hm]
  | right => rw [pendAt_of_right hm, pendAt_of_right hm, decide_eq_decide]; exact hR

theorem f2_a {c : M.Cfg} {f0 : ℕ → Option Bool} {j : ℕ} (i : Fin M.K) :
    f2 w c f0 j (3 * i.1 + 2) = some (decide ((mvOf w c i).apply (c.wh i) = j)) := by
  simp only [f2, roleOf_a, hN]
  congr

theorem lstep {c : M.Cfg} {f0 : ℕ → Option Bool} {j r : ℕ} {c' : OCfg M}
    (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) (hI : LInv w c f0 j r c') (h00 : ¬ (j = 0 ∧ r = 0)) :
    ∃ c1, ReaderLat4B.next (toOTM M) w c' = .det c1 ∧
    ∃ j2 r2, r2 < 3 * M.K + 1 ∧ (3 * M.K + 1) * j2 + r2 + 1 = (3 * M.K + 1) * j + r ∧
      LInv w c f0 j2 r2 c1 := by
  have hI' := hI
  have hsw := hsw_L hI
  obtain ⟨hr, hj, hin, hqt, hqp, hwh, htape, rr, hrr, hq⟩ := hI
  rcases role_cases hr with h0 | ⟨i, h1 | h2 | h3⟩
  · -- the flag cell of super-cell j > 0
    subst h0
    have hj0 : j ≠ 0 := by omega
    have hsw' : view c'.work ((3 * M.K + 1) * j + 0) = some false := by
      rw [hsw]; simp [f1, roleOf_zero, hj0]
    have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * j + 0))
        (c'.qt c'.qp) =
        .step (St.lf c.st (symOf c) (zOf c) (pendAt w c j 0) false (rlast M.K))
          (enc (some false)) (c'.qt c'.qp) .stay .left .stay := by
      rw [hq, hsw']
      simp only [pdelta, hrr, roleOf_zero, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    have hm : (3 * M.K + 1) * j = (3 * M.K + 1) * (j - 1) + (3 * M.K + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    refine ⟨_, otm_step w c' hwh hd, j - 1, 3 * M.K, by omega, by omega, ?_⟩
    refine ladv (j2 := j - 1) (r2 := 3 * M.K) hI' (by omega) (by omega) (rlast M.K) rfl _ _ _
      (by simp [f2, roleOf_zero, hj0]) ?_ ?_
    · funext i'
      have := i'.2
      exact pendAt_congr (by iffomega) (fun _ => by iffomega)
    · unfold wfAt
      symm
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' h; have := i'.2; omega
  · -- a symbol cell
    subst h1
    have hwf : wfAt c j (3 * i.1 + 1) = decide (j = c.wh i) := by
      unfold wfAt
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨i', h1, h2⟩
        have : i' = i := Fin.ext (by omega)
        subst this; exact h2
      · intro h; exact ⟨i, rfl, h⟩
    have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 1)))
        (c'.qt c'.qp) =
        .step (St.lf c.st (symOf c) (zOf c) (pendAt w c j (3 * i.1 + 1)) false (rprev rr))
          (enc (if decide (j = c.wh i) = true then wsOf w c i
            else f0 ((3 * M.K + 1) * j + (3 * i.1 + 1))))
          (c'.qt c'.qp) .stay .left .stay := by
      rw [hq, hsw, hwf, hin, hqt, hqp]
      simp only [pdelta, hrr, roleOf_d, f1]
      all_goals rfl
    refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1, by omega, by omega, ?_⟩
    refine ladv (j2 := j) (r2 := 3 * i.1) hI' (by omega) (by omega) (rprev rr)
      (by simp [rprev, hrr]) _ _ _ ?_ ?_ ?_
    · simp only [f2, roleOf_d, decide_eq_true_eq]
    · funext i'
      have := i'.2
      exact pendAt_congr (by iffomega) (fun _ => by iffomega)
    · unfold wfAt
      symm
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' h; omega
  · -- a head-mark cell
    subst h2
    have hsw0 : view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2)) = some (decide (c.wh i = j)) := by
      rw [hsw]; simp [f1, roleOf_a]
    have hwf0 : ∀ (h : ¬ c.wh i = j), wfAt c j (3 * i.1 + 1) = false := by
      intro h
      unfold wfAt
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' h1 h2
      have : i' = i := Fin.ext (by omega)
      subst this; exact h h2.symm
    by_cases hh : c.wh i = j
    · have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2))) (c'.qt c'.qp) =
          .step (St.lf c.st (symOf c) (zOf c)
            (Function.update (pendAt w c j (3 * i.1 + 2)) i (decide (mvOf w c i = .left))) true
            (rprev rr))
            (enc (some (decide (mvOf w c i = .stay)))) (c'.qt c'.qp) .stay .left .stay := by
        rw [hq, hsw0, hin, hqt, hqp]
        simp only [pdelta, hrr, roleOf_a, hh, decide_true, ↓reduceIte]
        all_goals rfl
      refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 1, by omega, by omega, ?_⟩
      refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
        (by simp [rprev, hrr]) _ _ _ ?_ ?_ ?_
      · rw [f2_a]
        cases hm : mvOf w c i with
        | left =>
          have := mvOf_left hm
          have h' : ¬ (c.wh i - 1 = j) := by omega
          simp [Move.apply, h']
        | stay => simp [Move.apply, hh]
        | right =>
          have h' : ¬ (c.wh i + 1 = j) := by omega
          simp [Move.apply, h']
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          cases hm : mvOf w c i' with
          | left =>
            have := mvOf_left hm
            rw [pendAt_of_left hm, decide_eq_decide]; decomega
          | stay => rw [pendAt_of_stay hm]; simp
          | right => rw [pendAt_of_right hm, decide_eq_decide]; decomega
        · rw [Function.update_of_ne hii]
          have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          exact pendAt_congr (by iffomega) (fun _ => by iffomega)
      · unfold wfAt
        symm
        simp only [decide_eq_true_eq]
        exact ⟨i, rfl, hh.symm⟩
    · by_cases hp : pendAt w c j (3 * i.1 + 2) i = true
      · have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
            (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2))) (c'.qt c'.qp) =
            .step (St.lf c.st (symOf c) (zOf c)
              (Function.update (pendAt w c j (3 * i.1 + 2)) i false) false (rprev rr))
              (enc (some true)) (c'.qt c'.qp) .stay .left .stay := by
          rw [hq, hsw0]
          simp only [pdelta, hrr, roleOf_a, hh, decide_false]
          rw [if_neg (by simp), if_pos hp]
        refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 1, by omega, by omega, ?_⟩
        refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
          (by simp [rprev, hrr]) _ _ _ ?_ ?_ (hwf0 hh).symm
        · rw [f2_a]
          cases hm : mvOf w c i with
          | left =>
            rw [pendAt_of_left hm, decide_eq_true_eq] at hp
            have := mvOf_left hm
            have h' : c.wh i - 1 = j := by omega
            simp [Move.apply, h']
          | stay => rw [pendAt_of_stay hm] at hp; cases hp
          | right =>
            rw [pendAt_of_right hm, decide_eq_true_eq] at hp
            have h' : c.wh i + 1 = j := by omega
            simp [Move.apply, h']
        · funext i'
          have := i'.2
          by_cases hii : i' = i
          · subst hii
            rw [Function.update_self]
            cases hm : mvOf w c i' with
            | left =>
              rw [pendAt_of_left hm, decide_eq_true_eq] at hp
              rw [pendAt_of_left hm]; symm; rw [decide_eq_false_iff_not]; omega
            | stay => rw [pendAt_of_stay hm]
            | right =>
              rw [pendAt_of_right hm]; symm; rw [decide_eq_false_iff_not]; omega
          · rw [Function.update_of_ne hii]
            have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            exact pendAt_congr (by iffomega) (fun _ => by iffomega)
      · have hp' : pendAt w c j (3 * i.1 + 2) i = false := by simpa using hp
        have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
            (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2))) (c'.qt c'.qp) =
            .step (St.lf c.st (symOf c) (zOf c) (pendAt w c j (3 * i.1 + 2)) false (rprev rr))
              (enc (some false)) (c'.qt c'.qp) .stay .left .stay := by
          rw [hq, hsw0]
          simp only [pdelta, hrr, roleOf_a, hh, decide_false]
          rw [if_neg (by simp), if_neg hp]
        refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 1, by omega, by omega, ?_⟩
        refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
          (by simp [rprev, hrr]) _ _ _ ?_ ?_ (hwf0 hh).symm
        · rw [f2_a]
          cases hm : mvOf w c i with
          | left =>
            rw [pendAt_of_left hm, decide_eq_false_iff_not] at hp'
            have := mvOf_left hm
            have h' : ¬ (c.wh i - 1 = j) := by omega
            simp [Move.apply, h']
          | stay => simp [Move.apply, hh]
          | right =>
            rw [pendAt_of_right hm, decide_eq_false_iff_not] at hp'
            have h' : ¬ (c.wh i + 1 = j) := by omega
            simp [Move.apply, h']
        · funext i'
          have := i'.2
          by_cases hii : i' = i
          · subst hii
            cases hm : mvOf w c i' with
            | left =>
              rw [pendAt_of_left hm, decide_eq_false_iff_not] at hp'
              have := mvOf_left hm
              rw [pendAt_of_left hm, pendAt_of_left hm, decide_eq_decide]; iffomega
            | stay => rw [pendAt_of_stay hm, pendAt_of_stay hm]
            | right =>
              rw [pendAt_of_right hm, decide_eq_false_iff_not] at hp'
              rw [pendAt_of_right hm, pendAt_of_right hm, decide_eq_decide]; iffomega
          · have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            exact pendAt_congr (by iffomega) (fun _ => by iffomega)
  · -- an auxiliary-mark cell
    subst h3
    have hnt := hT.2.2.1 i j
    by_cases hjp : j = c.wh i + 1
    · have hsw1 : view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3)) = some true := by
        rw [hsw]; simp [f1, roleOf_c, hjp]
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3))) (c'.qt c'.qp) =
          .step (St.lf c.st (symOf c) (zOf c)
            (Function.update (pendAt w c j (3 * i.1 + 3)) i (decide (mvOf w c i = .right))) false
            (rprev rr))
            (enc (some false)) (c'.qt c'.qp) .stay .left .stay := by
        rw [hq, hsw1, hin, hqt, hqp]
        simp only [pdelta, hrr, roleOf_c, if_true]
        all_goals rfl
      refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 2, by omega, by omega, ?_⟩
      refine ladv (j2 := j) (r2 := 3 * i.1 + 2) hI' (by omega) (by omega) (rprev rr)
        (by simp [rprev, hrr]) _ _ _ (by simp [f2, roleOf_c, hjp]) ?_ ?_
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          cases hm : mvOf w c i' with
          | left => rw [pendAt_of_left hm, decide_eq_decide]; decomega
          | stay => rw [pendAt_of_stay hm]; simp
          | right => rw [pendAt_of_right hm, decide_eq_decide]; decomega
        · rw [Function.update_of_ne hii]
          have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          exact pendAt_congr (by iffomega) (fun _ => by iffomega)
      · unfold wfAt
        symm
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro i' h; omega
    · have hsw1 : view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3)) = f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)) := by
        rw [hsw]; simp [f1, roleOf_c, hjp]
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3))) (c'.qt c'.qp) =
          .step (St.lf c.st (symOf c) (zOf c) (pendAt w c j (3 * i.1 + 3)) false (rprev rr))
            (enc (f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)))) (c'.qt c'.qp) .stay .left .stay := by
        rw [hq, hsw1]
        simp only [pdelta, hrr, roleOf_c]
        rw [if_neg hnt]
      refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 2, by omega, by omega, ?_⟩
      refine ladv (j2 := j) (r2 := 3 * i.1 + 2) hI' (by omega) (by omega) (rprev rr)
        (by simp [rprev, hrr]) _ _ _ (by simp [f2, roleOf_c, hjp]) ?_ ?_
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          exact pendAt_congr (by iffomega) (fun _ => by iffomega)
        · have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          exact pendAt_congr (by iffomega) (fun _ => by iffomega)
      · unfold wfAt
        symm
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro i' h; omega

end BO
end Machine4
