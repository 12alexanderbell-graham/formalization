import Machine4.OneTapeC

/-!
# Writer B2, part D: the left sweep, the turn-around, the boundary steps, and the macro step.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

variable {M : NTM Bool}

/-- The result of `M.delta` at configuration `c`. -/
def dres (x : List Bool) (c : M.Cfg) :=
  M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)

/-- The move actually performed (a left move at cell 0 is recorded as a stay). -/
def mvOf (x : List Bool) (c : M.Cfg) (i : Fin M.K) : Move :=
  eff ((dres x c).2.2.1 i).2 (decide (c.workHead i = 0))

/-- The new head position of tape `i`. -/
def hN (x : List Bool) (c : M.Cfg) (i : Fin M.K) : ℕ := ((dres x c).2.2.1 i).2.apply (c.workHead i)

theorem hN_eq (x : List Bool) (c : M.Cfg) (i : Fin M.K) : hN x c i = (mvOf x c i).apply (c.workHead i) :=
  (eff_apply _ _).symm

theorem ntm_step_dres (x : List Bool) (c : M.Cfg) :
    M.stepCompute x c =
      { q := (dres x c).1, inHead := (dres x c).2.1.apply c.inHead,
        work := fun i => wr (c.work i) (c.workHead i) ((dres x c).2.2.1 i).1,
        workHead := fun i => hN x c i,
        qry := writeT c.qry c.qryHead (dres x c).2.2.2.1,
        qryHead := (dres x c).2.2.2.2.apply c.qryHead } := rfl

/-- The pending flag of tape `i` (a head mark to be set at the next head-mark cell of tape `i`). -/
def pendAt (x : List Bool) (c : M.Cfg) (j r : ℕ) (i : Fin M.K) : Bool :=
  match mvOf x c i with
  | .right => decide (j = c.workHead i + 1 ∧ r = 3 * i.1 + 2)
  | .left => decide ((c.workHead i - 1 < j ∨ (c.workHead i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
      (j < c.workHead i ∨ (j = c.workHead i ∧ r < 3 * i.1 + 2)))
  | .stay => false

/-- The write flag (the next cell is the symbol cell under a head). -/
def wfAt (c : M.Cfg) (j r : ℕ) : Bool := decide (∃ i : Fin M.K, r = 3 * i.1 + 1 ∧ j = c.workHead i)

/-- The tape after the left sweep, on the swept region. -/
def f2 (x : List Bool) (c : M.Cfg) (f0 : ℕ → Sym) (j r : ℕ) : Sym :=
  match roleOf M.K r with
  | .flag => some (decide (j = 0))
  | .d i => if j = c.workHead i then ((dres x c).2.2.1 i).1 else f0 ((3 * M.K + 1) * j + r)
  | .a i => some (decide (hN x c i = j))
  | .c i => if j = c.workHead i + 1 then some false else f0 ((3 * M.K + 1) * j + r)

def T1 (c : M.Cfg) (f0 : ℕ → Sym) (j r : ℕ) : Sym :=
  if j < Jc c then f1 c f0 j r else f0 ((3 * M.K + 1) * j + r)

def T2 (x : List Bool) (c : M.Cfg) (f0 : ℕ → Sym) (j r : ℕ) : Sym :=
  if j < Jc c then f2 x c f0 j r else f0 ((3 * M.K + 1) * j + r)

/-- The invariant of the left sweep, about to process cell `(j, r)`. -/
def LInv (x : List Bool) (c : M.Cfg) (f0 : ℕ → Sym) (j r : ℕ) (c' : Cfg (toPOTM M)) : Prop :=
  r < 3 * M.K + 1 ∧ j < Jc c ∧ c'.inHead = c.inHead ∧ readT c'.qry = readT c.qry ∧
  c'.qryHead = c.qryHead ∧ c'.workHead = (3 * M.K + 1) * j + r ∧
  (∀ j' r', r' < 3 * M.K + 1 → readT c'.work ((3 * M.K + 1) * j' + r') =
     if lexlt j r j' r' then T2 x c f0 j' r' else T1 c f0 j' r') ∧
  ∃ rr : Fin (3 * M.K + 1), rr.1 = r ∧
    c'.q = St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
      (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c j r) (wfAt c j r) rr

theorem ladv {x : List Bool} {c : M.Cfg} {f0 : ℕ → Sym} {j r j2 r2 : ℕ} {c' : Cfg (toPOTM M)}
    (hI : LInv x c f0 j r c') (hr2 : r2 < 3 * M.K + 1)
    (hpos : (3 * M.K + 1) * j2 + r2 + 1 = (3 * M.K + 1) * j + r)
    (rr2 : Fin (3 * M.K + 1)) (hrr : rr2.1 = r2)
    (pend' : Fin M.K → Bool) (wf' : Bool) (wv : Sym)
    (hwv : wv = f2 x c f0 j r) (hpend : pend' = pendAt x c j2 r2) (hwf : wf' = wfAt c j2 r2) :
    LInv x c f0 j2 r2 ⟨St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
      (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) pend' wf' rr2,
      c'.inHead, writeT c'.work c'.workHead wv, c'.workHead - 1,
      writeT c'.qry c'.qryHead (readT c'.qry c'.qryHead), c'.qryHead⟩ := by
  obtain ⟨hr, hj, hin, hqry, hqh, hwh, htape, -⟩ := hI
  have hj2 : j2 ≤ j := by
    by_contra h
    have := (lex_iff (K := M.K) (j := j) (r := r) (j' := j2) (r' := r2) hr hr2).1 (Or.inl (by omega))
    omega
  refine ⟨hr2, by omega, hin, ?_, hqh, ?_, ?_, rr2, hrr, ?_⟩
  · simp only; rw [readT_writeT_self, hqry]
  · simp only; rw [hwh]; omega
  · intro j' r' hr'
    simp only
    rw [readT_writeT, hwh]
    by_cases he : (3 * M.K + 1) * j' + r' = (3 * M.K + 1) * j + r
    · obtain ⟨e1, e2⟩ := (pos_inj hr' hr).1 he
      rw [if_pos he, if_pos ((lex_iff hr2 hr').2 (by omega)), e1, e2, hwv, T2, if_pos hj]
    · rw [if_neg he, htape j' r' hr']
      have : lexlt j2 r2 j' r' ↔ lexlt j r j' r' := by
        rw [lex_iff hr2 hr', lex_iff hr hr']; iffomega
      simp only [this]
  · rw [hpend, hwf]

theorem hsw_L {x : List Bool} {c : M.Cfg} {f0 : ℕ → Sym} {j r : ℕ} {c' : Cfg (toPOTM M)}
    (hI : LInv x c f0 j r c') : readT c'.work c'.workHead = f1 c f0 j r := by
  obtain ⟨hr, hj, hin, hqry, hqh, hwh, htape, -⟩ := hI
  rw [hwh, htape j r hr, if_neg (by simp only [lexlt]; omega), T1, if_pos hj]

theorem mvOf_left {x : List Bool} {c : M.Cfg} {i : Fin M.K} (h : mvOf x c i = .left) :
    c.workHead i ≠ 0 := by
  have := (eff_left h).2
  simpa using this

macro "decomega" : tactic =>
  `(tactic| (constructor <;> intro h <;> first | rfl | omega | (exfalso; omega) | (cases h)))

theorem pendAt_of_right {x : List Bool} {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf x c i = .right) :
    pendAt x c j r i = decide (j = c.workHead i + 1 ∧ r = 3 * i.1 + 2) := by
  unfold pendAt; rw [h]

theorem pendAt_of_left {x : List Bool} {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf x c i = .left) :
    pendAt x c j r i = decide ((c.workHead i - 1 < j ∨ (c.workHead i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
      (j < c.workHead i ∨ (j = c.workHead i ∧ r < 3 * i.1 + 2))) := by
  unfold pendAt; rw [h]

theorem pendAt_of_stay {x : List Bool} {c : M.Cfg} {j r : ℕ} {i : Fin M.K} (h : mvOf x c i = .stay) :
    pendAt x c j r i = false := by
  unfold pendAt; rw [h]

theorem pendAt_congr {x : List Bool} {c : M.Cfg} {j r j' r' : ℕ} {i : Fin M.K}
    (hR : (j = c.workHead i + 1 ∧ r = 3 * i.1 + 2) ↔ (j' = c.workHead i + 1 ∧ r' = 3 * i.1 + 2))
    (hL : c.workHead i ≠ 0 →
      (((c.workHead i - 1 < j ∨ (c.workHead i - 1 = j ∧ 3 * i.1 + 2 ≤ r)) ∧
        (j < c.workHead i ∨ (j = c.workHead i ∧ r < 3 * i.1 + 2))) ↔
       ((c.workHead i - 1 < j' ∨ (c.workHead i - 1 = j' ∧ 3 * i.1 + 2 ≤ r')) ∧
        (j' < c.workHead i ∨ (j' = c.workHead i ∧ r' < 3 * i.1 + 2))))) :
    pendAt x c j r i = pendAt x c j' r' i := by
  cases hm : mvOf x c i with
  | left => rw [pendAt_of_left hm, pendAt_of_left hm, decide_eq_decide]; exact hL (mvOf_left hm)
  | stay => rw [pendAt_of_stay hm, pendAt_of_stay hm]
  | right => rw [pendAt_of_right hm, pendAt_of_right hm, decide_eq_decide]; exact hR

theorem f2_a {x : List Bool} {c : M.Cfg} {f0 : ℕ → Sym} {j : ℕ} (i : Fin M.K) :
    f2 x c f0 j (3 * i.1 + 2) = some (decide ((mvOf x c i).apply (c.workHead i) = j)) := by
  simp only [f2, roleOf_a, hN_eq]

theorem lstep (x : List Bool) {c : M.Cfg} {f0 : ℕ → Sym} {j r : ℕ} {c' : Cfg (toPOTM M)}
    (hT : TapeRep c f0) (hI : LInv x c f0 j r c') (h00 : ¬ (j = 0 ∧ r = 0)) :
    (toPOTM M).kind c'.q = .compute ∧
    ∃ j2 r2, r2 < 3 * M.K + 1 ∧ (3 * M.K + 1) * j2 + r2 + 1 = (3 * M.K + 1) * j + r ∧
      LInv x c f0 j2 r2 (stepCompute (toPOTM M) x c') := by
  have hI' := hI
  have hsw := hsw_L hI
  obtain ⟨hr, hj, hin, hqry, hqh, hwh, htape, rr, hrr, hq⟩ := hI
  refine ⟨by rw [hq]; rfl, ?_⟩
  rcases role_cases hr with h0 | ⟨i, h1 | h2 | h3⟩
  · -- the flag cell of super-cell j > 0
    subst h0
    have hj0 : j ≠ 0 := by omega
    have hsw' : readT c'.work c'.workHead = some false := by
      rw [hsw]; simp [f1, roleOf_zero, hj0]
    have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
        (readT c'.qry c'.qryHead) =
        (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
          (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c j 0) false (rlast M.K),
          some false, readT c'.qry c'.qryHead, .stay, .left, .stay) := by
      rw [hq, hsw', toPOTM_delta]
      simp only [pdelta, hrr, roleOf_zero, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    rw [potm_step _ _ _ hd]
    have hm : (3 * M.K + 1) * j = (3 * M.K + 1) * (j - 1) + (3 * M.K + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    refine ⟨j - 1, 3 * M.K, by omega, by omega, ?_⟩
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
    have hwf : wfAt c j (3 * i.1 + 1) = decide (j = c.workHead i) := by
      unfold wfAt
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨i', h1, h2⟩
        have : i' = i := Fin.ext (by omega)
        subst this; exact h2
      · intro h; exact ⟨i, rfl, h⟩
    have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
        (readT c'.qry c'.qryHead) =
        (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
          (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c j (3 * i.1 + 1)) false
          (rprev rr),
          (if decide (j = c.workHead i) = true then ((dres x c).2.2.1 i).1
            else f0 ((3 * M.K + 1) * j + (3 * i.1 + 1))),
          readT c'.qry c'.qryHead, .stay, .left, .stay) := by
      rw [hq, hsw, toPOTM_delta, hwf]
      simp only [pdelta, hrr, roleOf_d, f1]
      all_goals rfl
    rw [potm_step _ _ _ hd]
    refine ⟨j, 3 * i.1, by omega, by omega, ?_⟩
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
    have hsw0 : readT c'.work c'.workHead = some (decide (c.workHead i = j)) := by
      rw [hsw]; simp [f1, roleOf_a]
    have hwf0 : ∀ (h : ¬ c.workHead i = j), wfAt c j (3 * i.1 + 1) = false := by
      intro h
      unfold wfAt
      simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i' h1 h2
      have : i' = i := Fin.ext (by omega)
      subst this; exact h h2.symm
    by_cases hh : c.workHead i = j
    · have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
          (readT c'.qry c'.qryHead) =
          (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
            (fun i => ((dres x c).2.2.1 i).1) (mvOf x c)
            (Function.update (pendAt x c j (3 * i.1 + 2)) i (decide (mvOf x c i = .left))) true
            (rprev rr),
            some (decide (mvOf x c i = .stay)), readT c'.qry c'.qryHead, .stay, .left, .stay) := by
        rw [hq, hsw0, toPOTM_delta]
        simp only [pdelta, hrr, roleOf_a, hh, decide_true, eq_self_iff_true, ↓reduceIte]
        all_goals rfl
      rw [potm_step _ _ _ hd]
      refine ⟨j, 3 * i.1 + 1, by omega, by omega, ?_⟩
      refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
        (by simp [rprev, hrr]) _ _ _ ?_ ?_ ?_
      · rw [f2_a]
        cases hm : mvOf x c i with
        | left =>
          have := mvOf_left hm
          have h' : ¬ (c.workHead i - 1 = j) := by omega
          simp [Move.apply, h']
        | stay => simp [Move.apply, hh]
        | right =>
          have h' : ¬ (c.workHead i + 1 = j) := by omega
          simp [Move.apply, h']
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          cases hm : mvOf x c i' with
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
    · by_cases hp : pendAt x c j (3 * i.1 + 2) i = true
      · have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
            (readT c'.qry c'.qryHead) =
            (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
              (fun i => ((dres x c).2.2.1 i).1) (mvOf x c)
              (Function.update (pendAt x c j (3 * i.1 + 2)) i false) false (rprev rr),
              some true, readT c'.qry c'.qryHead, .stay, .left, .stay) := by
          rw [hq, hsw0, toPOTM_delta]
          simp only [pdelta, hrr, roleOf_a, hh, decide_false]
          rw [if_neg (by simp), if_pos hp]
        rw [potm_step _ _ _ hd]
        refine ⟨j, 3 * i.1 + 1, by omega, by omega, ?_⟩
        refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
          (by simp [rprev, hrr]) _ _ _ ?_ ?_ (hwf0 hh).symm
        · rw [f2_a]
          cases hm : mvOf x c i with
          | left =>
            rw [pendAt_of_left hm, decide_eq_true_eq] at hp
            have := mvOf_left hm
            have h' : c.workHead i - 1 = j := by omega
            simp [Move.apply, h']
          | stay => rw [pendAt_of_stay hm] at hp; cases hp
          | right =>
            rw [pendAt_of_right hm, decide_eq_true_eq] at hp
            have h' : c.workHead i + 1 = j := by omega
            simp [Move.apply, h']
        · funext i'
          have := i'.2
          by_cases hii : i' = i
          · subst hii
            rw [Function.update_self]
            cases hm : mvOf x c i' with
            | left =>
              rw [pendAt_of_left hm, decide_eq_true_eq] at hp
              rw [pendAt_of_left hm]; symm; rw [decide_eq_false_iff_not]; omega
            | stay => rw [pendAt_of_stay hm]
            | right =>
              rw [pendAt_of_right hm]; symm; rw [decide_eq_false_iff_not]; omega
          · rw [Function.update_of_ne hii]
            have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            exact pendAt_congr (by iffomega) (fun _ => by iffomega)
      · have hp' : pendAt x c j (3 * i.1 + 2) i = false := by simpa using hp
        have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
            (readT c'.qry c'.qryHead) =
            (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
              (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c j (3 * i.1 + 2)) false (rprev rr),
              some false, readT c'.qry c'.qryHead, .stay, .left, .stay) := by
          rw [hq, hsw0, toPOTM_delta]
          simp only [pdelta, hrr, roleOf_a, hh, decide_false]
          rw [if_neg (by simp), if_neg hp]
        rw [potm_step _ _ _ hd]
        refine ⟨j, 3 * i.1 + 1, by omega, by omega, ?_⟩
        refine ladv (j2 := j) (r2 := 3 * i.1 + 1) hI' (by omega) (by omega) (rprev rr)
          (by simp [rprev, hrr]) _ _ _ ?_ ?_ (hwf0 hh).symm
        · rw [f2_a]
          cases hm : mvOf x c i with
          | left =>
            rw [pendAt_of_left hm, decide_eq_false_iff_not] at hp'
            have := mvOf_left hm
            have h' : ¬ (c.workHead i - 1 = j) := by omega
            simp [Move.apply, h']
          | stay => simp [Move.apply, hh]
          | right =>
            rw [pendAt_of_right hm, decide_eq_false_iff_not] at hp'
            have h' : ¬ (c.workHead i + 1 = j) := by omega
            simp [Move.apply, h']
        · funext i'
          have := i'.2
          by_cases hii : i' = i
          · subst hii
            cases hm : mvOf x c i' with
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
    by_cases hjp : j = c.workHead i + 1
    · have hsw1 : readT c'.work c'.workHead = some true := by
        rw [hsw]; simp [f1, roleOf_c, hjp]
      have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
          (readT c'.qry c'.qryHead) =
          (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
            (fun i => ((dres x c).2.2.1 i).1) (mvOf x c)
            (Function.update (pendAt x c j (3 * i.1 + 3)) i (decide (mvOf x c i = .right))) false
            (rprev rr),
            some false, readT c'.qry c'.qryHead, .stay, .left, .stay) := by
        rw [hq, hsw1, toPOTM_delta]
        simp only [pdelta, hrr, roleOf_c, if_true]
        all_goals rfl
      rw [potm_step _ _ _ hd]
      refine ⟨j, 3 * i.1 + 2, by omega, by omega, ?_⟩
      refine ladv (j2 := j) (r2 := 3 * i.1 + 2) hI' (by omega) (by omega) (rprev rr)
        (by simp [rprev, hrr]) _ _ _ (by simp [f2, roleOf_c, hjp]) ?_ ?_
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          cases hm : mvOf x c i' with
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
    · have hsw1 : readT c'.work c'.workHead = f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)) := by
        rw [hsw]; simp [f1, roleOf_c, hjp]
      have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
          (readT c'.qry c'.qryHead) =
          (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
            (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c j (3 * i.1 + 3)) false (rprev rr),
            f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)), readT c'.qry c'.qryHead, .stay, .left, .stay) := by
        rw [hq, hsw1, toPOTM_delta]
        simp only [pdelta, hrr, roleOf_c]
        rw [if_neg hnt]
      rw [potm_step _ _ _ hd]
      refine ⟨j, 3 * i.1 + 2, by omega, by omega, ?_⟩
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

end Machine4
