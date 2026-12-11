import Machine4.BtmOtmB

/-!
# Writer O, part C: the right sweep (run 2026-12-11T0828Z; adapted from run 2026-12-11T0428Z's `OneTapeC.lean`)
-/

noncomputable section

namespace Machine4
namespace BO

macro "iffomega" : tactic => `(tactic| (constructor <;> intro _ <;> omega))

theorem cast_right {a b : ℕ} (h : b = a + 1) : ((a : ℕ) : ℤ) + ReaderLat4B.Mv.right.val = (b : ℤ) := by
  subst h; simp [ReaderLat4B.Mv.val]

theorem cast_left {a b : ℕ} (h : b + 1 = a) : ((a : ℕ) : ℤ) + ReaderLat4B.Mv.left.val = (b : ℤ) := by
  subst h; simp [ReaderLat4B.Mv.val]

theorem add_stay (x : ℤ) : x + ReaderLat4B.Mv.stay.val = x := by simp [ReaderLat4B.Mv.val]

variable {M : BTM Bool}

/-- Stage of tape `i` when the right sweep is about to process cell `(j, r)`. -/
def stgAt (c : M.Cfg) (j r : ℕ) (i : Fin M.K) : Stage :=
  if j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2) then .nf
  else if j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 2) then .here
  else if j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 3) then .prev
  else .done

theorem stgAt_congr {c : M.Cfg} {j r j' r' : ℕ} {i : Fin M.K}
    (h1 : (j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2)) ↔
      (j' < c.wh i ∨ (j' = c.wh i ∧ r' ≤ 3 * i.1 + 2)))
    (h2 : (j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 2)) ↔
      (j' < c.wh i + 1 ∨ (j' = c.wh i + 1 ∧ r' ≤ 3 * i.1 + 2)))
    (h3 : (j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 3)) ↔
      (j' < c.wh i + 1 ∨ (j' = c.wh i + 1 ∧ r' ≤ 3 * i.1 + 3))) :
    stgAt c j r i = stgAt c j' r' i := by
  unfold stgAt
  simp only [h1, h2, h3]

theorem stgAt_nf {c : M.Cfg} {j r : ℕ} {i : Fin M.K}
    (h : j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2)) : stgAt c j r i = .nf := by
  unfold stgAt; rw [if_pos h]

theorem stgAt_here {c : M.Cfg} {j r : ℕ} {i : Fin M.K}
    (h0 : ¬ (j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2)))
    (h : j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 2)) : stgAt c j r i = .here := by
  unfold stgAt; rw [if_neg h0, if_pos h]

theorem stgAt_prev {c : M.Cfg} {j r : ℕ} {i : Fin M.K}
    (h0 : ¬ (j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2)))
    (h1 : ¬ (j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 2)))
    (h : j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 3)) : stgAt c j r i = .prev := by
  unfold stgAt; rw [if_neg h0, if_neg h1, if_pos h]

theorem stgAt_done {c : M.Cfg} {j r : ℕ} {i : Fin M.K}
    (h0 : ¬ (j < c.wh i ∨ (j = c.wh i ∧ r ≤ 3 * i.1 + 2)))
    (h1 : ¬ (j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 2)))
    (h : ¬ (j < c.wh i + 1 ∨ (j = c.wh i + 1 ∧ r ≤ 3 * i.1 + 3))) : stgAt c j r i = .done := by
  unfold stgAt; rw [if_neg h0, if_neg h1, if_neg h]

/-- The cells after the right sweep, on the swept region. -/
def f1 (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) : Option Bool :=
  match roleOf M.K r with
  | .flag => some (decide (j = 0))
  | .d _ => f0 ((3 * M.K + 1) * j + r)
  | .a i => some (decide (c.wh i = j))
  | .c i => if j = c.wh i + 1 then some true else f0 ((3 * M.K + 1) * j + r)

/-- The invariant of the right sweep, about to process cell `(j, r)`. -/
def RInv (c : M.Cfg) (f0 : ℕ → Option Bool) (j r : ℕ) (c' : OCfg M) : Prop :=
  r < 3 * M.K + 1 ∧ c'.ip = c.ip ∧ c'.qt = c.qt ∧ c'.qp = c.qp ∧
  c'.wp = (((3 * M.K + 1) * j + r : ℕ) : ℤ) ∧
  (∀ j' r', r' < 3 * M.K + 1 → view c'.work ((3 * M.K + 1) * j' + r') =
     if lexlt j' r' j r then f1 c f0 j' r' else f0 ((3 * M.K + 1) * j' + r')) ∧
  ∃ (rr : Fin (3 * M.K + 1)) (buf : Option Bool) (sym : Fin M.K → Option Bool) (z : Fin M.K → Bool),
    rr.1 = r ∧ c'.st = St.rd c.st rr (decide (j = 0)) buf (stgAt c j r) sym z ∧
    (0 < r → buf = f0 ((3 * M.K + 1) * j + (r - 1))) ∧
    ∀ i : Fin M.K, lexlt (c.wh i) (3 * i.1 + 2) j r →
      sym i = rd (c.work i) (c.wh i) ∧ z i = decide (c.wh i = 0)

theorem next_cases {K j r j2 r2 : ℕ} (hr : r < 3 * K + 1) (hr2 : r2 < 3 * K + 1)
    (hpos : (3 * K + 1) * j2 + r2 = (3 * K + 1) * j + r + 1) :
    (j2 = j ∧ r2 = r + 1) ∨ (r = 3 * K ∧ j2 = j + 1 ∧ r2 = 0) := by
  by_cases h : r + 1 < 3 * K + 1
  · left
    have : (3 * K + 1) * j2 + r2 = (3 * K + 1) * j + (r + 1) := by omega
    exact (pos_inj hr2 h).1 this
  · right
    have : (3 * K + 1) * j2 + r2 = (3 * K + 1) * (j + 1) + 0 := by rw [Nat.mul_succ]; omega
    have := (pos_inj hr2 (by omega)).1 this
    exact ⟨by omega, this⟩

theorem radv {c : M.Cfg} {f0 : ℕ → Option Bool} {j r j2 r2 : ℕ} {c' : OCfg M}
    (hI : RInv c f0 j r c') (hr2 : r2 < 3 * M.K + 1)
    (hpos : (3 * M.K + 1) * j2 + r2 = (3 * M.K + 1) * j + r + 1)
    (rr : Fin (3 * M.K + 1)) (hrr : rr.1 = r)
    (stg' : Fin M.K → Stage) (sym' : Fin M.K → Option Bool) (z' : Fin M.K → Bool) (wv : Option Bool)
    (hwv : wv = f1 c f0 j r) (hstg : stg' = stgAt c j2 r2)
    (hsym : ∀ i : Fin M.K, lexlt (c.wh i) (3 * i.1 + 2) j2 r2 →
      sym' i = rd (c.work i) (c.wh i) ∧ z' i = decide (c.wh i = 0)) :
    RInv c f0 j2 r2 ⟨rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + r)) stg' sym' z',
      c'.ip + ReaderLat4B.Mv.stay.val, Function.update c'.work c'.wp (enc wv),
      c'.wp + ReaderLat4B.Mv.right.val, Function.update c'.qt c'.qp (c'.qt c'.qp),
      c'.qp + ReaderLat4B.Mv.stay.val⟩ := by
  obtain ⟨hr, hin, hqt, hqp, hwh, htape, -⟩ := hI
  have hcase := next_cases hr hr2 hpos
  refine ⟨hr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_stay]; exact hin
  · simp only [Function.update_eq_self]; exact hqt
  · simp only [add_stay]; exact hqp
  · simp only; rw [hwh]; exact cast_right hpos
  · intro j' r' hr'
    simp only
    rw [hwh, view_upd]
    by_cases he : (3 * M.K + 1) * j' + r' = (3 * M.K + 1) * j + r
    · rw [if_pos he, if_pos ((lex_iff hr' hr2).2 (by omega))]
      obtain ⟨e1, e2⟩ := (pos_inj hr' hr).1 he
      rw [e1, e2, hwv]
    · rw [if_neg he, htape j' r' hr']
      have : lexlt j' r' j2 r2 ↔ lexlt j' r' j r := by
        rw [lex_iff hr' hr2, lex_iff hr' hr]; iffomega
      simp only [this]
  · refine ⟨rnext rr, f0 ((3 * M.K + 1) * j + r), sym', z', ?_, ?_, ?_, hsym⟩
    · unfold rnext
      split_ifs with h <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp only <;> omega
    · rw [hstg]
      have hb : (decide (j = 0) && decide (rr.1 + 1 < 3 * M.K + 1)) = decide (j2 = 0) := by
        rw [hrr]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩
        · simp [show r + 1 < 3 * M.K + 1 by omega]
        · simp [h]
      unfold rdGo; rw [hb]
    · intro h
      rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · simp
      · omega

theorem lex_next {K j r j2 r2 a b : ℕ}
    (hcase : (j2 = j ∧ r2 = r + 1) ∨ (r = 3 * K ∧ j2 = j + 1 ∧ r2 = 0)) (hb : b < 3 * K + 1)
    (hne : ¬ (a = j ∧ b = r)) (h : lexlt a b j2 r2) : lexlt a b j r := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp only [lexlt] at h ⊢ <;> omega

theorem rstep (w : List BSym) {c : M.Cfg} {f0 : ℕ → Option Bool} {j r : ℕ} {c' : OCfg M}
    (hT : TapeRep M.K (fun i => rd (c.work i)) c.wh f0) (hI : RInv c f0 j r c') (hj : j < Jc c) :
    ∃ c1, ReaderLat4B.next (toOTM M) w c' = .det c1 ∧
    ∃ j2 r2, r2 < 3 * M.K + 1 ∧ (3 * M.K + 1) * j2 + r2 = (3 * M.K + 1) * j + r + 1 ∧
      RInv c f0 j2 r2 c1 := by
  have hI' := hI
  obtain ⟨hr, hin, hqt, hqp, hwh, htape, rr, buf, sym, z, hrr, hq, hbuf, hsym⟩ := hI
  have hsw : view c'.work ((3 * M.K + 1) * j + r) = f0 ((3 * M.K + 1) * j + r) := by
    rw [htape j r hr, if_neg (by simp only [lexlt]; omega)]
  obtain ⟨j2, r2, hr2, hpos⟩ : ∃ j2 r2, r2 < 3 * M.K + 1 ∧
      (3 * M.K + 1) * j2 + r2 = (3 * M.K + 1) * j + r + 1 := by
    by_cases h : r + 1 < 3 * M.K + 1
    · exact ⟨j, r + 1, h, by omega⟩
    · exact ⟨j + 1, 0, by omega, by rw [Nat.mul_succ]; omega⟩
  have hcase := next_cases hr hr2 hpos
  rcases role_cases hr with h0 | ⟨i, h1 | h2 | h3⟩
  · -- the flag cell
    subst h0
    have hnot : ¬ ((∀ i, stgAt c j 0 i = .done) ∧ decide (j = 0) = false) := by
      rintro ⟨hall, hj0⟩
      have hj0' : j ≠ 0 := by simpa using hj0
      obtain ⟨i, hi⟩ := Jc_exists c hj hj0'
      have := hall i
      unfold stgAt at this
      split_ifs at this <;> first | omega | cases this
    have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * j + 0))
        (c'.qt c'.qp) =
        .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + 0)) (stgAt c j 0) sym z)
          (enc (some (decide (j = 0)))) (c'.qt c'.qp) .stay .right .stay := by
      rw [hq, hsw]
      simp only [pdelta, hrr, roleOf_zero]
      rw [if_neg hnot]
    refine ⟨_, otm_step w c' hwh hd, j2, r2, hr2, hpos, ?_⟩
    refine radv hI' hr2 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_zero]) ?_ ?_
    · funext i'
      have := i'.2
      apply stgAt_congr <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> iffomega
    · intro i' hl
      exact hsym i' (lex_next hcase (by omega) (by omega) hl)
  · -- a symbol cell
    subst h1
    have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 1)))
        (c'.qt c'.qp) =
        .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + (3 * i.1 + 1)))
          (stgAt c j (3 * i.1 + 1)) sym z)
          (enc (f0 ((3 * M.K + 1) * j + (3 * i.1 + 1)))) (c'.qt c'.qp) .stay .right .stay := by
      rw [hq, hsw]
      simp only [pdelta, hrr, roleOf_d]
    refine ⟨_, otm_step w c' hwh hd, j2, r2, hr2, hpos, ?_⟩
    refine radv hI' hr2 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_d]) ?_ ?_
    · funext i'
      have := i'.2
      apply stgAt_congr <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> iffomega
    · intro i' hl
      exact hsym i' (lex_next hcase (by omega) (by omega) hl)
  · -- a head-mark cell
    subst h2
    have hr3 : 3 * i.1 + 3 < 3 * M.K + 1 := by have := i.2; omega
    obtain ⟨hj2, hr2e⟩ : j2 = j ∧ r2 = 3 * i.1 + 3 := by
      rcases hcase with h | ⟨h, -, -⟩
      · exact h
      · omega
    subst j2
    subst r2
    have hmark := (hT.2.1 i j)
    by_cases hh : c.wh i = j
    · have hcond : f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)) = some true ∨
          (decide (j = 0) = true ∧ f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)) = none) := by
        simpa using hmark.2 hh
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2))) (c'.qt c'.qp) =
          .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)))
            (Function.update (stgAt c j (3 * i.1 + 2)) i .here) (Function.update sym i buf)
            (Function.update z i (decide (j = 0))))
            (enc (some true)) (c'.qt c'.qp) .stay .right .stay := by
        rw [hq, hsw]
        simp only [pdelta, hrr, roleOf_a]
        rw [if_pos hcond]
      refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 3, hr3, hpos, ?_⟩
      refine radv hI' hr3 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_a, hh]) ?_ ?_
      · funext i'
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          exact (stgAt_here (by omega) (by omega)).symm
        · rw [Function.update_of_ne hii]
          have := i'.2
          have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          apply stgAt_congr <;> iffomega
      · intro i' hl
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self, Function.update_self, hbuf (by omega)]
          refine ⟨?_, by rw [hh]⟩
          rw [show 3 * i'.1 + 2 - 1 = 3 * i'.1 + 1 by omega, (hT.1 i' j : f0 _ = rd (c.work i') j), hh]
        · rw [Function.update_of_ne hii, Function.update_of_ne hii]
          have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          exact hsym i' (lex_next hcase (by omega) (by omega) hl)
    · have hcond : ¬ (f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)) = some true ∨
          (decide (j = 0) = true ∧ f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)) = none)) := by
        intro h; apply hh; apply hmark.1; simpa using h
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 2))) (c'.qt c'.qp) =
          .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + (3 * i.1 + 2)))
            (if stgAt c j (3 * i.1 + 2) i = .here then
              Function.update (stgAt c j (3 * i.1 + 2)) i .prev else stgAt c j (3 * i.1 + 2)) sym z)
            (enc (some false)) (c'.qt c'.qp) .stay .right .stay := by
        rw [hq, hsw]
        simp only [pdelta, hrr, roleOf_a]
        rw [if_neg hcond]
      refine ⟨_, otm_step w c' hwh hd, j, 3 * i.1 + 3, hr3, hpos, ?_⟩
      refine radv hI' hr3 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_a, hh]) ?_ ?_
      · by_cases hjp : j = c.wh i + 1
        · rw [if_pos (stgAt_here (by omega) (by omega))]
          funext i'
          by_cases hii : i' = i
          · subst hii
            rw [Function.update_self]
            exact (stgAt_prev (by omega) (by omega) (by omega)).symm
          · rw [Function.update_of_ne hii]
            have := i'.2
            have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            apply stgAt_congr <;> iffomega
        · have hne : stgAt c j (3 * i.1 + 2) i ≠ .here := by
            unfold stgAt
            split_ifs <;> first | omega | (intro h; cases h)
          rw [if_neg hne]
          funext i'
          have := i'.2
          by_cases hii : i' = i
          · subst hii
            apply stgAt_congr <;> iffomega
          · have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
            apply stgAt_congr <;> iffomega
      · intro i' hl
        have hne : ¬ (c.wh i' = j ∧ 3 * i'.1 + 2 = 3 * i.1 + 2) := by
          rintro ⟨h1, h2⟩
          have : i' = i := Fin.ext (by omega)
          subst this; exact hh h1
        exact hsym i' (lex_next hcase (by omega) hne hl)
  · -- an auxiliary-mark cell
    subst h3
    have hnt := hT.2.2.1 i j
    by_cases hjp : j = c.wh i + 1
    · have hst : stgAt c j (3 * i.1 + 3) i = .prev := stgAt_prev (by omega) (by omega) (by omega)
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3))) (c'.qt c'.qp) =
          .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)))
            (Function.update (stgAt c j (3 * i.1 + 3)) i .done) sym z)
            (enc (some true)) (c'.qt c'.qp) .stay .right .stay := by
        rw [hq, hsw]
        simp only [pdelta, hrr, roleOf_c]
        rw [if_pos hst]
      refine ⟨_, otm_step w c' hwh hd, j2, r2, hr2, hpos, ?_⟩
      refine radv hI' hr2 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_c, hjp]) ?_ ?_
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          rw [Function.update_self]
          symm
          apply stgAt_done <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega
        · rw [Function.update_of_ne hii]
          have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          apply stgAt_congr <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> iffomega
      · intro i' hl
        exact hsym i' (lex_next hcase (by omega) (by omega) hl)
    · have hst : stgAt c j (3 * i.1 + 3) i ≠ .prev := by
        unfold stgAt
        split_ifs <;> first | omega | (intro h; cases h)
      have hd : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip)
          (view c'.work ((3 * M.K + 1) * j + (3 * i.1 + 3))) (c'.qt c'.qp) =
          .step (rdGo c.st rr (decide (j = 0)) (f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)))
            (stgAt c j (3 * i.1 + 3)) sym z)
            (enc (f0 ((3 * M.K + 1) * j + (3 * i.1 + 3)))) (c'.qt c'.qp) .stay .right .stay := by
        rw [hq, hsw]
        simp only [pdelta, hrr, roleOf_c]
        rw [if_neg hst]
      refine ⟨_, otm_step w c' hwh hd, j2, r2, hr2, hpos, ?_⟩
      refine radv hI' hr2 hpos rr hrr _ _ _ _ (by simp [f1, roleOf_c, hjp]) ?_ ?_
      · funext i'
        have := i'.2
        by_cases hii : i' = i
        · subst hii
          apply stgAt_congr <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> iffomega
        · have : i'.1 ≠ i.1 := fun h => hii (Fin.ext h)
          apply stgAt_congr <;> rcases hcase with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> iffomega
      · intro i' hl
        exact hsym i' (lex_next hcase (by omega) (by omega) hl)

end BO
end Machine4
