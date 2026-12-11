import Machine4.OneTapeD

/-!
# Writer B2, part E: the boundary steps, the turn-around, the sweeps as runs, and the macro step.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

variable {M : NTM Bool}

theorem hN_le (x : List Bool) (c : M.Cfg) (i : Fin M.K) : hN x c i ≤ c.workHead i + 1 := by
  unfold hN
  cases ((dres x c).2.2.1 i).2 <;> simp only [Move.apply] <;> omega

/-- The last step of the left sweep (at cell 0): the input and query actions. -/
theorem lend (x : List Bool) {c : M.Cfg} {f0 : ℕ → Sym} {c' : Cfg (toPOTM M)}
    (hT : TapeRep c f0) (hI : LInv x c f0 0 0 c') :
    (toPOTM M).kind c'.q = .compute ∧ Rep (M.stepCompute x c) (stepCompute (toPOTM M) x c') := by
  have hsw := hsw_L hI
  obtain ⟨hr, hj, hin, hqry, hqh, hwh, htape, rr, hrr, hq⟩ := hI
  refine ⟨by rw [hq]; rfl, ?_⟩
  have hsw' : readT c'.work c'.workHead = some true := by rw [hsw]; simp [f1, roleOf_zero]
  have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
      (readT c'.qry c'.qryHead) =
      (St.bnd (dres x c).1, some true, (dres x c).2.2.2.1, (dres x c).2.1, .stay, (dres x c).2.2.2.2) := by
    rw [hq, hsw', toPOTM_delta]
    simp only [pdelta, hrr, roleOf_zero, ↓reduceIte]
    all_goals rfl
  rw [potm_step _ _ _ hd, ntm_step_dres]
  have hfin : ∀ j' r', r' < 3 * M.K + 1 →
      readT (writeT c'.work c'.workHead (some true)) ((3 * M.K + 1) * j' + r') = T2 x c f0 j' r' := by
    intro j' r' hr'
    rw [← hsw', readT_writeT_self, htape j' r' hr']
    by_cases h0 : j' = 0 ∧ r' = 0
    · obtain ⟨rfl, rfl⟩ := h0
      rw [if_neg (by simp [lexlt])]
      simp [T1, T2, hj, f1, f2, roleOf_zero]
    · rw [if_pos (by simp only [lexlt]; omega)]
  refine ⟨rfl, by simp only; rw [hin], by simp only [Move.apply]; rw [hwh]; simp, ?_, by simp only; rw [hqh], ?_⟩
  · simp only; funext k; rw [readT_writeT, readT_writeT, hqry, hqh]
  · refine ⟨fun i j' => ?_, fun i j' => ?_, fun i j' => ?_, fun j' hj' => ?_⟩
    · simp only
      rw [hfin _ _ (by omega), rd_wr]
      have hge := Jc_ge c i
      unfold T2
      split_ifs with h1 h2 h2
      · simp [f2, roleOf_d, h2]
      · simp only [f2, roleOf_d, h2, if_false]; exact hT.1 i j'
      · exfalso; omega
      · exact hT.1 i j'
    · simp only
      rw [hfin _ _ (by omega)]
      have hge := Jc_ge c i
      have hle := hN_le x c i
      unfold T2
      split_ifs with h1
      · simp [f2, roleOf_a]
      · rw [hT.2.1 i j']
        constructor <;> intro h <;> omega
    · simp only
      rw [hfin _ _ (by omega)]
      unfold T2
      split_ifs with h1
      · simp only [f2, roleOf_c]
        split_ifs
        · simp
        · exact hT.2.2.1 i j'
      · exact hT.2.2.1 i j'
    · simp only
      rw [hfin _ _ (by omega)]
      unfold T2
      split_ifs with h1
      · simp [f2, roleOf_zero, hj']
      · exact hT.2.2.2 j' hj'

/-- The turn-around step: `M.delta` is applied. -/
theorem rturn (x : List Bool) {c : M.Cfg} {f0 : ℕ → Sym} {c' : Cfg (toPOTM M)}
    (hI : RInv c f0 (Jc c) 0 c') :
    (toPOTM M).kind c'.q = .compute ∧ LInv x c f0 (Jc c - 1) (3 * M.K) (stepCompute (toPOTM M) x c') := by
  obtain ⟨hr, hin, hqry, hqh, hwh, htape, rr, buf, sym, z, hrr, hq, hbuf, hsym⟩ := hI
  refine ⟨by rw [hq]; rfl, ?_⟩
  have hJ := Jc_pos c
  have hsw : readT c'.work c'.workHead = f0 ((3 * M.K + 1) * Jc c + 0) := by
    rw [hwh, htape _ _ hr, if_neg (by simp only [lexlt]; omega)]
  have hcond : (∀ i, stgAt c (Jc c) 0 i = .done) ∧ decide (Jc c = 0) = false := by
    refine ⟨fun i => ?_, by simp; omega⟩
    have := Jc_ge c i
    exact stgAt_done (by omega) (by omega) (by omega)
  have hsym' : sym = fun i => rd (c.work i) (c.workHead i) :=
    funext fun i => (hsym i (by have := Jc_ge c i; simp only [lexlt]; omega)).1
  have hz : z = fun i => decide (c.workHead i = 0) :=
    funext fun i => (hsym i (by have := Jc_ge c i; simp only [lexlt]; omega)).2
  have hpend : (fun _ => false) = pendAt x c (Jc c - 1) (3 * M.K) := by
    funext i
    have := Jc_ge c i
    have := i.2
    cases hm : mvOf x c i with
    | left => rw [pendAt_of_left hm]; symm; rw [decide_eq_false_iff_not]; omega
    | stay => rw [pendAt_of_stay hm]
    | right => rw [pendAt_of_right hm]; symm; rw [decide_eq_false_iff_not]; omega
  have hwf : false = wfAt c (Jc c - 1) (3 * M.K) := by
    unfold wfAt
    symm
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro i' h; have := i'.2; omega
  have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
      (readT c'.qry c'.qryHead) =
      (St.lf (dres x c).1 (dres x c).2.1 (dres x c).2.2.2.1 (dres x c).2.2.2.2
        (fun i => ((dres x c).2.2.1 i).1) (mvOf x c) (pendAt x c (Jc c - 1) (3 * M.K))
        (wfAt c (Jc c - 1) (3 * M.K)) (rlast M.K),
        readT c'.work c'.workHead, readT c'.qry c'.qryHead, .stay, .left, .stay) := by
    rw [hq, toPOTM_delta]
    simp only [pdelta, hrr, roleOf_zero]
    rw [if_pos hcond, ← hpend, ← hwf, hin, hsym', hz, hqry, hqh]
    all_goals rfl
  rw [potm_step _ _ _ hd]
  have hm : (3 * M.K + 1) * Jc c = (3 * M.K + 1) * (Jc c - 1) + (3 * M.K + 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  refine ⟨by omega, by omega, hin, ?_, hqh, ?_, ?_, rlast M.K, rfl, rfl⟩
  · simp only; rw [readT_writeT_self, hqry]
  · simp only [Move.apply]; rw [hwh]; omega
  · intro j' r' hr'
    simp only
    rw [readT_writeT_self, htape j' r' hr']
    by_cases hj' : j' < Jc c
    · rw [if_pos (by simp only [lexlt]; omega), if_neg (by simp only [lexlt]; omega), T1, if_pos hj']
    · rw [if_neg (by simp only [lexlt]; omega), if_pos (by simp only [lexlt]; omega), T2, if_neg hj']

/-- The first step of a simulated compute step. -/
theorem bstep (x : List Bool) {c : M.Cfg} {c' : Cfg (toPOTM M)} (hR : Rep c c')
    (hk : M.kind c.q = .compute) :
    (toPOTM M).kind c'.q = .compute ∧ RInv c (readT c'.work) 0 0 (stepCompute (toPOTM M) x c') := by
  obtain ⟨hq, hin, hwh, hqry, hqh, hT⟩ := hR
  refine ⟨by rw [hq]; exact hk, ?_⟩
  have hd : (toPOTM M).delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead)
      (readT c'.qry c'.qryHead) =
      (St.rd c.q ⟨0, by omega⟩ true none (fun _ => .nf) (fun _ => none) (fun _ => false),
        readT c'.work c'.workHead, readT c'.qry c'.qryHead, .stay, .stay, .stay) := by
    rw [hq, toPOTM_delta]; rfl
  rw [potm_step _ _ _ hd]
  have hstg : stgAt c 0 0 = fun _ => .nf := funext fun i => stgAt_nf (by omega)
  refine ⟨by omega, hin, by simp only; rw [readT_writeT_self, hqry], hqh,
    by simp only [Move.apply]; rw [hwh]; simp, ?_, ⟨0, by omega⟩, none, fun _ => none, fun _ => false,
    rfl, ?_, by intro h; omega, by intro i h; simp only [lexlt] at h; omega⟩
  · intro j' r' hr'
    simp only
    rw [readT_writeT_self, if_neg (by simp only [lexlt]; omega)]
  · rw [hstg]; rfl

theorem rrun (x : List Bool) {c : M.Cfg} {f0 : ℕ → Sym} (hT : TapeRep c f0) :
    ∀ (n j r : ℕ) (c' : Cfg (toPOTM M)), RInv c f0 j r c' →
      (3 * M.K + 1) * j + r + n ≤ (3 * M.K + 1) * Jc c →
      ∃ j2 r2 c'', CRun (toPOTM M) x n c' c'' ∧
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
    obtain ⟨hk, j2, r2, hr2, hpos, hI2⟩ := rstep x hT hI hj
    obtain ⟨j3, r3, c'', hrun, hpos3, hI3⟩ := ih j2 r2 _ hI2 (by omega)
    exact ⟨j3, r3, c'', ⟨hk, hrun⟩, by omega, hI3⟩

theorem lrun (x : List Bool) {c : M.Cfg} {f0 : ℕ → Sym} (hT : TapeRep c f0) :
    ∀ (n j r : ℕ) (c' : Cfg (toPOTM M)), LInv x c f0 j r c' → n ≤ (3 * M.K + 1) * j + r →
      ∃ j2 r2 c'', CRun (toPOTM M) x n c' c'' ∧
        (3 * M.K + 1) * j2 + r2 + n = (3 * M.K + 1) * j + r ∧ LInv x c f0 j2 r2 c'' := by
  intro n
  induction n with
  | zero => intro j r c' hI _; exact ⟨j, r, c', rfl, rfl, hI⟩
  | succ n ih =>
    intro j r c' hI hle
    have h00 : ¬ (j = 0 ∧ r = 0) := by
      rintro ⟨rfl, rfl⟩; simp at hle
    obtain ⟨hk, j2, r2, hr2, hpos, hI2⟩ := lstep x hT hI h00
    obtain ⟨j3, r3, c'', hrun, hpos3, hI3⟩ := ih j2 r2 _ hI2 (by omega)
    exact ⟨j3, r3, c'', ⟨hk, hrun⟩, by omega, hI3⟩

/-- The macro step: one compute step of the `NTM` costs `2 (3K+1) Jc + 2` steps. -/
theorem macroStep (x : List Bool) {c : M.Cfg} {c' : Cfg (toPOTM M)} (hR : Rep c c')
    (hk : M.kind c.q = .compute) :
    ∃ c'', CRun (toPOTM M) x (2 * ((3 * M.K + 1) * Jc c) + 2) c' c'' ∧ Rep (M.stepCompute x c) c'' := by
  have hT : TapeRep c (readT c'.work) := hR.2.2.2.2.2
  obtain ⟨hk1, hI1⟩ := bstep x hR hk
  obtain ⟨j2, r2, c2, hrun2, hpos2, hI2⟩ :=
    rrun x hT ((3 * M.K + 1) * Jc c) 0 0 _ hI1 (by simp)
  have hr2 := hI2.1
  obtain ⟨hj2, hr2'⟩ : j2 = Jc c ∧ r2 = 0 := (pos_inj hr2 (by omega)).1 (by simp at hpos2; omega)
  subst hj2 hr2'
  obtain ⟨hk3, hI3⟩ := rturn x hI2
  have hJ := Jc_pos c
  have hm : (3 * M.K + 1) * Jc c = (3 * M.K + 1) * (Jc c - 1) + (3 * M.K + 1) := by
    rw [← Nat.mul_succ]; congr 1; omega
  obtain ⟨j4, r4, c4, hrun4, hpos4, hI4⟩ :=
    lrun x hT ((3 * M.K + 1) * (Jc c - 1) + 3 * M.K) _ _ _ hI3 le_rfl
  have hr4 := hI4.1
  have hz : (3 * M.K + 1) * j4 + r4 = 0 := by omega
  have hj4 : j4 = 0 := by
    rcases Nat.eq_zero_or_pos j4 with h | h
    · exact h
    · have := Nat.mul_le_mul_left (3 * M.K + 1) h; omega
  have hr4' : r4 = 0 := by subst hj4; omega
  subst hj4 hr4'
  obtain ⟨hk5, hR5⟩ := lend x hT hI4
  refine ⟨_, ?_, hR5⟩
  have h1 : CRun (toPOTM M) x 1 c' (stepCompute _ x c') := ⟨hk1, rfl⟩
  have h3 : CRun (toPOTM M) x 1 c2 (stepCompute _ x c2) := ⟨hk3, rfl⟩
  have h5 : CRun (toPOTM M) x 1 c4 (stepCompute _ x c4) := ⟨hk5, rfl⟩
  have := (((h1.trans hrun2).trans h3).trans hrun4).trans h5
  rw [show 2 * ((3 * M.K + 1) * Jc c) + 2 =
    1 + (3 * M.K + 1) * Jc c + 1 + ((3 * M.K + 1) * (Jc c - 1) + 3 * M.K) + 1 by omega]
  exact this

end Machine4
