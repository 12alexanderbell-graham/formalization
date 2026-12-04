import Closure.MinUncutBCChkUMachine

/-!
# The uncut checker machine: rows, pops, negated comparison (continues `ChkUMachine.lean`)
-/

open StackMachine StackMachines UncutModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace UncutCheck

variable (a b : ℕ)

/-! ## Rows -/

theorem rY_step (si sj : Bool) (cs R D Qs : List Bool) (T : ℕ) : ∀ y : List Bool,
    Runs (M a b) (.run (.rY si sj) ![y, cs, R, D, Qs, List.replicate T true, []])
      (.run (.rC si) ![y.tail, cs, R, D, Qs,
        List.replicate (T + if (y.head?.getD false && (si == sj)) then b else 0) true, []]) 1
  | [] => by sm_step
  | x :: y => by
    cases x <;> cases si <;> cases sj <;>
      (apply Runs.single; simp [step, popS]; try (funext k; fin_cases k <;>
        simp [List.replicate_append_replicate, Nat.add_comm]))

theorem inner (si : Bool) (R Qs : List Bool) : ∀ (cs y D : List Bool) (T : ℕ),
    Runs (M a b) (.run (.rC si) ![y, cs, R, D, Qs, List.replicate T true, []])
      (.run .bk ![(rowCnt b si cs y).2, [], R, cs.reverse ++ D, Qs,
        List.replicate (T + (rowCnt b si cs y).1) true, []]) (2 * cs.length + 1)
  | [], y, D, T => by
    have h : Runs (M a b) (.run (.rC si) ![y, [], R, D, Qs, List.replicate T true, []])
        (.run .bk ![y, [], R, D, Qs, List.replicate T true, []]) 1 := by sm_step
    simpa [rowCnt] using h
  | sj :: cs, y, D, T => by
    have h1 : Runs (M a b) (.run (.rC si) ![y, sj :: cs, R, D, Qs, List.replicate T true, []])
        (.run (.rY si sj) ![y, cs, R, sj :: D, Qs, List.replicate T true, []]) 1 := by sm_step
    have := (h1.trans (rY_step a b si sj cs R (sj :: D) Qs T y)).trans (inner si R Qs cs y.tail (sj :: D) _)
    have e : 1 + 1 + (2 * cs.length + 1) = 2 * (sj :: cs).length + 1 := by simp; omega
    simpa [rowCnt, Nat.add_assoc] using this.cast e

theorem bk_run (y R Qs Tt : List Bool) : ∀ (l C : List Bool),
    Runs (M a b) (.run .bk ![y, C, R, l, Qs, Tt, []]) (.run .rR ![y, l.reverse ++ C, R, [], Qs, Tt, []])
      (l.length + 1)
  | [], C => by sm_step
  | x :: l, C => by
    have h1 : Runs (M a b) (.run .bk ![y, C, R, x :: l, Qs, Tt, []])
        (.run .bk ![y, x :: C, R, l, Qs, Tt, []]) 1 := by sm_step
    have := h1.trans (bk_run y R Qs Tt l (x :: C))
    simpa [Nat.add_comm] using this

theorem rowCnt_le (si : Bool) : ∀ (cs y : List Bool), (rowCnt b si cs y).1 ≤ b * cs.length
  | [], y => by simp [rowCnt]
  | sj :: cs, y => by
    have := rowCnt_le si cs y.tail
    simp only [rowCnt, List.length_cons, Nat.mul_succ]
    split_ifs <;> omega

theorem allCnt_le (cs : List Bool) : ∀ (rs y : List Bool), (allCnt b cs rs y).1 ≤ rs.length * (b * cs.length)
  | [], y => by simp [allCnt]
  | si :: rs, y => by
    have := allCnt_le cs rs (rowCnt b si cs y).2
    have := rowCnt_le b si cs y
    simp only [allCnt, List.length_cons, Nat.succ_mul]; omega

theorem rows (cs Qs : List Bool) : ∀ (rs y : List Bool) (T : ℕ),
    ∃ t ≤ rs.length * (3 * cs.length + 3) + 1,
      Runs (M a b) (.run .rR ![y, cs, rs, [], Qs, List.replicate T true, []])
        (.run .rq ![(allCnt b cs rs y).2, cs, [], [], Qs, List.replicate (T + (allCnt b cs rs y).1) true, []]) t
  | [], y, T => by
    refine ⟨1, by simp, ?_⟩
    have h : Runs (M a b) (.run .rR ![y, cs, [], [], Qs, List.replicate T true, []])
        (.run .rq ![y, cs, [], [], Qs, List.replicate T true, []]) 1 := by sm_step
    simpa [allCnt] using h
  | si :: rs, y, T => by
    have h1 : Runs (M a b) (.run .rR ![y, cs, si :: rs, [], Qs, List.replicate T true, []])
        (.run (.rC si) ![y, cs, rs, [], Qs, List.replicate T true, []]) 1 := by sm_step
    have h2 := inner a b si rs Qs cs y [] T
    have h3 := bk_run a b (rowCnt b si cs y).2 rs Qs
      (List.replicate (T + (rowCnt b si cs y).1) true) (cs.reverse ++ []) []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
    obtain ⟨t, ht, h4⟩ := rows cs Qs rs (rowCnt b si cs y).2 (T + (rowCnt b si cs y).1)
    have e : T + (allCnt b cs (si :: rs) y).1 =
        T + (rowCnt b si cs y).1 + (allCnt b cs rs (rowCnt b si cs y).2).1 := by
      simp only [allCnt]; omega
    have e2 : (allCnt b cs (si :: rs) y).2 = (allCnt b cs rs (rowCnt b si cs y).2).2 := by simp only [allCnt]
    rw [e, e2]
    refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
    have : (rs.length + 1) * (3 * cs.length + 3) = rs.length * (3 * cs.length + 3) + (3 * cs.length + 3) := by
      ring
    simp only [List.length_cons]; omega

/-! ## Comparison -/

theorem halve (Y C L : List Bool) : ∀ (T U : ℕ),
    Runs (M a b) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate T true, []])
      (.run .mb ![Y, C, List.replicate (U + T / 2) true, [], L, [], []]) (T + 1)
  | 0, U => by sm_step
  | 1, U => by
    have h1 : Runs (M a b) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate 1 true, []])
        (.run .h1 ![Y, C, List.replicate U true, [], L, [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .h1 ![Y, C, List.replicate U true, [], L, [], []])
        (.run .mb ![Y, C, List.replicate U true, [], L, [], []]) 1 := by sm_step
    simpa using h1.trans h2
  | T + 2, U => by
    have h1 : Runs (M a b) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate (T + 2) true, []])
        (.run .h1 ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .h1 ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []])
        (.run .h0 ![Y, C, List.replicate (U + 1) true, [], L, List.replicate T true, []]) 1 := by sm_step
    have := (h1.trans h2).trans (halve Y C L T (U + 1))
    have e1 : U + 1 + T / 2 = U + (T + 2) / 2 := by omega
    rw [e1] at this
    exact this.cast (by omega)

theorem mb_run (Y C L : List Bool) : ∀ (U T : ℕ),
    Runs (M a b) (.run .mb ![Y, C, List.replicate U true, [], L, List.replicate T true, []])
      (.run .cB ![Y, C, [], [], L, List.replicate (T + U) true, []]) (U + 1)
  | 0, T => by sm_step
  | U + 1, T => by
    have h1 : Runs (M a b) (.run .mb ![Y, C, List.replicate (U + 1) true, [], L, List.replicate T true, []])
        (.run .mb ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have := h1.trans (mb_run Y C L U (T + 1))
    rw [show T + 1 + U = T + (U + 1) by omega] at this
    exact this.cast (by omega)

theorem sb_ok (Y C L : List Bool) : ∀ (j : ℕ) (h : j < 2 * a + 1) (T : ℕ), j ≤ T →
    Runs (M a b) (.run (.sb ⟨j, h⟩) ![Y, C, [], [], L, List.replicate T true, []])
      (.run .h0 ![Y, C, [], [], L, List.replicate (T - j) true, []]) (j + 1)
  | 0, h, T, _ => by sm_step
  | j + 1, h, T + 1, hj => by
    have h1 : Runs (M a b) (.run (.sb ⟨j + 1, h⟩) ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run (.sb ⟨j, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    have := h1.trans (sb_ok Y C L j (by omega) T (by omega))
    rw [show T + 1 - (j + 1) = T - j by omega]
    exact this.cast (by omega)
  | j + 1, h, 0, hj => by omega

theorem sb_fail (Y C L : List Bool) : ∀ (j : ℕ) (h : j < 2 * a + 1) (T : ℕ), T < j →
    Runs (M a b) (.run (.sb ⟨j, h⟩) ![Y, C, [], [], L, List.replicate T true, []])
      (.run (.dr true 0) ![Y, C, [], [], L, [], []]) (T + 1)
  | 0, h, T, hj => by omega
  | j + 1, h, 0, hj => by sm_step
  | j + 1, h, T + 1, hj => by
    have h1 : Runs (M a b) (.run (.sb ⟨j + 1, h⟩) ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run (.sb ⟨j, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    exact (h1.trans (sb_fail Y C L j (by omega) T (by omega))).cast (by omega)

theorem cmp_run (Y C : List Bool) (T0 : ℕ) : ∀ (L : List Bool) (T : ℕ), T ≤ T0 →
    ∃ t ≤ (L.length + 1) * (2 * a + 2 * T0 + Y.length + C.length + 10),
      Runs (M a b) (.run .cB ![Y, C, [], [], L, List.replicate T true, []]) (out a (!UncutModel.cmp a L T)) t
  | [], T, hT => by
    have h1 : Runs (M a b) (.run .cB ![Y, C, [], [], [], List.replicate T true, []])
        (.run (.dr false 0) ![Y, C, [], [], [], List.replicate T true, []]) 1 := by sm_step
    refine ⟨_, ?_, by simpa [UncutModel.cmp] using fail_drain a b _ _ _ _ _ _ _ h1⟩
    simp; omega
  | false :: L, T, hT => by
    have h1 : Runs (M a b) (.run .cB ![Y, C, [], [], false :: L, List.replicate T true, []])
        (.run (.sb ⟨0, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    have h2 := sb_ok a b Y C L 0 (by omega) T (Nat.zero_le _)
    have h3 := halve a b Y C L T 0
    have h4 := mb_run a b Y C L (0 + T / 2) 0
    simp only [Nat.sub_zero, List.replicate_zero] at h2 h3 h4
    obtain ⟨t, ht, h5⟩ := cmp_run Y C T0 L (T / 2) (le_trans (Nat.div_le_self _ _) hT)
    simp only [Nat.zero_add] at h3 h4
    refine ⟨_, ?_, (((h1.trans h2).trans h3).trans h4).trans (by simpa [UncutModel.cmp] using h5)⟩
    have : T / 2 ≤ T := Nat.div_le_self _ _
    simp only [List.length_cons]; nlinarith
  | true :: L, T, hT => by
    have h1 : Runs (M a b) (.run .cB ![Y, C, [], [], true :: L, List.replicate T true, []])
        (.run (.sb ⟨2 * a, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    by_cases hc : T < 2 * a
    · have h2 := sb_fail a b Y C L (2 * a) (by omega) T hc
      have hv : (!UncutModel.cmp a (true :: L) T) = true := by simp [UncutModel.cmp, hc]
      rw [hv]
      refine ⟨_, ?_, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩
      simp only [List.length_cons, List.length_nil]; nlinarith
    · have h2 := sb_ok a b Y C L (2 * a) (by omega) T (by omega)
      have h3 := halve a b Y C L (T - 2 * a) 0
      have h4 := mb_run a b Y C L (0 + (T - 2 * a) / 2) 0
      simp only [List.replicate_zero, Nat.zero_add] at h3 h4
      obtain ⟨t, ht, h5⟩ := cmp_run Y C T0 L ((T - 2 * a) / 2) (le_trans (Nat.div_le_self _ _) (by omega))
      have hv : UncutModel.cmp a (true :: L) T = UncutModel.cmp a L ((T - 2 * a) / 2) := by
        simp [UncutModel.cmp, hc]
      refine ⟨_, ?_, hv ▸ (((h1.trans h2).trans h3).trans h4).trans h5⟩
      have e1 : T - 2 * a ≤ T0 := by omega
      have e2 : (T - 2 * a) / 2 ≤ T0 := by omega
      simp only [List.length_cons]
      generalize hK : 2 * a + 2 * T0 + Y.length + C.length + 10 = K at ht ⊢
      have : (L.length + 1 + 1) * K = (L.length + 1) * K + K := by ring
      omega

/-! ## The two pops and the verdict -/

theorem pops (Y C L : List Bool) (T : ℕ) :
    ∃ t ≤ (L.length + 1) * (2 * a + 2 * T + Y.length + C.length + 10) + T + Y.length + C.length +
        L.length + 12,
      Runs (M a b) (.run .p0 ![Y, C, [], [], L, List.replicate T true, []]) (out a (verd a L T)) t := by
  match T with
  | 0 =>
    have h1 : Runs (M a b) (.run .p0 ![Y, C, [], [], L, List.replicate 0 true, []])
        (.run (.dr true 0) ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have hv : verd a L 0 = true := by simp [verd]
    rw [hv]
    refine ⟨_, ?_, fail_drain a b _ _ _ _ _ _ _ h1⟩
    simp; nlinarith
  | 1 =>
    have h1 : Runs (M a b) (.run .p0 ![Y, C, [], [], L, List.replicate 1 true, []])
        (.run .p1 ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .p1 ![Y, C, [], [], L, [], []])
        (.run (.dr true 0) ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have hv : verd a L 1 = true := by simp [verd]
    rw [hv]
    refine ⟨_, ?_, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩
    simp; nlinarith
  | T + 2 =>
    have h1 : Runs (M a b) (.run .p0 ![Y, C, [], [], L, List.replicate (T + 2) true, []])
        (.run .p1 ![Y, C, [], [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .p1 ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run .cB ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := cmp_run a b Y C T L T le_rfl
    have hv : verd a L (T + 2) = !UncutModel.cmp a L T := by simp [verd]
    refine ⟨_, ?_, hv ▸ (h1.trans h2).trans h3⟩
    have : (L.length + 1) * (2 * a + 2 * T + Y.length + C.length + 10) ≤
        (L.length + 1) * (2 * a + 2 * (T + 2) + Y.length + C.length + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end UncutCheck
