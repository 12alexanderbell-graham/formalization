import Machine4.OneTapeE

/-!
# Writer B2: `ntm_to_potm` (run 2026-12-11T0428Z)

`K` one-way work tapes over `Option Γ` onto reader A's one work tape over `Option Bool`:
* `Machine4.OneTapeA`: generic lemmas, and the 1:1 reduction `toBool` of an `NTM Γ` to an `NTM Bool`
  (tape `i` over `Option Γ` becomes `card Γ` tapes over `Option Bool`, one-hot);
* `Machine4.OneTapeB`: the one-tape machine `toPOTM` for an `NTM Bool` (layout in that file);
* `Machine4.OneTapeC`, `Machine4.OneTapeD`, `Machine4.OneTapeE`: the right sweep, the left sweep, and the
  macro step (`macroStep`: one compute step of the `NTM` is `2 (3K+1) Jc + 2` compute steps of `toPOTM`,
  `Jc ≤ max head + 2`);
* here: transfer of `haltProb` (both inequalities, through monotonicity and boundedness of `haltProb`), hence
  of `outProb`, and the quadratic time bound.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

/-- Monotonicity of `haltsWithin` in the step budget (copied from `Machine4.IfaceB.potm_haltsWithin_mono`,
not imported because `IfaceB` declares the stub `ntm_to_potm`). -/
theorem potm_hw_mono (M : POTM) (x : List Bool) :
    ∀ {N N' : ℕ} {c : Cfg M}, haltsWithin M x N c → N ≤ N' → haltsWithin M x N' c := by
  intro N
  induction N with
  | zero =>
    intro N' c h _
    cases N' with
    | zero => exact h
    | succ N' =>
      simp only [haltsWithin] at h ⊢
      rcases h with h | h <;> simp [h]
  | succ N ih =>
    intro N' c h hle
    obtain ⟨N', rfl⟩ : ∃ N'', N' = N'' + 1 := ⟨N' - 1, by omega⟩
    simp only [haltsWithin] at h ⊢
    cases hk : M.kind c.q <;> simp only [hk] at h ⊢
    · exact ih h (by omega)
    · exact fun b => ih (h b) (by omega)
    · exact fun b => ih (h b) (by omega)

section Runs

variable {M' : POTM} (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem CRun.hp : ∀ (n : ℕ) {c d : Cfg M'}, CRun M' x n c d →
    ∀ m, haltProb M' O x out (n + m) c = haltProb M' O x out m d := by
  intro n
  induction n with
  | zero => intro c d h m; have h' : c = d := h; subst h'; simp
  | succ n ih =>
    intro c d h m
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [haltProb, h.1]
    exact ih h.2 m

theorem CRun.hp_lt : ∀ (n : ℕ) {c d : Cfg M'}, CRun M' x n c d →
    ∀ m, m < n → haltProb M' O x out m c = 0 := by
  intro n
  induction n with
  | zero => intro c d h m hm; omega
  | succ n ih =>
    intro c d h m hm
    cases m with
    | zero => simp only [haltProb, h.1, haltVal]
    | succ m => simp only [haltProb, h.1]; exact ih h.2 m (by omega)

theorem CRun.hw : ∀ (n : ℕ) {c d : Cfg M'}, CRun M' x n c d →
    ∀ m, (haltsWithin M' x (n + m) c ↔ haltsWithin M' x m d) := by
  intro n
  induction n with
  | zero => intro c d h m; have h' : c = d := h; subst h'; simp
  | succ n ih =>
    intro c d h m
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [haltsWithin, h.1]
    exact ih h.2 m

end Runs

section Final

variable (M : NTM Bool)

theorem rep_init : Rep M.initCfg (initCfg (toPOTM M)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j; simp [initCfg, NTM.initCfg, readT, rd]
  · intro i j; simp [initCfg, NTM.initCfg, readT]; omega
  · intro i j; simp [initCfg, readT]
  · intro j _; simp [initCfg, readT]

variable {M}

theorem rep_flip {c : M.Cfg} {c' : Cfg (toPOTM M)} (hR : Rep c c') (b : Bool) :
    Rep { c with q := M.onFlip c.q b } { c' with q := (toPOTM M).onFlip c'.q b } := by
  obtain ⟨hq, hin, hwh, hqry, hqh, hT⟩ := hR
  refine ⟨?_, hin, hwh, hqry, hqh, hT⟩
  simp only; rw [hq]; rfl

theorem rep_ans {c : M.Cfg} {c' : Cfg (toPOTM M)} (hR : Rep c c') (b : Bool) :
    Rep { c with q := M.onAnswer c.q b } { c' with q := (toPOTM M).onAnswer c'.q b } := by
  obtain ⟨hq, hin, hwh, hqry, hqh, hT⟩ := hR
  refine ⟨?_, hin, hwh, hqry, hqh, hT⟩
  simp only; rw [hq]; rfl

theorem rep_kind {c : M.Cfg} {c' : Cfg (toPOTM M)} (hR : Rep c c') :
    (toPOTM M).kind c'.q = M.kind c.q := by
  rw [hR.1]; rfl

variable (O : StatelessOracle) (x : List Bool) (out : Bool)

/-- Each step of the `NTM` costs at least one step of `toPOTM`. -/
theorem hpA : ∀ (N : ℕ) (c : M.Cfg) (c' : Cfg (toPOTM M)), Rep c c' →
    haltProb (toPOTM M) O x out N c' ≤ M.haltProb O x out N c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c c' hR
  have hk := rep_kind hR
  cases N with
  | zero => simp only [haltProb, NTM.haltProb, hk]; exact le_rfl
  | succ n =>
    cases hkc : M.kind c.q with
    | compute =>
      obtain ⟨c'', hrun, hR''⟩ := macroStep x hR hkc
      by_cases hT : n + 1 < 2 * ((3 * M.K + 1) * Jc c) + 2
      · rw [CRun.hp_lt O x out _ hrun _ hT]
        exact (ntm_hp_bounds M O x out _ _).1
      · obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * ((3 * M.K + 1) * Jc c) + 2 + m := ⟨_, (Nat.add_sub_of_le
          (not_lt.mp hT)).symm⟩
        rw [hm, CRun.hp O x out _ hrun m]
        calc haltProb (toPOTM M) O x out m c'' ≤ M.haltProb O x out m (M.stepCompute x c) :=
              ih m (by omega) _ _ hR''
          _ = M.haltProb O x out (m + 1) c := by simp only [NTM.haltProb, hkc]
          _ ≤ M.haltProb O x out (2 * ((3 * M.K + 1) * Jc c) + 2 + m) c :=
              ntm_hp_mono M O x out c (by omega)
    | flip =>
      simp only [haltProb, NTM.haltProb, hk, hkc]
      have h1 := ih n (by omega) _ _ (rep_flip hR false)
      have h2 := ih n (by omega) _ _ (rep_flip hR true)
      linarith
    | query =>
      simp only [haltProb, NTM.haltProb, hk, hkc]
      rw [tapeContent_congr _ _ hR.2.2.2.1]
      have h1 := ih n (by omega) _ _ (rep_ans hR true)
      have h2 := ih n (by omega) _ _ (rep_ans hR false)
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left h1 p0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr p1)
      linarith
    | accept => simp only [haltProb, NTM.haltProb, hk, hkc]; exact le_rfl
    | reject => simp only [haltProb, NTM.haltProb, hk, hkc]; exact le_rfl

/-- Conversely, with enough steps `toPOTM` does at least as well. -/
theorem hpB : ∀ (N : ℕ) (c : M.Cfg) (c' : Cfg (toPOTM M)), Rep c c' →
    ∃ N', M.haltProb O x out N c ≤ haltProb (toPOTM M) O x out N' c' := by
  intro N
  induction N with
  | zero =>
    intro c c' hR
    exact ⟨0, by simp only [haltProb, NTM.haltProb, rep_kind hR]; exact le_rfl⟩
  | succ n ih =>
    intro c c' hR
    have hk := rep_kind hR
    cases hkc : M.kind c.q with
    | compute =>
      obtain ⟨c'', hrun, hR''⟩ := macroStep x hR hkc
      obtain ⟨N', h⟩ := ih _ _ hR''
      refine ⟨2 * ((3 * M.K + 1) * Jc c) + 2 + N', ?_⟩
      rw [CRun.hp O x out _ hrun N']
      simp only [NTM.haltProb, hkc]
      exact h
    | flip =>
      obtain ⟨N0, h0⟩ := ih _ _ (rep_flip hR false)
      obtain ⟨N1, h1⟩ := ih _ _ (rep_flip hR true)
      refine ⟨max N0 N1 + 1, ?_⟩
      simp only [haltProb, NTM.haltProb, hk, hkc]
      have e0 := potm_hp_mono _ O x out { c' with q := (toPOTM M).onFlip c'.q false } (le_max_left N0 N1)
      have e1 := potm_hp_mono _ O x out { c' with q := (toPOTM M).onFlip c'.q true } (le_max_right N0 N1)
      linarith
    | query =>
      obtain ⟨N0, h0⟩ := ih _ _ (rep_ans hR true)
      obtain ⟨N1, h1⟩ := ih _ _ (rep_ans hR false)
      refine ⟨max N0 N1 + 1, ?_⟩
      simp only [haltProb, NTM.haltProb, hk, hkc]
      rw [tapeContent_congr _ _ hR.2.2.2.1]
      have e0 := potm_hp_mono _ O x out { c' with q := (toPOTM M).onAnswer c'.q true } (le_max_left N0 N1)
      have e1 := potm_hp_mono _ O x out { c' with q := (toPOTM M).onAnswer c'.q false } (le_max_right N0 N1)
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left (h0.trans e0) p0
      have := mul_le_mul_of_nonneg_left (h1.trans e1) (sub_nonneg.mpr p1)
      linarith
    | accept => exact ⟨1, by simp only [haltProb, NTM.haltProb, hk, hkc]; exact le_rfl⟩
    | reject => exact ⟨1, by simp only [haltProb, NTM.haltProb, hk, hkc]; exact le_rfl⟩

theorem outProb_potm : outProb (toPOTM M) O x out = M.outProb O x out := by
  have hR0 := rep_init M
  unfold outProb NTM.outProb
  have hb1 : BddAbove (Set.range fun N => haltProb (toPOTM M) O x out N (initCfg (toPOTM M))) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact (potm_hp_bounds _ O x out N _).2⟩
  have hb2 : BddAbove (Set.range fun N => M.haltProb O x out N M.initCfg) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact (ntm_hp_bounds M O x out N _).2⟩
  apply le_antisymm
  · exact ciSup_mono hb2 fun N => hpA O x out N _ _ hR0
  · exact ciSup_le fun N => by
      obtain ⟨N', h⟩ := hpB O x out N _ _ hR0
      exact h.trans (le_ciSup hb1 N')

/-- The time bound, with a bound `B` on the head positions. -/
theorem timeB : ∀ (N B : ℕ) (c : M.Cfg) (c' : Cfg (toPOTM M)), Rep c c' → (∀ i, c.workHead i ≤ B) →
    M.haltsWithin x N c →
    haltsWithin (toPOTM M) x (N * (2 * (3 * M.K + 1) * (B + N + 2) + 2)) c' := by
  intro N
  induction N with
  | zero =>
    intro B c c' hR hB h
    simp only [NTM.haltsWithin] at h
    simp only [zero_mul, haltsWithin, rep_kind hR]
    exact h
  | succ n ih =>
    intro B c c' hR hB h
    have hk := rep_kind hR
    set Q := 2 * (3 * M.K + 1) * (B + (n + 1) + 2) + 2 with hQ
    have hQ1 : 1 ≤ Q := by omega
    have hsplit : (n + 1) * Q = (n * Q + Q - 1) + 1 := by rw [Nat.succ_mul]; omega
    simp only [NTM.haltsWithin] at h
    cases hkc : M.kind c.q with
    | compute =>
      rw [hkc] at h
      obtain ⟨c'', hrun, hR''⟩ := macroStep x hR hkc
      have hB' : ∀ i, (M.stepCompute x c).workHead i ≤ B + 1 := fun i => by
        rw [ntm_step_dres]; exact (hN_le x c i).trans (by have := hB i; omega)
      have h2 := ih (B + 1) _ _ hR'' hB' h
      rw [show B + 1 + n + 2 = B + (n + 1) + 2 by omega, ← hQ] at h2
      have hJ := Jc_le c hB
      have e1 : (3 * M.K + 1) * Jc c ≤ (3 * M.K + 1) * (B + (n + 1) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have e2 : 2 * (3 * M.K + 1) * (B + (n + 1) + 2) = 2 * ((3 * M.K + 1) * (B + (n + 1) + 2)) := by
        ring
      refine potm_hw_mono _ x ((CRun.hw x _ hrun _).2 h2) ?_
      rw [Nat.succ_mul]
      omega
    | flip =>
      rw [hkc] at h
      rw [hsplit]
      simp only [haltsWithin, hk, hkc]
      intro b
      refine potm_hw_mono _ x (ih B _ _ (rep_flip hR b) hB (h b)) ?_
      have : 2 * (3 * M.K + 1) * (B + n + 2) + 2 ≤ Q := by
        rw [hQ]; have := Nat.mul_le_mul_left (2 * (3 * M.K + 1)) (show B + n + 2 ≤ B + (n + 1) + 2 by omega)
        omega
      have := Nat.mul_le_mul_left n this
      omega
    | query =>
      rw [hkc] at h
      rw [hsplit]
      simp only [haltsWithin, hk, hkc]
      intro b
      refine potm_hw_mono _ x (ih B _ _ (rep_ans hR b) hB (h b)) ?_
      have : 2 * (3 * M.K + 1) * (B + n + 2) + 2 ≤ Q := by
        rw [hQ]; have := Nat.mul_le_mul_left (2 * (3 * M.K + 1)) (show B + n + 2 ≤ B + (n + 1) + 2 by omega)
        omega
      have := Nat.mul_le_mul_left n this
      omega
    | accept => rw [hsplit]; simp only [haltsWithin, hk, hkc]
    | reject => rw [hsplit]; simp only [haltsWithin, hk, hkc]

end Final

/-- Writer B2. -/
theorem ntm_to_potm {Γ : Type} [Fintype Γ] (M : NTM Γ) :
    ∃ (M' : POTM) (a : ℕ), ∀ x : List Bool,
      (∀ (O : StatelessOracle) (out : Bool), outProb M' O x out = M.outProb O x out) ∧
      ∀ N : ℕ, M.haltsWithin x N M.initCfg → haltsWithin M' x (a * (N + 1) ^ 2) (initCfg M') := by
  refine ⟨toPOTM (toBool M), 4 * (3 * (toBool M).K + 1) + 2, fun x => ⟨fun O out => ?_, fun N hN => ?_⟩⟩
  · rw [outProb_potm, outProb_toBool]
  · have h1 := (haltsWithin_toBool M x N).2 hN
    have h2 := timeB x N 0 _ _ (rep_init (toBool M)) (fun _ => le_refl 0) h1
    refine potm_hw_mono _ x h2 ?_
    have hW : 0 ≤ 3 * (toBool M).K + 1 := Nat.zero_le _
    nlinarith [Nat.zero_le ((3 * (toBool M).K + 1) * N), Nat.zero_le ((3 * (toBool M).K + 1) * N * N),
      Nat.zero_le (N * N)]

#print axioms ntm_to_potm

end Machine4
