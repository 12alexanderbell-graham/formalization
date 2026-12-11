import Machine4.NtmBtmE

/-!
# Writer N: `ntm_to_btm'` (run 2026-12-11T0828Z)

An `NTM Γ` run on `bEnc w` becomes the `BTM (G Γ)` `NB.toB M` run on reader B's blank-free word `w`:
* `Machine4.NtmBtmA`: the machine `NB.toB M`, views of configurations, generic lemmas on deterministic runs;
* `Machine4.NtmBtmB`, `Machine4.NtmBtmC`: the initial phase (`6 |w| + 2` steps: copy `w` as `bEnc w` onto a work
  tape, return its head to cell 0, mark cell 0 of the query-copy tape), the representation `RepV`, one step per
  compute step or flip;
* `Machine4.NtmBtmD`, `Machine4.NtmBtmE`: the query macro (`2 h + 2 p + 5` steps including the `ask`, `h` the
  query head, `p` the length of the query word);
* here: stability of `haltProb` once all branches have halted, the simulation (`sim_main`, budget
  `n (4 S + 4 n + 8)` for `n` `NTM` steps when the query head and query tape length are `≤ S`), and the theorem
  with `a = 8`.
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind readT writeT tapeContent haltVal StatelessOracle)

/-! ## `haltProb` of an `NTM`: bounds, monotonicity, stability -/

theorem haltVal_nonneg (k : Kind) (out : Bool) : 0 ≤ haltVal k out := by
  cases k <;> cases out <;> simp [haltVal]

theorem haltVal_le_one (k : Kind) (out : Bool) : haltVal k out ≤ 1 := by
  cases k <;> cases out <;> simp [haltVal]

section NTMlemmas

variable {Γ : Type} (M : NTM Γ) (O : StatelessOracle) (x : List Bool) (out : Bool)

theorem hp_bounds : ∀ (N : ℕ) (c : M.Cfg), 0 ≤ M.haltProb O x out N c ∧ M.haltProb O x out N c ≤ 1 := by
  intro N
  induction N with
  | zero => intro c; simp only [NTM.haltProb]; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
  | succ N ih =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onFlip c.q false }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onFlip c.q true }
      constructor <;> nlinarith
    · obtain ⟨a0, a1⟩ := ih { c with q := M.onAnswer c.q true }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      constructor <;> nlinarith
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
    · exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩

theorem hp_succ : ∀ (N : ℕ) (c : M.Cfg), M.haltProb O x out N c ≤ M.haltProb O x out (N + 1) c := by
  intro N
  induction N with
  | zero =>
    intro c
    simp only [NTM.haltProb]
    cases M.kind c.q <;> simp only [haltVal, le_refl]
    · exact (hp_bounds M O x out 0 _).1
    · have h1 := haltVal_nonneg (M.kind (M.onFlip c.q false)) out
      have h2 := haltVal_nonneg (M.kind (M.onFlip c.q true)) out
      simp only [haltVal] at h1 h2
      linarith
    · have h1 := haltVal_nonneg (M.kind (M.onAnswer c.q true)) out
      have h2 := haltVal_nonneg (M.kind (M.onAnswer c.q false)) out
      simp only [haltVal] at h1 h2
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_nonneg p0 h1
      have := mul_nonneg (sub_nonneg.mpr p1) h2
      linarith
  | succ N ih =>
    intro c
    rw [NTM.haltProb, NTM.haltProb]
    cases M.kind c.q
    · exact ih _
    · have := ih { c with q := M.onFlip c.q false }
      have := ih { c with q := M.onFlip c.q true }
      linarith
    · have h1 := ih { c with q := M.onAnswer c.q true }
      have h2 := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := O.prob_le_one (tapeContent c.qry)
      have := mul_le_mul_of_nonneg_left h1 p0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr p1)
      linarith
    · exact le_rfl
    · exact le_rfl

theorem hp_mono (c : M.Cfg) {N N' : ℕ} (h : N ≤ N') :
    M.haltProb O x out N c ≤ M.haltProb O x out N' c := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hp_succ M O x out _ c)

/-- Once every branch has halted within `N` steps, `haltProb` no longer changes. -/
theorem hp_stable : ∀ (N : ℕ) (c : M.Cfg), M.haltsWithin x N c →
    ∀ k, M.haltProb O x out (N + k) c = M.haltProb O x out N c := by
  intro N
  induction N with
  | zero =>
    intro c h k
    simp only [NTM.haltsWithin] at h
    cases k with
    | zero => rfl
    | succ k =>
      rw [zero_add, NTM.haltProb, NTM.haltProb]
      rcases h with h | h <;> rw [h]
  | succ N ih =>
    intro c h k
    rw [show N + 1 + k = (N + k) + 1 by omega, NTM.haltProb, NTM.haltProb]
    simp only [NTM.haltsWithin] at h
    cases hk : M.kind c.q <;> rw [hk] at h <;> simp only
    · exact ih _ h k
    · rw [ih _ (h false) k, ih _ (h true) k]
    · rw [ih _ (h true) k, ih _ (h false) k]

theorem outProb_eq {N : ℕ} (h : M.haltsWithin x N M.initCfg) :
    M.outProb O x out = M.haltProb O x out N M.initCfg := by
  unfold NTM.outProb
  have hle : ∀ n, M.haltProb O x out n M.initCfg ≤ M.haltProb O x out N M.initCfg := by
    intro n
    rcases le_total n N with hn | hn
    · exact hp_mono M O x out _ hn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hp_stable M O x out N _ h k]
  apply le_antisymm (ciSup_le hle)
  exact le_ciSup ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩ N

theorem writeT_length (t : List (Option Bool)) (i : ℕ) (s : Option Bool) :
    (writeT t i s).length ≤ max t.length (i + 1) := by
  unfold writeT
  split_ifs with h
  · simp
  · simp; omega

theorem step_qry (c : M.Cfg) :
    (M.stepCompute x c).qryHead ≤ c.qryHead + 1 ∧
      (M.stepCompute x c).qry.length ≤ max c.qry.length (c.qryHead + 1) := by
  rw [stepCompute_eq]
  refine ⟨?_, writeT_length _ _ _⟩
  simp only
  cases (M.delta c.q (x[c.inHead]?) (fun i => rd (c.work i) (c.workHead i)) (readT c.qry c.qryHead)).2.2.2.2 <;>
    simp [Move.apply] <;> omega

end NTMlemmas

/-! ## The simulation -/

variable {Γ : Type} {M : NTM Γ} (w : List BS) (x : List Bool)

theorem halted_case {c' : (toB M).Cfg} {b : Bool} (hn : (toB M).next w c' = .halted b) (T : ℕ) :
    (toB M).haltsBy w T c' ∧ ∀ (O : List BS → ℝ) (out : Bool),
      (toB M).pOut w O out T c' = if b = out then 1 else 0 := by
  cases T with
  | zero => exact ⟨by simp only [BTM.haltsBy, hn], fun O out => by simp only [BTM.pOut, hn]⟩
  | succ T => exact ⟨by simp only [BTM.haltsBy, hn], fun O out => by simp only [BTM.pOut, hn]⟩

theorem sim_main : ∀ (n S : ℕ) (c : M.Cfg) (c' : (toB M).Cfg), RepV M x c (view c') →
    c.qryHead ≤ S → c.qry.length ≤ S → M.haltsWithin x n c →
    ∀ T, n * (4 * S + 4 * n + 8) ≤ T →
      (toB M).haltsBy w T c' ∧ ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
        (toB M).pOut w O.acc out T c' = M.haltProb (oA O) x out n c := by
  intro n
  induction n with
  | zero =>
    intro S c c' hR _ _ hH T _
    simp only [NTM.haltsWithin] at hH
    rcases hH with hk | hk
    · obtain ⟨h1, h2⟩ := halted_case w ((sim_halt w x hR).1 hk) T
      refine ⟨h1, fun O out => ?_⟩
      rw [h2, NTM.haltProb, hk]; cases out <;> simp [haltVal]
    · obtain ⟨h1, h2⟩ := halted_case w ((sim_halt w x hR).2 hk) T
      refine ⟨h1, fun O out => ?_⟩
      rw [h2, NTM.haltProb, hk]; cases out <;> simp [haltVal]
  | succ n ih =>
    intro S c c' hR hS hL hH T hT
    simp only [NTM.haltsWithin] at hH
    cases hk : M.kind c.q
    · -- compute
      rw [hk] at hH
      obtain ⟨c1, hn, hR1⟩ := sim_compute w x hR hk
      obtain ⟨hq1, hq2⟩ := step_qry M x c
      have hT1 : 1 ≤ T := le_trans (by nlinarith) hT
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      have := ih (S + 1) _ c1 hR1 (by omega) (by omega) hH T' (by nlinarith)
      refine ⟨by simp only [BTM.haltsBy, hn]; exact this.1, fun O out => ?_⟩
      simp only [BTM.pOut, hn, NTM.haltProb, hk]
      exact this.2 O out
    · -- flip
      rw [hk] at hH
      obtain ⟨hn, hR1⟩ := sim_flip w x hR hk
      have hT1 : 1 ≤ T := le_trans (by nlinarith) hT
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      have h0 := ih S _ _ (hR1 false) hS hL (hH false) T' (by nlinarith)
      have h1 := ih S _ _ (hR1 true) hS hL (hH true) T' (by nlinarith)
      refine ⟨by simp only [BTM.haltsBy, hn]; exact ⟨h1.1, h0.1⟩, fun O out => ?_⟩
      simp only [BTM.pOut, hn, NTM.haltProb, hk]
      rw [h0.2 O out, h1.2 O out]
      ring
    · -- query
      rw [hk] at hH
      obtain ⟨ca, k, ha, hask, hb⟩ := sim_query w x hR hk
      obtain ⟨cb0, hd0, hR0⟩ := hb false
      obtain ⟨cb1, hd1, hR1⟩ := hb true
      have hp := tapeContent_length_le c.qry
      set h := c.qryHead
      set p := (tapeContent c.qry).length
      have hTq : 2 * h + 2 * p + 5 + n * (4 * S + 4 * n + 8) ≤ T := le_trans (by nlinarith) hT
      obtain ⟨T'', rfl⟩ : ∃ T'', T = (h + p + 2) + ((p + h + 2 + T'') + 1) :=
        ⟨T - (2 * h + 2 * p + 5), by omega⟩
      have e0 := ih S _ _ hR0 hS hL (hH false) T'' (by nlinarith)
      have e1 := ih S _ _ hR1 hS hL (hH true) T'' (by nlinarith)
      refine ⟨?_, fun O out => ?_⟩
      · rw [DRun.haltsBy w ha, BTM.haltsBy, hask]
        exact ⟨(DRun.haltsBy w hd1 T'').2 e1.1, (DRun.haltsBy w hd0 T'').2 e0.1⟩
      · rw [DRun.pOut w _ _ ha, BTM.pOut, hask]
        simp only
        rw [DRun.pOut w _ _ hd1, DRun.pOut w _ _ hd0, e1.2, e0.2, NTM.haltProb, hk]
        rfl
    · -- accept
      obtain ⟨h1, h2⟩ := halted_case w ((sim_halt w x hR).1 hk) T
      refine ⟨h1, fun O out => ?_⟩
      rw [h2, NTM.haltProb, hk]; cases out <;> simp [haltVal]
    · -- reject
      obtain ⟨h1, h2⟩ := halted_case w ((sim_halt w x hR).2 hk) T
      refine ⟨h1, fun O out => ?_⟩
      rw [h2, NTM.haltProb, hk]; cases out <;> simp [haltVal]

end NB

/-- Writer N. -/
theorem ntm_to_btm' {Γ : Type} [Fintype Γ] (M : NTM Γ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : BTM Γ') (a : ℕ), ∀ w : List ReaderLat4B.Sym,
      ReaderLat4B.Sym.blank ∉ w → ∀ N : ℕ, M.haltsWithin (bEnc w) N M.initCfg →
        ∀ T : ℕ, a * (N + w.length + 1) ^ 2 ≤ T →
          M'.haltsBy w T M'.initCfg ∧
          ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
            M'.pOut w O.acc out T M'.initCfg = M.outProb (oA O) (bEnc w) out := by
  refine ⟨NB.G Γ, inferInstance, NB.toB M, 8, fun w hw N hN T hT => ?_⟩
  obtain ⟨d, hd, hR⟩ := NB.init_run (M := M) w hw
  have hT0 : 6 * w.length + 2 + N * (4 * 0 + 4 * N + 8) ≤ T := le_trans (by nlinarith) hT
  obtain ⟨T', rfl⟩ : ∃ T', T = (6 * w.length + 2) + T' := ⟨T - (6 * w.length + 2), by omega⟩
  have key := NB.sim_main w (bEnc w) N 0 M.initCfg d hR (le_refl _) (by simp [NTM.initCfg]) hN T'
    (by omega)
  refine ⟨(NB.DRun.haltsBy w hd T').2 key.1, fun O out => ?_⟩
  rw [NB.DRun.pOut w _ _ hd, key.2, NB.outProb_eq M _ _ _ hN]

#print axioms ntm_to_btm'

end Machine4
