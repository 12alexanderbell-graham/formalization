import Machine4.StageASim

/-!
# Writer A, stage A: `stageA` (run 2026-12-11T0428Z)

The `ZTM` `SA.zM M` (module `Machine4.StageAMachine`) runs Anthropic's `OracleTuring` step for step. Induction on
Anthropic's budget `n` (`SA.claim`): from a configuration related to Anthropic's configurations `(σ, anth W R rest)`,
the `ZTM` halts within `B n S` steps (`S` bounds the cells visited on tape 2), and its probability of each verdict at
any budget within which it halts is the probability of that verdict of Anthropic's machine averaged over the coins
`rest` (`SA.VP`).
-/

noncomputable section

open QL QL.Cryptography ReaderLat4A

namespace Machine4
namespace SA

variable {k : ℕ} {Q : Type} [Fintype Q] (M : OracleTuring k Q) (xs : List Bool)

/-- The time bound. -/
def B (n S : ℕ) : ℕ := n * (3 * S + 3 * n + 30) + 5

/-- The claim proved by induction on the budget. -/
def Claim (n : ℕ) : Prop :=
  ∀ (σ : Q ⊕ Bool) (d : Bool) (c : (zM M).Cfg) (R1 L2 R2 : ℤ) (S m : ℕ),
    c.q = .run σ d → c.qryHead = 0 → Inv1 (c.work 1) R1 d → Inv2 (c.work 2) L2 R2 S → 2 ≤ S →
    (n : ℤ) ≤ m + R1 + 1 →
    (∀ rest ∈ (coins m).support, Hn M n (σ, anth c.work R1 rest)) →
    (zM M).haltsWithin xs (B n S) c ∧
    ∀ (O : StatelessOracle) (out : Bool) (N : ℕ), (zM M).haltsWithin xs N c →
      (zM M).haltProb O xs out N c = (VP M O n σ c.work R1 m (some out)).toReal

theorem not_H0 {σ : Q ⊕ Bool} (hσ : σ ≠ .inr true) (T : Fin (k + 3) → ℤ → Option Bool) :
    ¬ Hn M 0 (σ, T) := by
  intro h; apply h
  rcases σ with q | b
  · exact rfl
  · cases b
    · exact rfl
    · exact absurd rfl hσ

theorem signType_bd (m : SignType) : -1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 1 := by
  rcases signType_cases m with h | h | h <;> subst h <;> simp

theorem case_halt (n : ℕ) (d : Bool) (c : (zM M).Cfg) (R1 : ℤ) (S m : ℕ) (hq : c.q = .run (.inr true) d) :
    (zM M).haltsWithin xs (B n S) c ∧
    ∀ (O : StatelessOracle) (out : Bool) (N : ℕ), (zM M).haltsWithin xs N c →
      (zM M).haltProb O xs out N c = (VP M O n (.inr true) c.work R1 m (some out)).toReal := by
  obtain ⟨j, c', hj, st, hq'⟩ := m_halt M xs hq
  have hk : (zM M).kind c'.q = .accept ∨ (zM M).kind c'.q = .reject := by
    rw [hq']; split_ifs <;> simp [kd]
  constructor
  · have := st.hw (B n S - j) (by
      rcases hk with h | h
      · exact hw_acc _ _ h _
      · exact hw_rej _ _ h _)
    rwa [Nat.sub_add_cancel (by unfold B; omega)] at this
  · intro O out N hN
    obtain ⟨N', rfl, _⟩ := st.hw_inv N hN
    rw [st.hp O out N', VP_halt]
    by_cases h : Turing.string (fun z => jn (c.work 0 z)) = [true, false, false]
    · rw [hp_acc _ _ _ _ (by rw [hq', if_pos h]; rfl), if_pos h]; cases out <;> simp [haltVal]
    · rw [hp_rej _ _ _ _ (by rw [hq', if_neg h]; rfl), if_neg h]; cases out <;> simp [haltVal]

theorem case_step (n : ℕ) (IH : Claim M xs n) (q : Q) (d : Bool) (c : (zM M).Cfg) (R1 L2 R2 : ℤ) (S m : ℕ)
    (hq : c.q = .run (.inl q) d) (hh : c.qryHead = 0) (h1 : Inv1 (c.work 1) R1 d)
    (h2 : Inv2 (c.work 2) L2 R2 S) (hS : 2 ≤ S) (hm : ((n + 1 : ℕ) : ℤ) ≤ m + R1 + 1)
    (hH : ∀ rest ∈ (coins m).support, Hn M (n + 1) (.inl q, anth c.work R1 rest))
    (hn : ¬ (c.work 1 0 = none ∧ d = true)) :
    (zM M).haltsWithin xs (B n (S + 1) + 1) c ∧
    ∀ (O : StatelessOracle) (out : Bool) (N : ℕ), (zM M).haltsWithin xs N c →
      (zM M).haltProb O xs out N c = (VP M O (n + 1) (.inl q) c.work R1 m (some out)).toReal := by
  obtain ⟨c', st, q', w', h'⟩ := m_run M xs hq hn
  have hstep := fun rest => anth_step M h1 hn q rest
  have b1 := signType_bd ((M.next q fun i => jn (c.work i 0)).2 1).2
  obtain ⟨A, V⟩ := IH _ _ c' (R1 - ((M.next q fun i => jn (c.work i 0)).2 1).2)
    (min L2 0 - ((M.next q fun i => jn (c.work i 0)).2 2).2) (max R2 0 - ((M.next q fun i => jn (c.work i 0)).2 2).2)
    (S + 1) m q' (by rw [h', hh]) (by rw [w']; exact inv1_step h1 hn _ _) (by rw [w']; exact inv2_step h2 _ _)
    (by omega) (by push_cast at hm; omega) (by
      intro rest hr
      have : Hn M n (M.step (.inl q, anth c.work R1 rest)) := hH rest hr
      rw [hstep rest] at this
      rw [w']; exact this)
  refine ⟨st.hw _ A, fun O out N hN => ?_⟩
  obtain ⟨N', rfl, hN'⟩ := st.hw_inv N hN
  rw [st.hp O out N', V O out N' hN', w', VP_step M O n q c.work _ R1 _ _ m hstep]

theorem toReal_half (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (2⁻¹ * a + 2⁻¹ * b).toReal = 1 / 2 * a.toReal + 1 / 2 * b.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ha) (ENNReal.mul_ne_top (by simp) hb),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp

theorem toReal_combo (p : NNReal) (A B : ENNReal) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ((p : ENNReal) * A + ((1 - p : NNReal) : ENNReal) * B).toReal =
      (p : ℝ) * A.toReal + ((1 - p : NNReal) : ℝ) * B.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hA) (ENNReal.mul_ne_top ENNReal.coe_ne_top hB),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

theorem case_reveal (n : ℕ) (IH : Claim M xs n) (q : Q) (c : (zM M).Cfg) (R1 L2 R2 : ℤ) (S m : ℕ)
    (hq : c.q = .run (.inl q) true) (hh : c.qryHead = 0) (h1 : Inv1 (c.work 1) R1 true)
    (h2 : Inv2 (c.work 2) L2 R2 S) (hS : 2 ≤ S) (hm : ((n + 1 : ℕ) : ℤ) ≤ m + R1 + 1)
    (hH : ∀ rest ∈ (coins m).support, Hn M (n + 1) (.inl q, anth c.work R1 rest))
    (h0 : c.work 1 0 = none) :
    (zM M).haltsWithin xs (B n (S + 1) + 4) c ∧
    ∀ (O : StatelessOracle) (out : Bool) (N : ℕ), (zM M).haltsWithin xs N c →
      (zM M).haltProb O xs out N c = (VP M O (n + 1) (.inl q) c.work R1 m (some out)).toReal := by
  have hR : R1 = -1 := (h1.here h0).1 rfl
  subst hR
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by push_cast at hm; omega⟩
  obtain ⟨cf, sf, qf, wf, hf⟩ := m_flp M xs hq h0
  have hkf : (zM M).kind cf.q = .flip := by rw [qf]; rfl
  have key : ∀ b : Bool, ∃ c', Steps (zM M) xs 1 { cf with q := (zM M).onFlip cf.q b } c' ∧
      (zM M).haltsWithin xs (B n (S + 1) + 1) c' ∧ ∀ (O : StatelessOracle) (out : Bool) (N : ℕ),
        (zM M).haltsWithin xs N c' → (zM M).haltProb O xs out N c' =
          (VP M O (n + 1) (.inl q) (Function.update c.work 1 (Function.update (c.work 1) 0 (some (some b)))) 0 m'
            (some out)).toReal := by
    intro b
    obtain ⟨c', st, q', w', h'⟩ := m_wrc M xs (c := { cf with q := (zM M).onFlip cf.q b }) (q := q) (b := b)
      (by rw [qf]; rfl)
    have w'' : c'.work = Function.update c.work 1 (Function.update (c.work 1) 0 (some (some b))) := by
      rw [w']; simp only; rw [wf]
    refine ⟨c', st, ?_⟩
    rw [← w'']
    refine case_step M xs n IH q true c' 0 L2 R2 S m' q' (by rw [h']; simp only; rw [hf, hh])
      (by rw [w'', Function.update_self]; exact inv1_reveal h1 b)
      (by rw [w'', Function.update_of_ne fin21]; exact h2) hS (by push_cast at hm ⊢; omega) ?_
      (by rw [w'', Function.update_self, Function.update_self]; simp)
    intro rest hr
    rw [w'', ← anth_reveal h1.right]
    exact hH _ (coins_cons_mem hr b)
  choose cb stb hwb hvb using key
  constructor
  · have hfw : (zM M).haltsWithin xs (B n (S + 1) + 3) cf := by
      rw [show B n (S + 1) + 3 = (B n (S + 1) + 2) + 1 by omega, hw_flip _ _ hkf]
      intro b; exact (stb b).hw _ (hwb b)
    exact sf.hw _ hfw
  · intro O out N hN
    obtain ⟨N1, rfl, hN1⟩ := sf.hw_inv N hN
    rw [sf.hp O out N1]
    cases N1 with
    | zero => exact absurd hN1 (hw_zero_not _ _ (Or.inr (Or.inl hkf)))
    | succ N2 =>
      rw [hw_flip _ _ hkf] at hN1
      rw [hp_flip _ _ _ _ hkf]
      have e : ∀ b, (zM M).haltProb O xs out N2 { cf with q := (zM M).onFlip cf.q b } =
          (VP M O (n + 1) (.inl q) (Function.update c.work 1 (Function.update (c.work 1) 0 (some (some b)))) 0 m'
            (some out)).toReal := by
        intro b
        obtain ⟨N3, rfl, hN3⟩ := (stb b).hw_inv N2 (hN1 b)
        rw [(stb b).hp O out N3, hvb b O out N3 hN3]
      rw [e false, e true, VP_reveal M O (n + 1) (.inl q) c.work h1.right m' out,
        toReal_half _ _ (VP_ne_top _ _ _ _ _ _ _ _) (VP_ne_top _ _ _ _ _ _ _ _)]

theorem call_bound (n S : ℕ) (hS : 2 ≤ S) : B n 4 + 3 * S + 13 ≤ B (n + 1) S := by
  unfold B; nlinarith

theorem case_call (n : ℕ) (IH : Claim M xs n) (d : Bool) (c : (zM M).Cfg) (R1 L2 R2 : ℤ) (S m : ℕ)
    (hq : c.q = .run (.inr false) d) (hh : c.qryHead = 0) (h1 : Inv1 (c.work 1) R1 d)
    (h2 : Inv2 (c.work 2) L2 R2 S) (hS : 2 ≤ S) (hm : ((n + 1 : ℕ) : ℤ) ≤ m + R1 + 1)
    (hH : ∀ rest ∈ (coins m).support, Hn M (n + 1) (.inr false, anth c.work R1 rest)) :
    (zM M).haltsWithin xs (B (n + 1) S) c ∧
    ∀ (O : StatelessOracle) (out : Bool) (N : ℕ), (zM M).haltsWithin xs N c →
      (zM M).haltProb O xs out N c = (VP M O (n + 1) (.inr false) c.work R1 m (some out)).toReal := by
  set W2 := c.work 2 with hW2
  have hex : ∃ i : ℕ, (fun z => jn (W2 z)) i = none := by
    refine ⟨(R2 + 1).toNat, ?_⟩
    have := h2.hR
    have e : (((R2 + 1).toNat : ℕ) : ℤ) = R2 + 1 := by omega
    simp only [e]
    by_cases hc : W2 (R2 + 1) = none
    · rw [hc]; rfl
    · have := (h2.iff _).mp hc; omega
  obtain ⟨g1, g2⟩ := string_char (fun z => jn (W2 z)) hex
  set s := Turing.string (fun z => jn (W2 z)) with hs
  set p := s.length with hp
  have hvis : ∀ i : ℕ, i < p → L2 ≤ i ∧ (i : ℤ) ≤ R2 := by
    intro i hi
    apply (h2.iff _).mp
    intro hc
    have := g2 i hi
    simp only [hc, jn_none] at this
    cases this
  have hpR2 : (p : ℤ) ≤ R2 + 1 := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h]; have := h2.hR; omega
    · have := hvis (p - 1) (by omega); push_cast [Nat.cast_sub h] at this; omega
  obtain ⟨c0, s0, q0, w0, hh0⟩ := m_cpy0 M xs hq
  obtain ⟨ca, sa, qa, wa, hha, tca⟩ := m_cpy M xs (d := d) c.work W2 s
    (fun i hi => by rw [g2 i hi, List.getElem?_eq_getElem hi]) g1 p c0 0 (by omega) q0
    (by rw [w0]; simp [hW2]) (by rw [hh0, hh]) (fun i hi => by omega)
  have hka : (zM M).kind ca.q = .query := by rw [qa]; rfl
  set V := Function.update W2 (p : ℤ) (some none) with hV
  have hVi : ∀ z, V z ≠ none ↔ min L2 0 ≤ z ∧ z ≤ max R2 p := by
    intro z
    have l1 := min_le_left L2 0
    have l2 := min_le_right L2 0
    have l3 := min_choice L2 0
    have r1 := le_max_left R2 (p : ℤ)
    have r2 := le_max_right R2 (p : ℤ)
    have r3 := max_choice R2 (p : ℤ)
    have := h2.hL
    have := h2.hR
    have := h2.hLR
    by_cases hz : z = p
    · subst hz; simp [hV]
    · rw [hV, Function.update_of_ne hz, h2.iff]
      constructor
      · intro h; omega
      · intro h
        rcases (show z < L2 ∨ R2 < z ∨ (L2 ≤ z ∧ z ≤ R2) by omega) with h' | h' | h'
        · have hp0 : 0 < p := by
            rcases Nat.eq_zero_or_pos p with h0 | h0
            · exfalso; rw [h0] at hz; omega
            · exact h0
          have := hvis 0 hp0; omega
        · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ z)
          have := hvis i (by omega); omega
        · exact h'
  have key : ∀ b : Bool, ∃ j c', j ≤ (p + 1 - min L2 0).toNat + 1 + (max R2 p + 1 - min L2 0).toNat + 4 ∧
      Steps (zM M) xs j { ca with q := (zM M).onAnswer ca.q b } c' ∧
      (zM M).haltsWithin xs (B n 4) c' ∧ ∀ (O : StatelessOracle) (out : Bool) (N : ℕ),
        (zM M).haltsWithin xs N c' → (zM M).haltProb O xs out N c' =
          (VP M O n (.inl M.resume) (Function.update c.work 2 (tw (bitsOf b))) R1 m (some out)).toReal := by
    intro b
    obtain ⟨c', st, q', w', h'⟩ := m_call2 M xs (b := b) (d := d) c.work V (min L2 0) (max R2 p) p hVi
      (min_le_right _ _) (le_max_right _ _) (c := { ca with q := (zM M).onAnswer ca.q b })
      (by rw [qa]; rfl) (by simp only; rw [wa]) (by simp only; rw [hha])
    refine ⟨_, c', by split_ifs <;> omega, st, ?_⟩
    rw [← w']
    have hlen : 1 ≤ (bitsOf b).length ∧ (bitsOf b).length ≤ 3 := by cases b <;> decide
    refine IH (.inl M.resume) d c' R1 0 ((bitsOf b).length - 1) 4 m q' h'
      (by rw [w', Function.update_of_ne (Ne.symm fin21)]; exact h1)
      (by rw [w', Function.update_self]; exact inv2_tw _ hlen.1 hlen.2) (by norm_num) (by push_cast at hm; omega) ?_
    intro rest hr hc
    apply hH rest hr
    show ∃ a : List Bool, a.length ≤ QL.OracleTuring.testBits ∧ _
    refine ⟨bitsOf b, hlen.2, ?_⟩
    rw [w', ← anth_call] at hc
    exact hc
  choose jb cb hjb stb hwb hvb using key
  have hJ : (p + 1 - min L2 0).toNat + 1 + (max R2 p + 1 - min L2 0).toNat + 4 + 1 + (p + 1 + 1) ≤ 3 * S + 13 := by
    have := h2.size
    have := h2.hL
    have := h2.hR
    have := h2.hLR
    have l1 := min_le_left L2 0
    have l2 := min_le_right L2 0
    have l3 := min_choice L2 0
    have r1 := le_max_left R2 (p : ℤ)
    have r2 := le_max_right R2 (p : ℤ)
    have r3 := max_choice R2 (p : ℤ)
    omega
  constructor
  · have hwa : (zM M).haltsWithin xs
        (B n 4 + ((p + 1 - min L2 0).toNat + 1 + (max R2 p + 1 - min L2 0).toNat + 4) + 1) ca := by
      rw [hw_query _ _ hka]
      intro b
      have := (stb b).hw _ (hwb b)
      exact hw_mono' _ _ this (by have := hjb b; omega)
    have := (s0.trans sa).hw _ hwa
    exact hw_mono' _ _ this (by have := call_bound n S hS; omega)
  · intro O out N hN
    obtain ⟨N1, rfl, hN1⟩ := (s0.trans sa).hw_inv N hN
    rw [(s0.trans sa).hp O out N1]
    cases N1 with
    | zero => exact absurd hN1 (hw_zero_not _ _ (Or.inr (Or.inr hka)))
    | succ N2 =>
      rw [hw_query _ _ hka] at hN1
      rw [hp_query _ _ _ _ hka]
      have e : ∀ b, (zM M).haltProb O xs out N2 { ca with q := (zM M).onAnswer ca.q b } =
          (VP M O n (.inl M.resume) (Function.update c.work 2 (tw (bitsOf b))) R1 m (some out)).toReal := by
        intro b
        obtain ⟨N3, rfl, hN3⟩ := (stb b).hw_inv N2 (hN1 b)
        rw [(stb b).hp O out N3, hvb b O out N3 hN3]
      rw [e false, e true, VP_call, toReal_combo _ _ _ (VP_ne_top _ _ _ _ _ _ _ _) (VP_ne_top _ _ _ _ _ _ _ _),
        tca, ← hW2, clampP_eq (O.prob_nonneg _) (O.prob_le_one _),
        clampP_sub_eq (O.prob_nonneg _) (O.prob_le_one _)]

theorem claim : ∀ n, Claim M xs n := by
  intro n
  induction n with
  | zero =>
    intro σ d c R1 L2 R2 S m hq hh h1 h2 hS hm hH
    obtain ⟨rest, hr⟩ := (coins m).support_nonempty
    rcases σ with q | b
    · exact absurd (hH rest hr) (not_H0 M (by simp) _)
    · cases b
      · exact absurd (hH rest hr) (not_H0 M (by simp) _)
      · exact case_halt M xs 0 d c R1 S m hq
  | succ n IH =>
    intro σ d c R1 L2 R2 S m hq hh h1 h2 hS hm hH
    rcases σ with q | b
    · by_cases hn : c.work 1 0 = none ∧ d = true
      · obtain ⟨h0, rfl⟩ := hn
        obtain ⟨A, V⟩ := case_reveal M xs n IH q c R1 L2 R2 S m hq hh h1 h2 hS hm hH h0
        exact ⟨hw_mono' _ _ A (by unfold B; nlinarith), V⟩
      · obtain ⟨A, V⟩ := case_step M xs n IH q d c R1 L2 R2 S m hq hh h1 h2 hS hm hH hn
        exact ⟨hw_mono' _ _ A (by unfold B; nlinarith), V⟩
    · cases b
      · exact case_call M xs n IH d c R1 L2 R2 S m hq hh h1 h2 hS hm hH
      · exact case_halt M xs (n + 1) d c R1 S m hq

theorem map_dec_true (X : PMF (Option (List Bool))) : (X.map dec) (some true) = X (some [true, false, false]) := by
  rw [PMF.map_apply, tsum_eq_single (some [true, false, false])]
  · simp [dec]
  · intro a ha
    rw [if_neg]
    intro h
    rcases a with _ | s
    · simp [dec] at h
    · simp [dec] at h
      exact ha (by rw [h])

theorem map_dec_false (X : PMF (Option (List Bool))) : X (some [false]) ≤ (X.map dec) (some false) := by
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum (some [false]))
  simp [dec]

end SA

open SA in
/-- Writer A. -/
theorem stageA' {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (Γ : Type) (_ : Fintype Γ) (M' : ZTM Γ) (a : ℕ), ∀ (xs : List Bool) (τ : ℕ),
      ¬ (M.party τ xs).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
      (∀ O : StatelessOracle,
        M'.outProb O xs true = (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf true))).toReal ∧
        (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf false))).toReal ≤ M'.outProb O xs false) ∧
      M'.haltsWithin xs (a * (τ + xs.length + 1) ^ 2) M'.initCfg := by
  letI : Fintype Q := Fintype.ofFinite Q
  refine ⟨Option Bool, inferInstance, zM M, 50, fun xs τ hH => ?_⟩
  obtain ⟨c1, s1, q1, w1, h1⟩ := m_init M xs
  have hI1 : Inv1 (c1.work 1) (-1) true := by
    rw [w1, Function.update_of_ne (Ne.symm fin01)]
    exact ⟨le_refl _, fun _ _ => rfl, fun z h h' => by omega,
      fun _ => ⟨fun _ => rfl, fun h => absurd h (by decide)⟩⟩
  have hI2 : Inv2 (c1.work 2) 0 (-1) 4 := by
    rw [w1, Function.update_of_ne (Ne.symm fin02)]
    exact ⟨fun z => ⟨fun h => absurd rfl h, fun h => by omega⟩, by omega, le_refl _, by omega, by norm_num⟩
  have hHH : ∀ rest ∈ (coins τ).support, Hn M τ (.inl M.start, anth c1.work (-1) rest) := by
    intro rest hr hc
    apply hH
    show ∃ a ∈ (coins τ).support, _
    refine ⟨rest, hr, ?_⟩
    rw [w1, anth_init] at hc
    exact hc
  obtain ⟨hW, hV⟩ := claim M xs τ (.inl M.start) true c1 (-1) 0 (-1) 4 τ q1 h1 hI1 hI2 (by norm_num)
    (by omega) hHH
  have hW0 : (zM M).haltsWithin xs (B τ 4 + (2 * xs.length + 2)) (zM M).initCfg := s1.hw _ hW
  have hlaw : ∀ O, (M.law τ xs (Kof O)).map (·.1) =
      (coins τ).bind fun r => (M.play τ (.inl M.start, anth c1.work (-1) r)).call (K0 O) := by
    intro O
    show PMF.map Prod.fst ((M.party τ xs).run (Kof O).logging []) = _
    rw [run_logfree, w1]
    simp only [anth_init]
    rfl
  have hval : ∀ O out, (zM M).outProb O xs out = (VP M O τ (.inl M.start) c1.work (-1) τ (some out)).toReal := by
    intro O out
    rw [outProb_eq _ _ _ _ hW0, s1.hp O out, hV O out _ hW]
  refine ⟨fun O => ⟨?_, ?_⟩, ?_⟩
  · rw [hval, hlaw]; unfold VP; rw [map_dec_true]; rfl
  · rw [hval, hlaw]; unfold VP
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (map_dec_false _)
  · exact hw_mono' _ _ hW0 (by unfold B; nlinarith)

example {k : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring k Q) :
    ∃ (Γ : Type) (_ : Fintype Γ) (M' : ZTM Γ) (a : ℕ), ∀ (xs : List Bool) (τ : ℕ),
      ¬ (M.party τ xs).CanReturn (fun _ (s : List Bool) => s.length ≤ QL.OracleTuring.testBits) none →
      (∀ O : StatelessOracle,
        M'.outProb O xs true = (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf true))).toReal ∧
        (((M.law τ xs (Kof O)).map (·.1)) (some (QL.bitsOf false))).toReal ≤ M'.outProb O xs false) ∧
      M'.haltsWithin xs (a * (τ + xs.length + 1) ^ 2) M'.initCfg := stageA' M

example : type_of% @stageA' = type_of% @stageA := rfl

#print axioms stageA'

end Machine4
