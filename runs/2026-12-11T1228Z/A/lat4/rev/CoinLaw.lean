import Rev4.RevDefs

/-! # W1: the coin law (run 2026-12-11T1228Z)

A reader-A machine that halts within `N` steps on every path, run with `noOracle`, accepts with the probability that
its run along `L ≥ N` fair coins accepts. -/

namespace Rev4

open ReaderLat4A

section Equations

variable {M : POTM} {x : List Bool} {O : StatelessOracle} {out : Bool} {N : ℕ} {c : Cfg M}

lemma haltProb_zero : haltProb M O x out 0 c = haltVal (M.kind c.q) out := rfl

lemma haltProb_succ_accept (h : M.kind c.q = .accept) :
    haltProb M O x out (N + 1) c = haltVal .accept out := by
  simp only [haltProb, h]

lemma haltProb_succ_reject (h : M.kind c.q = .reject) :
    haltProb M O x out (N + 1) c = haltVal .reject out := by
  simp only [haltProb, h]

lemma haltProb_succ_compute (h : M.kind c.q = .compute) :
    haltProb M O x out (N + 1) c = haltProb M O x out N (stepCompute M x c) := by
  simp only [haltProb, h]

lemma haltProb_succ_flip (h : M.kind c.q = .flip) :
    haltProb M O x out (N + 1) c =
      (1 / 2) * haltProb M O x out N { c with q := M.onFlip c.q false } +
      (1 / 2) * haltProb M O x out N { c with q := M.onFlip c.q true } := by
  simp only [haltProb, h]

lemma haltProb_succ_query (h : M.kind c.q = .query) :
    haltProb M O x out (N + 1) c =
      O.prob (tapeContent c.qry) * haltProb M O x out N { c with q := M.onAnswer c.q true } +
      (1 - O.prob (tapeContent c.qry)) * haltProb M O x out N { c with q := M.onAnswer c.q false } := by
  simp only [haltProb, h]

lemma haltsWithin_succ_compute (h : M.kind c.q = .compute) :
    haltsWithin M x (N + 1) c ↔ haltsWithin M x N (stepCompute M x c) := by
  simp only [haltsWithin, h]

lemma haltsWithin_succ_flip (h : M.kind c.q = .flip) :
    haltsWithin M x (N + 1) c ↔ ∀ b : Bool, haltsWithin M x N { c with q := M.onFlip c.q b } := by
  simp only [haltsWithin, h]

lemma haltsWithin_succ_query (h : M.kind c.q = .query) :
    haltsWithin M x (N + 1) c ↔ ∀ b : Bool, haltsWithin M x N { c with q := M.onAnswer c.q b } := by
  simp only [haltsWithin, h]

lemma detRun_succ_accept (r : List Bool) (h : M.kind c.q = .accept) :
    detRun M x (N + 1) r c = some true := by
  simp only [detRun, h]

lemma detRun_succ_reject (r : List Bool) (h : M.kind c.q = .reject) :
    detRun M x (N + 1) r c = some false := by
  simp only [detRun, h]

lemma detRun_succ_compute (r : List Bool) (h : M.kind c.q = .compute) :
    detRun M x (N + 1) r c = detRun M x N r (stepCompute M x c) := by
  simp only [detRun, h]

lemma detRun_succ_flip (r : List Bool) (h : M.kind c.q = .flip) :
    detRun M x (N + 1) r c = detRun M x N r.tail { c with q := M.onFlip c.q (r.headD false) } := by
  simp only [detRun, h]

lemma detRun_succ_query (r : List Bool) (h : M.kind c.q = .query) :
    detRun M x (N + 1) r c = detRun M x N r { c with q := M.onAnswer c.q false } := by
  simp only [detRun, h]

end Equations

lemma haltVal_nonneg (k : Kind) (b : Bool) : 0 ≤ haltVal k b := by
  cases k <;> cases b <;> simp [haltVal]

lemma haltVal_le_one (k : Kind) (b : Bool) : haltVal k b ≤ 1 := by
  cases k <;> cases b <;> simp [haltVal]

lemma haltVal_compute (b : Bool) : haltVal .compute b = 0 := rfl
lemma haltVal_flip (b : Bool) : haltVal .flip b = 0 := rfl
lemma haltVal_query (b : Bool) : haltVal .query b = 0 := rfl

/-- `haltProb` is a probability. -/
lemma haltProb_bounds (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ) :
    ∀ c : Cfg M, 0 ≤ haltProb M O x out N c ∧ haltProb M O x out N c ≤ 1 := by
  induction N with
  | zero => intro c; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
  | succ N ih =>
    intro c
    rcases h : M.kind c.q
    · rw [haltProb_succ_compute h]; exact ih _
    · rw [haltProb_succ_flip h]
      obtain ⟨a0, a1⟩ := ih { c with q := M.onFlip c.q false }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onFlip c.q true }
      constructor <;> linarith
    · rw [haltProb_succ_query h]
      obtain ⟨a0, a1⟩ := ih { c with q := M.onAnswer c.q true }
      obtain ⟨b0, b1⟩ := ih { c with q := M.onAnswer c.q false }
      have p0 := O.prob_nonneg (tapeContent c.qry)
      have p1 := sub_nonneg.2 (O.prob_le_one (tapeContent c.qry))
      constructor
      · nlinarith [mul_nonneg p0 a0, mul_nonneg p1 b0]
      · nlinarith [mul_nonneg p0 (sub_nonneg.2 a1), mul_nonneg p1 (sub_nonneg.2 b1)]
    · rw [haltProb_succ_accept h]; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩
    · rw [haltProb_succ_reject h]; exact ⟨haltVal_nonneg _ _, haltVal_le_one _ _⟩

lemma haltProb_nonneg (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ) (c : Cfg M) :
    0 ≤ haltProb M O x out N c := (haltProb_bounds M O x out N c).1

lemma haltProb_le_one (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ) (c : Cfg M) :
    haltProb M O x out N c ≤ 1 := (haltProb_bounds M O x out N c).2

/-- `haltProb` is monotone in the number of steps. -/
lemma haltProb_mono (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ) :
    ∀ c : Cfg M, haltProb M O x out N c ≤ haltProb M O x out (N + 1) c := by
  induction N with
  | zero =>
    intro c
    rw [haltProb_zero]
    rcases h : M.kind c.q
    · rw [haltVal_compute]; exact haltProb_nonneg _ _ _ _ _ _
    · rw [haltVal_flip]; exact haltProb_nonneg _ _ _ _ _ _
    · rw [haltVal_query]; exact haltProb_nonneg _ _ _ _ _ _
    · rw [haltProb_succ_accept h]
    · rw [haltProb_succ_reject h]
  | succ N ih =>
    intro c
    rcases h : M.kind c.q
    · rw [haltProb_succ_compute h, haltProb_succ_compute h]; exact ih _
    · rw [haltProb_succ_flip h, haltProb_succ_flip h]
      linarith [ih { c with q := M.onFlip c.q false }, ih { c with q := M.onFlip c.q true }]
    · rw [haltProb_succ_query h, haltProb_succ_query h]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (O.prob_nonneg _))
        (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.2 (O.prob_le_one _)))
    · rw [haltProb_succ_accept h, haltProb_succ_accept h]
    · rw [haltProb_succ_reject h, haltProb_succ_reject h]

/-- `haltProb` is constant from `N` on when the machine halts within `N` steps on every path. -/
lemma haltProb_stable (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ) :
    ∀ c : Cfg M, haltsWithin M x N c → ∀ k, haltProb M O x out (N + k) c = haltProb M O x out N c := by
  induction N with
  | zero =>
    intro c hN k
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.zero_add, haltProb_zero]
      rcases hN with h | h
      · rw [haltProb_succ_accept h, h]
      · rw [haltProb_succ_reject h, h]
  | succ N ih =>
    intro c hN k
    rw [show N + 1 + k = (N + k) + 1 by omega]
    rcases h : M.kind c.q
    · rw [haltProb_succ_compute h, haltProb_succ_compute h]
      exact ih _ ((haltsWithin_succ_compute h).1 hN) k
    · rw [haltProb_succ_flip h, haltProb_succ_flip h]
      have hb := (haltsWithin_succ_flip h).1 hN
      rw [ih _ (hb false) k, ih _ (hb true) k]
    · rw [haltProb_succ_query h, haltProb_succ_query h]
      have hb := (haltsWithin_succ_query h).1 hN
      rw [ih _ (hb false) k, ih _ (hb true) k]
    · rw [haltProb_succ_accept h, haltProb_succ_accept h]
    · rw [haltProb_succ_reject h, haltProb_succ_reject h]

/-- `outProb` is `haltProb` at any step bound within which the machine halts on every path. -/
lemma outProb_eq (M : POTM) (O : StatelessOracle) (x : List Bool) (out : Bool) (N : ℕ)
    (hN : haltsWithin M x N (initCfg M)) : outProb M O x out = haltProb M O x out N (initCfg M) := by
  have hmono : Monotone fun k => haltProb M O x out k (initCfg M) :=
    monotone_nat_of_le_succ fun k => haltProb_mono M O x out k _
  apply le_antisymm
  · apply ciSup_le
    intro k
    rcases le_total k N with hk | hk
    · exact hmono hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact (haltProb_stable M O x out N _ hN j).le
  · exact le_ciSup (f := fun k => haltProb M O x out k (initCfg M))
      ⟨1, by rintro _ ⟨k, rfl⟩; exact haltProb_le_one _ _ _ _ _ _⟩ N

lemma fair_apply (b : Bool) : QL.Cryptography.fair b = 2⁻¹ := by
  simp [QL.Cryptography.fair, PMF.uniformOfFintype_apply]

lemma coins_succ_map_true (L : ℕ) (g : List Bool → Bool) :
    (QL.Cryptography.coins (L + 1)).map g true =
      2⁻¹ * (QL.Cryptography.coins L).map (fun r => g (false :: r)) true +
      2⁻¹ * (QL.Cryptography.coins L).map (fun r => g (true :: r)) true := by
  rw [QL.Cryptography.coins, PMF.map_bind, PMF.bind_apply, tsum_bool, fair_apply, fair_apply,
    PMF.map_comp, PMF.map_comp]
  rfl

lemma pmf_bool_false (p : PMF Bool) : p false = 1 - p true := by
  have h := p.tsum_coe
  rw [tsum_bool] at h
  exact ENNReal.eq_sub_of_add_eq (p.apply_ne_top true) h

lemma pmf_bool_ext (p q : PMF Bool) (h : p true = q true) : p = q := by
  ext b
  cases b
  · rw [pmf_bool_false p, pmf_bool_false q, h]
  · exact h

/-- The main induction: along `L ≥ N` fair coins, the run from `c` accepts with probability `haltProb … true N c`. -/
lemma coins_map_true (M : POTM) (x : List Bool) (N : ℕ) : ∀ (c : Cfg M) (L : ℕ), haltsWithin M x N c → N ≤ L →
    (QL.Cryptography.coins L).map (fun r => (detRun M x N r c).getD false) true =
      ENNReal.ofReal (haltProb M noOracle x true N c) := by
  induction N with
  | zero =>
    intro c L hN _
    have e : (fun r => (detRun M x 0 r c).getD false) =
        Function.const (List Bool) ((haltOut (M.kind c.q)).getD false) := by
      funext r; rfl
    rw [e, PMF.map_const, PMF.pure_apply, haltProb_zero]
    rcases hN with h | h <;> simp [haltOut, haltVal, h]
  | succ N ih =>
    intro c L hN hL
    rcases h : M.kind c.q
    · have e : (fun r => (detRun M x (N + 1) r c).getD false) =
          fun r => (detRun M x N r (stepCompute M x c)).getD false := by
        funext r; rw [detRun_succ_compute r h]
      rw [e, haltProb_succ_compute h]
      exact ih _ L ((haltsWithin_succ_compute h).1 hN) (by omega)
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hb := (haltsWithin_succ_flip h).1 hN
      rw [coins_succ_map_true]
      simp only [detRun_succ_flip _ h, List.tail_cons, List.headD_cons]
      rw [ih _ L' (hb false) (by omega), ih _ L' (hb true) (by omega), haltProb_succ_flip h]
      have a0 := haltProb_nonneg M noOracle x true N { c with q := M.onFlip c.q false }
      have b0 := haltProb_nonneg M noOracle x true N { c with q := M.onFlip c.q true }
      have half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) a0) (mul_nonneg (by norm_num) b0),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), half]
    · have e : (fun r => (detRun M x (N + 1) r c).getD false) =
          fun r => (detRun M x N r { c with q := M.onAnswer c.q false }).getD false := by
        funext r; rw [detRun_succ_query r h]
      rw [e, haltProb_succ_query h]
      have hp : noOracle.prob (tapeContent c.qry) = 0 := rfl
      rw [hp, zero_mul, zero_add, sub_zero, one_mul]
      exact ih _ L ((haltsWithin_succ_query h).1 hN false) (by omega)
    · have e : (fun r => (detRun M x (N + 1) r c).getD false) = Function.const (List Bool) true := by
        funext r; rw [detRun_succ_accept r h]; rfl
      rw [e, PMF.map_const, PMF.pure_apply, haltProb_succ_accept h]
      simp [haltVal]
    · have e : (fun r => (detRun M x (N + 1) r c).getD false) = Function.const (List Bool) false := by
        funext r; rw [detRun_succ_reject r h]; rfl
      rw [e, PMF.map_const, PMF.pure_apply, haltProb_succ_reject h]
      simp [haltVal]

theorem coin_law (M : POTM) (x : List Bool) (N L : ℕ) (hN : haltsWithin M x N (initCfg M)) (hL : N ≤ L) :
    PMF.bernoulli (Bridge4.clampP (outProb M noOracle x true)) (Bridge4.clampP_le_one _) =
      (QL.Cryptography.coins L).map (detAcc M x N) := by
  apply pmf_bool_ext
  have key : (QL.Cryptography.coins L).map (detAcc M x N) true =
      ENNReal.ofReal (haltProb M noOracle x true N (initCfg M)) :=
    coins_map_true M x N (initCfg M) L hN hL
  rw [PMF.bernoulli_apply, Bool.cond_true, key, outProb_eq M noOracle x true N hN]
  have hc : Bridge4.clampP (haltProb M noOracle x true N (initCfg M)) =
      (haltProb M noOracle x true N (initCfg M)).toNNReal :=
    min_eq_left (Real.toNNReal_le_one.2 (haltProb_le_one _ _ _ _ _ _))
  rw [hc]
  rfl

end Rev4

#print axioms Rev4.coin_law
