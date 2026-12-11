import B4.Defs

/-! # W1: reader B's coin law (run 2026-12-11T1828Z)

`pAcc` is a probability when the oracle answers are probabilities; a reader-B machine that halts within `N` steps on
every branch, run with `noOracle`, accepts within fuel `N` with the probability that its run along `L ≥ N` fair coins
(`detAccB`) accepts. Template: run 1228Z's `Rev4.coin_law`. -/

namespace B4

open ReaderLat4B

section Equations

variable {M : OracleTM} {w : List Sym} {O : List Sym → ℝ} {t : Bool} {N : ℕ} {c : Cfg M.Q}

lemma pOut_zero_halted {b : Bool} (h : next M w c = .halted b) :
    pOut M w O t 0 c = if b = t then 1 else 0 := by
  simp only [pOut, h]

lemma pOut_succ_halted {b : Bool} (h : next M w c = .halted b) :
    pOut M w O t (N + 1) c = if b = t then 1 else 0 := by
  simp only [pOut, h]

lemma pOut_succ_det {c' : Cfg M.Q} (h : next M w c = .det c') :
    pOut M w O t (N + 1) c = pOut M w O t N c' := by
  simp only [pOut, h]

lemma pOut_succ_coin {g : Bool → Cfg M.Q} (h : next M w c = .coin g) :
    pOut M w O t (N + 1) c = (pOut M w O t N (g true) + pOut M w O t N (g false)) / 2 := by
  simp only [pOut, h]

lemma pOut_succ_ask {u : List Sym} {g : Bool → Cfg M.Q} (h : next M w c = .ask u g) :
    pOut M w O t (N + 1) c = O u * pOut M w O t N (g true) + (1 - O u) * pOut M w O t N (g false) := by
  simp only [pOut, h]

lemma haltsBy_zero (hN : haltsBy M w 0 c) : ∃ b, next M w c = .halted b := by
  unfold haltsBy at hN
  split at hN
  · exact ⟨_, ‹_›⟩
  · exact hN.elim

lemma haltsBy_succ_det {c' : Cfg M.Q} (h : next M w c = .det c') (hN : haltsBy M w (N + 1) c) :
    haltsBy M w N c' := by
  simp only [haltsBy, h] at hN; exact hN

lemma haltsBy_succ_coin {g : Bool → Cfg M.Q} (h : next M w c = .coin g) (hN : haltsBy M w (N + 1) c) :
    haltsBy M w N (g true) ∧ haltsBy M w N (g false) := by
  simp only [haltsBy, h] at hN; exact hN

lemma haltsBy_succ_ask {u : List Sym} {g : Bool → Cfg M.Q} (h : next M w c = .ask u g)
    (hN : haltsBy M w (N + 1) c) : haltsBy M w N (g true) ∧ haltsBy M w N (g false) := by
  simp only [haltsBy, h] at hN; exact hN

lemma detRunB_zero_halted (r : List Bool) {b : Bool} (h : next M w c = .halted b) :
    detRunB M w 0 r c = some b := by
  simp only [detRunB, h]

lemma detRunB_succ_halted (r : List Bool) {b : Bool} (h : next M w c = .halted b) :
    detRunB M w (N + 1) r c = some b := by
  simp only [detRunB, h]

lemma detRunB_succ_det (r : List Bool) {c' : Cfg M.Q} (h : next M w c = .det c') :
    detRunB M w (N + 1) r c = detRunB M w N r c' := by
  simp only [detRunB, h]

lemma detRunB_succ_coin (r : List Bool) {g : Bool → Cfg M.Q} (h : next M w c = .coin g) :
    detRunB M w (N + 1) r c = detRunB M w N r.tail (g (r.headD false)) := by
  simp only [detRunB, h]

lemma detRunB_succ_ask (r : List Bool) {u : List Sym} {g : Bool → Cfg M.Q} (h : next M w c = .ask u g) :
    detRunB M w (N + 1) r c = detRunB M w N r (g false) := by
  simp only [detRunB, h]

end Equations

lemma ite_bounds (b t : Bool) : (0 : ℝ) ≤ (if b = t then 1 else 0) ∧ (if b = t then (1 : ℝ) else 0) ≤ 1 := by
  split <;> norm_num

/-- `pOut` is a probability when the oracle's answers are. -/
lemma pOut_bounds (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (hO : ∀ u, 0 ≤ O u ∧ O u ≤ 1) (t : Bool)
    (N : ℕ) : ∀ c : Cfg M.Q, 0 ≤ pOut M w O t N c ∧ pOut M w O t N c ≤ 1 := by
  induction N with
  | zero =>
    intro c
    rcases h : next M w c with b | c' | g | ⟨u, g⟩
    · rw [pOut_zero_halted h]; exact ite_bounds b t
    all_goals simp only [pOut, h]; norm_num
  | succ N ih =>
    intro c
    rcases h : next M w c with b | c' | g | ⟨u, g⟩
    · rw [pOut_succ_halted h]; exact ite_bounds b t
    · rw [pOut_succ_det h]; exact ih c'
    · rw [pOut_succ_coin h]
      obtain ⟨a0, a1⟩ := ih (g true)
      obtain ⟨b0, b1⟩ := ih (g false)
      constructor <;> linarith
    · rw [pOut_succ_ask h]
      obtain ⟨a0, a1⟩ := ih (g true)
      obtain ⟨b0, b1⟩ := ih (g false)
      obtain ⟨p0, p1⟩ := hO u
      have p1' := sub_nonneg.2 p1
      constructor
      · nlinarith [mul_nonneg p0 a0, mul_nonneg p1' b0]
      · nlinarith [mul_nonneg p0 (sub_nonneg.2 a1), mul_nonneg p1' (sub_nonneg.2 b1)]

/-- W1. -/
theorem pAcc_bounds (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (hO : ∀ u, 0 ≤ O u ∧ O u ≤ 1) (T : ℕ)
    (b : Bool) : 0 ≤ pAcc M w O T b ∧ pAcc M w O T b ≤ 1 :=
  pOut_bounds M w O hO b T (initCfg M)

lemma noOracle_bounds : ∀ u, 0 ≤ noOracle u ∧ noOracle u ≤ 1 := fun _ => ⟨le_refl _, zero_le_one⟩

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

lemma ofReal_ite (b : Bool) : ENNReal.ofReal (if b = true then 1 else 0) = (PMF.pure b) true := by
  cases b <;> simp

/-- The main induction: along `L ≥ N` fair coins, the run from `c` accepts with probability `pOut … true N c`. -/
lemma coins_map_true (M : OracleTM) (w : List Sym) (N : ℕ) : ∀ (c : Cfg M.Q) (L : ℕ), haltsBy M w N c → N ≤ L →
    (QL.Cryptography.coins L).map (fun r => (detRunB M w N r c).getD false) true =
      ENNReal.ofReal (pOut M w noOracle true N c) := by
  induction N with
  | zero =>
    intro c L hN _
    obtain ⟨b, h⟩ := haltsBy_zero hN
    have e : (fun r => (detRunB M w 0 r c).getD false) = Function.const (List Bool) b := by
      funext r; rw [detRunB_zero_halted r h]; rfl
    rw [e, PMF.map_const, pOut_zero_halted h, ofReal_ite]
  | succ N ih =>
    intro c L hN hL
    rcases h : next M w c with b | c' | g | ⟨u, g⟩
    · have e : (fun r => (detRunB M w (N + 1) r c).getD false) = Function.const (List Bool) b := by
        funext r; rw [detRunB_succ_halted r h]; rfl
      rw [e, PMF.map_const, pOut_succ_halted h, ofReal_ite]
    · have e : (fun r => (detRunB M w (N + 1) r c).getD false) =
          fun r => (detRunB M w N r c').getD false := by
        funext r; rw [detRunB_succ_det r h]
      rw [e, pOut_succ_det h]
      exact ih _ L (haltsBy_succ_det h hN) (by omega)
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hb := haltsBy_succ_coin h hN
      rw [coins_succ_map_true]
      simp only [detRunB_succ_coin _ h, List.tail_cons, List.headD_cons]
      rw [ih _ L' hb.2 (by omega), ih _ L' hb.1 (by omega), pOut_succ_coin h]
      have a0 := (pOut_bounds M w noOracle noOracle_bounds true N (g true)).1
      have b0 := (pOut_bounds M w noOracle noOracle_bounds true N (g false)).1
      have half : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [show (pOut M w noOracle true N (g true) + pOut M w noOracle true N (g false)) / 2 =
          1 / 2 * pOut M w noOracle true N (g false) + 1 / 2 * pOut M w noOracle true N (g true) by ring,
        ENNReal.ofReal_add (mul_nonneg (by norm_num) b0) (mul_nonneg (by norm_num) a0),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), half]
    · have e : (fun r => (detRunB M w (N + 1) r c).getD false) =
          fun r => (detRunB M w N r (g false)).getD false := by
        funext r; rw [detRunB_succ_ask r h]
      rw [e, pOut_succ_ask h]
      have hp : noOracle u = 0 := rfl
      rw [hp, zero_mul, zero_add, sub_zero, one_mul]
      exact ih _ L (haltsBy_succ_ask h hN).2 (by omega)

/-- W1. -/
theorem coin_lawB (M : OracleTM) (w : List Sym) (N L : ℕ) (hN : RunsWithin M w N) (hL : N ≤ L) :
    PMF.bernoulli (Bridge4.clampP (pAcc M w noOracle N true)) (Bridge4.clampP_le_one _) =
      (QL.Cryptography.coins L).map (detAccB M w N) := by
  apply pmf_bool_ext
  have key : (QL.Cryptography.coins L).map (detAccB M w N) true =
      ENNReal.ofReal (pOut M w noOracle true N (initCfg M)) :=
    coins_map_true M w N (initCfg M) L hN hL
  rw [PMF.bernoulli_apply, Bool.cond_true, key]
  have hc : Bridge4.clampP (pAcc M w noOracle N true) = (pAcc M w noOracle N true).toNNReal :=
    min_eq_left (Real.toNNReal_le_one.2 (pAcc_bounds M w noOracle noOracle_bounds N true).2)
  rw [hc]
  rfl

end B4

#print axioms B4.pAcc_bounds
#print axioms B4.coin_lawB
