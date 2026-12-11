import Rev4.RevFinal
import Rev4.CoinLaw

namespace Rev4.RefWitness
open ReaderLat4A QL QL.P04 Filter

/-! (1) `advA_ppt_const` feeds the frozen corollary's first conjunct. -/
example (c : ℝ) (k : ℕ) (F : ℕ → ℝ) (h : EncryptionFromGapSVP c (fun _ => k) F)
    (Adv : POTM) (hAdv : PolyTime Adv) :
    ∃ C : ℕ, ∃ algorithm, PolynomialOnBases algorithm ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate k n)
        (Bridge4.advA (n' := k * n) (m := sampleCount k n) (q := 2 ^ n)
          (fun w => outProb Adv noOracle w true)) →
      P04.SolvesGapSVP algorithm n (C * F n) (Query := Empty) nofun := by
  obtain ⟨_, C, h1, _⟩ := h
  exact ⟨C, h1 _ (advA_ppt_const k Adv hAdv)⟩

/-- Same, through the frozen `Corollary_1_4a` itself. -/
example (hcor : Corollary_1_4a) (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) (Adv : POTM) (hAdv : PolyTime Adv) :
    ∃ C : ℕ, ∃ algorithm, PolynomialOnBases algorithm ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate k n)
        (Bridge4.advA (n' := k * n) (m := sampleCount k n) (q := 2 ^ n)
          (fun w => outProb Adv noOracle w true)) →
      P04.SolvesGapSVP algorithm n (C * ((n : ℝ) ^ (1 + 1 / k : ℝ) * Real.log n ^ (1 + 2 / k : ℝ)))
        (Query := Empty) nofun := by
  obtain ⟨_, C, h1, _⟩ := hcor c hc k hk
  exact ⟨C, h1 _ (advA_ppt_const k Adv hAdv)⟩

/-! (2) `regev_A`'s hypotheses hold for `outProb … noOracle … true` (any machine) and `noiseRate k n`, `n ≥ 2`. -/
theorem outProb_bounds (M : POTM) (O : StatelessOracle) (w : List Bool) (b : Bool) :
    0 ≤ outProb M O w b ∧ outProb M O w b ≤ 1 := by
  have bdd : BddAbove (Set.range fun N => haltProb M O w b N (initCfg M)) :=
    ⟨1, by rintro _ ⟨N, rfl⟩; exact haltProb_le_one _ _ _ _ _ _⟩
  exact ⟨(haltProb_nonneg M O w b 0 _).trans (le_ciSup bdd 0),
    ciSup_le fun N => haltProb_le_one _ _ _ _ _ _⟩

theorem noiseRate_pos (k n : ℕ) (hn : 2 ≤ n) : 0 < noiseRate k n := by
  unfold noiseRate sampleCount
  have h1 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have h2 : (0 : ℝ) < ((k * n + 1) * n + 2 * n : ℕ) := by exact_mod_cast (by positivity : 0 < (k * n + 1) * n + 2 * n)
  have : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by exact_mod_cast h1
  positivity

/-- With `regev_A` and `noiseRate_A` (bridge run 0228Z, taken here as hypotheses with their exact statements),
the frozen `Wins n (advA …)` is reader A's winning condition, for `n ≥ 2`. -/
example (hregev : ∀ {n' m q : ℕ} [NeZero q] (α : ℝ) (_ : 0 < α) (acc : List Bool → ℝ)
      (_ : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1),
      cpaAdvantage α (Bridge4.advA (n' := n') (m := m) (q := q) acc) =
        |ReaderLat4A.regevAccept n' m q α acc false - ReaderLat4A.regevAccept n' m q α acc true|)
    (hnr : ∀ k n, noiseRate k n = cor14alpha k n)
    (c : ℝ) (k n : ℕ) (hn : 2 ≤ n) (Adv : POTM) :
    ((n : ℝ) ^ (-c) ≤ cpaAdvantage (noiseRate k n)
        (Bridge4.advA (n' := k * n) (m := sampleCount k n) (q := 2 ^ n)
          (fun w => outProb Adv noOracle w true))) ↔
      indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c) := by
  rw [hregev _ (noiseRate_pos k n hn) _ (fun w => outProb_bounds Adv noOracle w true), hnr]
  rfl

/-! (3) A one-flip machine: flip, accept on `true`, reject on `false`. -/
def M1 : POTM where
  Q := Fin 3
  start := 0
  kind := fun q => if q = 0 then .flip else if q = 1 then .accept else .reject
  delta := fun q _ _ _ => (q, none, none, .stay, .stay, .stay)
  onFlip := fun _ b => if b then 1 else 2
  onAnswer := fun q _ => q

theorem M1_halts : haltsWithin M1 [] 1 (initCfg M1) := by
  intro b; cases b <;> simp [haltsWithin, M1, initCfg]

theorem M1_out : outProb M1 noOracle [] true = 1 / 2 := by
  rw [outProb_eq M1 noOracle [] true 1 M1_halts]
  simp [haltProb, M1, initCfg, haltVal]

theorem M1_coins : (QL.Cryptography.coins 1).map (detAcc M1 [] 1) true = 2⁻¹ := by
  rw [coins_succ_map_true]
  have e : QL.Cryptography.coins 0 = PMF.pure [] := rfl
  rw [e, PMF.pure_map, PMF.pure_map]
  simp [detAcc, detRun, M1, initCfg, haltOut]

/-- `coin_law` at the one-flip machine is the true statement `Bernoulli(1/2) = law of one fair coin`. -/
example : PMF.bernoulli (Bridge4.clampP (1 / 2)) (Bridge4.clampP_le_one _) =
    (QL.Cryptography.coins 1).map (detAcc M1 [] 1) := by
  rw [← M1_out]; exact coin_law M1 [] 1 1 M1_halts le_rfl

/-- And it would be false with a mis-modelled acceptance (e.g. acceptance probability 1): the two laws differ. -/
example : PMF.bernoulli (Bridge4.clampP 1) (Bridge4.clampP_le_one _) ≠
    (QL.Cryptography.coins 1).map (detAcc M1 [] 1) := by
  intro h
  have := congrArg (fun p : PMF Bool => p true) h
  simp only [M1_coins, PMF.bernoulli_apply, Bridge4.clampP] at this
  norm_num at this
  rw [eq_comm, ENNReal.inv_eq_one] at this
  norm_num at this

/-- A one-query machine: query, accept on answer `true`. With `noOracle` it never accepts, and `detRun` agrees. -/
def M2 : POTM where
  Q := Fin 3
  start := 0
  kind := fun q => if q = 0 then .query else if q = 1 then .accept else .reject
  delta := fun q _ _ _ => (q, none, none, .stay, .stay, .stay)
  onFlip := fun q _ => q
  onAnswer := fun _ b => if b then 1 else 2

theorem M2_halts : haltsWithin M2 [] 1 (initCfg M2) := by
  intro b; cases b <;> simp [haltsWithin, M2, initCfg]

theorem M2_out : outProb M2 noOracle [] true = 0 := by
  rw [outProb_eq M2 noOracle [] true 1 M2_halts]
  simp [haltProb, M2, initCfg, haltVal, noOracle]

theorem M2_det (r : List Bool) : detAcc M2 [] 1 r = false := by
  simp [detAcc, detRun, M2, initCfg, haltOut]

end Rev4.RefWitness

#print axioms Rev4.RefWitness.outProb_bounds
#print axioms Rev4.RefWitness.M1_coins
