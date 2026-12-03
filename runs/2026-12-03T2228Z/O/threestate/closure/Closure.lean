import Readings.threestate
import ComparatorChallenges.ThreeStateSupercritical
import ComparatorChallenges.ThreeStateTreeClauses

/-!
# Closure of family `threestate` (target O, O152, run 2026-12-03T2228Z)

Frozen statements: `OAI.ThreeState.regular_supercritical`, `OAI.ThreeState.poisson_supercritical`
(challenge `ThreeStateSupercritical`), `OAI.ThreeState.TreeClauses.Tree.regular_reconstructs_above_KS`,
`OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS` (challenge `ThreeStateTreeClauses`);
scope document 229. The two challenges declare disjoint names (`OAI.ThreeState.*` against
`OAI.ThreeState.TreeClauses.*`), so one closure module imports both; readers A and B are closed against
`ThreeStateSupercritical`, reader C against `ThreeStateTreeClauses`, each in its own section.

The frozen statements cover only the supercritical (reconstruction) direction. Every reading theorem is a
conjunction or an iff that also contains non-reconstruction, monotonicity, or (reader B) the finiteness of an
`ENNReal` sum, so no reading is closed outright: all are status (c), proved below modulo named Props.

Named Props, two kinds.
* Bridges (reader model equals frozen model; true by Lemma fnd:ordered of the paper plus the identification
  of the reader's recursive likelihood with the frozen recursive `PMF`): `BridgeA_reg`, `BridgeA_poi`,
  `BridgeB_reg`, `BridgeB_poi`, `BridgeC_reg`, `BridgeC_poi`, and B's finiteness `FiniteB_reg`, `FiniteB_poi`.
  The missing facts: (i) the pushforward identity, the reader's ordered likelihood (tuples, lists, or
  labelled finsets of words) summed over a fibre of the forgetful map to the frozen `Multiset` observation
  equals the frozen `observedLaw` (frozen `iidList` written as a product over a list of fixed length, then
  `PMF.map` to multisets, then the reindexing of tuples of fibres); (ii) aggregation, the posterior is
  constant on each fibre (children may be permuted), so for each spin the signed quantities
  `L_i(t) - m(t)` have one sign on a fibre and the sum of absolute values over the fibre is the absolute value
  of the sum; (iii) for B, the normalisation `∑ marg = 1` over lists of all lengths. None is in Mathlib; each
  is a recursion over the reader's observation type. Not proved in the time box.
  Proved instead (`advGW_eq_advB`, `bridge_poi_A_iff_B`): reader A's and reader B's Poisson models give the
  same advantage for every admissible `λ`, so `BridgeB_poi` is equivalent to `BridgeA_poi` and the Poisson
  bridge is one missing fact for both readers.
* No frozen statement (scope document 229 says non-reconstruction at or below the threshold is outside the
  selection): `SubcritReg`, `SubcritPoi`, `SubcritTCReg`, `SubcritTCPoi` (non-reconstruction for `dλ² ≤ 1`,
  stated on the frozen models), `AntitoneReg`, `AntitonePoi`, `AntitoneTCReg`, `AntitoneTCPoi`
  (Proposition fnd:limit, information degradation, on the frozen models).

Refutation attempts for each Prop (boundary and junk edges) are recorded at its definition.

Links (reader theorem: frozen theorem used; Props).
* A `reading_limit_regular`: none (no frozen statement); `BridgeA_reg`, `AntitoneReg`.
* A `reading_limit_poisson`: none; `BridgeA_poi`, `AntitonePoi`.
* A `reading_threshold_regular`: `regular_supercritical`; `BridgeA_reg`, `SubcritReg`.
* A `reading_threshold_poisson`: `poisson_supercritical`; `BridgeA_poi`, `SubcritPoi`.
* A `reading_negative_regular`, `reading_negative_poisson`: the threshold closures plus the proved
  arithmetic `neg_side_rpow`; same Props.
* B `readingRegLimitFinite`, `readingPoiLimitFinite`: none; `FiniteB_*`, `BridgeB_*`, `Antitone*`.
* B `readingRegThreshold`, `readingPoiThreshold`: the Supercritical theorems; `BridgeB_*`, `Subcrit*`.
* B `readingRegNegative`, `readingPoiNegative`: thresholds plus `neg_side_sqrt`; same Props.
* B `readingRegThreeColoring`, `readingPoiThreeColoring`: the equality case of the thresholds (no frozen
  statement); `BridgeB_*`, `Subcrit*`.
* C `regular_limit_exists`, `poisson_limit_exists`: none; `BridgeC_*`, `AntitoneTC*` (the limit in `ℝ≥0∞`
  then exists by monotone convergence, proved).
* C `regular_threshold`, `poisson_threshold`: `regular_reconstructs_above_KS`,
  `poisson_reconstructs_above_KS`; `BridgeC_*`, `SubcritTC*`.
* C `regular_negative_side`, `poisson_negative_side`, `regular_four_nonrecon`, `poisson_four_nonrecon`:
  thresholds plus `neg_side_rpow`; same Props.

Proved auditor facts on the frozen statements: `tc_regular_forces_two` and `tc_poisson_forces_one` (the
TreeClauses statements omit `2 ≤ b` and `1 < d`, which their Kesten-Stigum hypothesis implies on the
admissible range, so nothing is lost); `frozen_nonvacuous_*` (the hypotheses are met); nonnegativity of
both frozen advantages; the junk values in the frozen definitions are harmless: the posterior on null atoms
(one third in Supercritical, an `ℝ≥0∞` zero division giving zero in TreeClauses) is multiplied by the null
mass, and a non-summable real `tsum` would be zero, which has no positive limit, so junk can never make
`Reconstructs` easier. The frozen statements say what scope document 229 says (supercritical direction, regular
`b`-ary and Poisson trees, advantage averaged over trees and spins with extinct trees counted, positive limit).
-/

open Filter Topology
open scoped ENNReal NNReal

namespace ThreeStateClosure

/-! ## Generic lemmas -/

theorem frozen_adv_nonneg {α : Type*} (law : OAI.ThreeState.Spin → PMF α) :
    0 ≤ OAI.ThreeState.advantage law :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))

theorem tc_adv_nonneg (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam) (off : PMF ℕ)
    (ℓ : ℕ) : 0 ≤ OAI.ThreeState.TreeClauses.advantage lam h off ℓ :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))

theorem iff_of_sup_sub {a : ℕ → ℝ} {x : ℝ}
    (hsup : 1 < x → ∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 L))
    (hsub : x ≤ 1 → Tendsto a atTop (𝓝 0)) :
    (∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 L)) ↔ 1 < x := by
  constructor
  · rintro ⟨L, hL, ht⟩
    by_contra hx
    have := tendsto_nhds_unique ht (hsub (not_lt.mp hx))
    linarith
  · exact hsup

theorem limit_of_antitone_nonneg {a : ℕ → ℝ} (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩⟩

theorem C_recon_of {f : ℕ → ℝ} (h : ∃ L : ℝ, 0 < L ∧ Tendsto f atTop (𝓝 L)) :
    ReaderC.Recon (fun n => ENNReal.ofReal (f n)) := by
  obtain ⟨L, hL, ht⟩ := h
  exact ⟨L, hL, ENNReal.tendsto_ofReal ht⟩

theorem C_nonrecon_of {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    ReaderC.NonRecon (fun n => ENNReal.ofReal (f n)) := by
  have := ENNReal.tendsto_ofReal h
  rwa [ENNReal.ofReal_zero] at this

theorem C_iff_of {f : ℕ → ℝ} {x : ℝ}
    (hsup : 1 < x → ∃ L : ℝ, 0 < L ∧ Tendsto f atTop (𝓝 L))
    (hsub : x ≤ 1 → Tendsto f atTop (𝓝 0)) :
    ReaderC.Recon (fun n => ENNReal.ofReal (f n)) ↔ 1 < x := by
  constructor
  · rintro ⟨L, hL, ht⟩
    by_contra hx
    have h0 := C_nonrecon_of (hsub (not_lt.mp hx))
    have := tendsto_nhds_unique ht h0
    rw [ENNReal.ofReal_eq_zero] at this
    linarith
  · exact fun hx => C_recon_of (hsup hx)

/-- The negative-side arithmetic, with `d^{-1/2}` as `(√d)⁻¹`. -/
theorem neg_side_sqrt (d : ℝ) (hd : 0 < d) (lam : ℝ) (h1 : -1 / 2 ≤ lam) (h2 : lam < 0) :
    1 < d * lam ^ 2 ↔ (4 < d ∧ lam < -(Real.sqrt d)⁻¹) := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hss : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have hinv : Real.sqrt d * (Real.sqrt d)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hti : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr hs
  constructor
  · intro h
    refine ⟨by nlinarith, ?_⟩
    by_contra hc
    replace hc := not_lt.mp hc
    -- 0 < -lam ≤ (√d)⁻¹, so √d * (-lam) ≤ 1
    have h3 : Real.sqrt d * (-lam) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show -lam ≤ (Real.sqrt d)⁻¹ by linarith) hs.le
      linarith
    have h4 : 0 ≤ Real.sqrt d * (-lam) := mul_nonneg hs.le (by linarith)
    have : d * lam ^ 2 = (Real.sqrt d * (-lam)) ^ 2 := by linear_combination (-lam ^ 2) * hss
    nlinarith
  · rintro ⟨_, h⟩
    have h3 : 1 < Real.sqrt d * (-lam) := by
      have := mul_lt_mul_of_pos_left (show (Real.sqrt d)⁻¹ < -lam by linarith) hs
      linarith
    have : d * lam ^ 2 = (Real.sqrt d * (-lam)) ^ 2 := by linear_combination (-lam ^ 2) * hss
    nlinarith

/-- The negative-side arithmetic, with `d^{-1/2}` as a real power. -/
theorem neg_side_rpow (d : ℝ) (hd : 0 < d) (lam : ℝ) (h1 : -1 / 2 ≤ lam) (h2 : lam < 0) :
    1 < d * lam ^ 2 ↔ (4 < d ∧ lam < -(d ^ (-(1 / 2 : ℝ)))) := by
  have : d ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
    rw [Real.rpow_neg hd.le, Real.sqrt_eq_rpow]
  rw [this]
  exact neg_side_sqrt d hd lam h1 h2

/-! ## Named Props: bridges (reader model = frozen model) -/

/-- Reader A's ordered regular advantage (`Fin b`-tuples) equals the frozen unlabelled one (`Multiset`).
Refutation attempts: `ℓ = 0` (both observe the root spin, both equal two thirds); `λ = 0` (both vanish for
`ℓ ≥ 1`); `λ = 1` (both two thirds); `b = 2, ℓ = 1` (the ordered pairs `(s,t)`, `(t,s)` have one
posterior, the multiset `{s,t}` carries their sum); the frozen posterior's value on null atoms is weighted
by zero. Holds by Lemma fnd:ordered. -/
def BridgeA_reg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderA.advReg b lam = OAI.ThreeState.regularAdvantage b lam h

/-- Reader A's ordered Poisson advantage (lists, extinct subtrees included) equals the frozen one.
Refutation attempts as above; the Poisson masses agree (`poissonMeasure d.toNNReal` of a singleton and
`exp (-d) d^k / k!` with `d > 1`); reader A's real `tsum` is summable (nonnegative terms bounded by a
probability mass function), so it is not a junk zero. -/
def BridgeA_poi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderA.advGW d lam = OAI.ThreeState.poissonAdvantage d hd lam h

/-- Reader B, regular model (lists, offspring mass the indicator of length `b`). Same attempts as A. -/
def BridgeB_reg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderB.adv (ReaderB.regPMF b) lam = OAI.ThreeState.regularAdvantage b lam h

/-- Reader B, Poisson model. Same attempts as A (reader B's `toReal` of an `ℝ≥0∞` sum equals the real sum
of the terms whatever their summability, by `ENNReal.tsum_toReal_eq`). -/
def BridgeB_poi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    ReaderB.adv (ReaderB.poiPMF d) lam = OAI.ThreeState.poissonAdvantage d hd lam h

/-- Reader B's own finiteness conjunct, regular model: the `ℝ≥0∞` sum is finite (it is at most the total
mass one). Refutation attempt: the terms are `ofReal` of nonnegative reals at most the marginal mass, and
the marginal masses over lists of every length sum to one, lengths other than `b` having mass zero. -/
def FiniteB_reg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ lam : ℝ, ReaderB.Admissible lam → ∀ ℓ : ℕ,
    ReaderB.advE (ReaderB.regPMF b) lam ℓ ≠ ⊤

/-- Reader B's finiteness conjunct, Poisson model (same argument, Poisson masses summing to one). -/
def FiniteB_poi : Prop :=
  ∀ d : ℝ, 1 < d → ∀ lam : ℝ, ReaderB.Admissible lam → ∀ ℓ : ℕ,
    ReaderB.advE (ReaderB.poiPMF d) lam ℓ ≠ ⊤

/-- Reader C (labelled finsets of words with spins, posterior as a ratio of sums over trees with the same
observation) against the TreeClauses model. Refutation attempts: `ℓ = 0` (one vertex, root observed);
trees with an extinct vertex at depth below `ℓ` (Poisson factor `exp (-d)`, present in both); the regular
indicator kills every non-full tree in both; null observations weighted by zero in both. -/
def BridgeC_reg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    ReaderC.advRegular b lam =
      fun n => ENNReal.ofReal (OAI.ThreeState.TreeClauses.advantage lam h (PMF.pure b) n)

/-- Reader C, Poisson model, against TreeClauses with rate `d.toNNReal` (equal to `d` as `d > 1`). -/
def BridgeC_poi : Prop :=
  ∀ (d : ℝ), 1 < d → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    ReaderC.advPoisson d lam =
      fun n => ENNReal.ofReal
        (OAI.ThreeState.TreeClauses.advantage lam h (OAI.ThreeState.TreeClauses.poissonPMF d.toNNReal) n)

/-! ## Proved link: reader A's and reader B's Poisson models agree

Reader A's `ObsGW` and reader B's `Obs` are the same recursion (spin at height zero, lists above), and
`poisMass` is `poiPMF`; the equivalence `eAB` is built level by level and the advantages agree for admissible
`λ` (reader A's real `tsum` and reader B's `toReal` of an `ℝ≥0∞` `tsum` coincide whatever the summability, by
`ENNReal.tsum_toReal_eq`). So `BridgeB_poi` is equivalent to `BridgeA_poi`. -/

def eAB : (k : ℕ) → ReaderA.ObsGW k ≃ ReaderB.Obs k
  | 0 => Equiv.refl (Fin 3)
  | k + 1 => Equiv.listEquivOfEquiv (eAB k)

theorem K_nonneg_A {lam : ℝ} (h1 : -1 / 2 ≤ lam) (h2 : lam ≤ 1) (i j : Fin 3) :
    0 ≤ ReaderA.K lam i j := by
  unfold ReaderA.K; split_ifs <;> linarith

theorem likB_poi_nonneg (d lam : ℝ) (h1 : -1 / 2 ≤ lam) (h2 : lam ≤ 1) :
    ∀ (k : ℕ) (o : ReaderB.Obs k) (s : ReaderB.Spin), 0 ≤ ReaderB.lik (ReaderB.poiPMF d) lam k o s
  | 0, o, s => by
      simp only [ReaderB.lik]; split_ifs <;> norm_num
  | k + 1, o, s => by
      simp only [ReaderB.lik]
      refine mul_nonneg MeasureTheory.measureReal_nonneg (List.prod_nonneg fun x hx => ?_)
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg (K_nonneg_A h1 h2 s t) (likB_poi_nonneg d lam h1 h2 k c t)

theorem list_aux {α β : Type} (e : α → β) (f : α → ℝ) (g : β → ℝ) (hfg : ∀ a, f a = g (e a))
    (p q : ℕ → ℝ) (hpq : p = q) (l : List α) :
    p l.length * (l.map f).prod = q (l.map e).length * ((l.map e).map g).prod := by
  rw [hpq, List.length_map, List.map_map]
  congr 2
  exact List.map_congr_left fun a _ => hfg a

theorem likGW_eq (d lam : ℝ) :
    ∀ (k : ℕ) (t : ReaderA.ObsGW k) (s : Fin 3),
      ReaderA.likGW d lam k t s = ReaderB.lik (ReaderB.poiPMF d) lam k (eAB k t) s
  | 0, t, s => rfl
  | k + 1, t, s => by
      have he : eAB (k + 1) t = List.map (eAB k) (show List (ReaderA.ObsGW k) from t) := rfl
      rw [he]
      exact list_aux (eAB k) _ _ (fun c => Finset.sum_congr rfl fun j _ => by
        rw [likGW_eq d lam k c j]; rfl) _ _ rfl t


theorem advTerm_eq (lam : ℝ) (ℓ : ℕ) (o : ReaderB.Obs ℓ) (π : ℕ → ℝ)
    (hnn : ∀ s, 0 ≤ ReaderB.lik π lam ℓ o s) :
    ReaderA.advTerm (fun s => ReaderB.lik π lam ℓ o s) =
      ReaderB.marg π lam ℓ o * ReaderB.tv (ReaderB.post π lam ℓ o) (fun _ => 1 / 3) := by
  have hm : ReaderA.atomProb (fun s => ReaderB.lik π lam ℓ o s) = ReaderB.marg π lam ℓ o := rfl
  have hm0 : 0 ≤ ReaderB.marg π lam ℓ o :=
    Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num) (hnn s)
  unfold ReaderA.advTerm
  rw [hm]
  congr 1
  unfold ReaderA.tv ReaderB.tv ReaderA.posterior ReaderB.post ReaderA.unif
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm]
  rcases hm0.lt_or_eq with h | h
  · simp only [h, h.ne', ↓reduceIte]; rfl
  · simp only [← h, lt_irrefl, ↓reduceIte]

theorem advGW_eq_advB (d lam : ℝ) (h1 : -1 / 2 ≤ lam) (h2 : lam ≤ 1) :
    ReaderA.advGW d lam = ReaderB.adv (ReaderB.poiPMF d) lam := by
  funext ℓ
  unfold ReaderA.advGW ReaderB.adv ReaderB.advE
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  rw [← (eAB ℓ).tsum_eq]
  refine tsum_congr fun t => ?_
  have hl : (ReaderA.likGW d lam ℓ t) = fun s => ReaderB.lik (ReaderB.poiPMF d) lam ℓ (eAB ℓ t) s :=
    funext fun s => likGW_eq d lam ℓ t s
  rw [hl, advTerm_eq lam ℓ _ _ (likB_poi_nonneg d lam h1 h2 ℓ _), ENNReal.toReal_ofReal]
  refine mul_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num)
    (likB_poi_nonneg d lam h1 h2 ℓ _ s)) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem bridge_poi_A_iff_B : BridgeA_poi ↔ BridgeB_poi := by
  constructor
  · intro hA d hd lam h
    rw [← advGW_eq_advB d lam (by linarith [h.1]) h.2]
    exact hA d hd lam h
  · intro hB d hd lam h
    rw [advGW_eq_advB d lam (by linarith [h.1]) h.2]
    exact hB d hd lam h

/-! ## Named Props: no frozen statement (non-reconstruction and fnd:limit, on the frozen models) -/

/-- Non-reconstruction at or below the threshold, regular tree (Theorem thm:threshold, second direction;
equality `bλ² = 1` included). Refutation attempts: `λ = 0` (the advantage is zero from depth one);
`λ = -1/2, b = 4` (proper three-colourings of the four-ary tree, the paper's stated case); no junk value
enters (finite support at each depth). Not proved: the paper's main contribution, outside scope 229. -/
def SubcritReg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam), (b : ℝ) * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.regularAdvantage b lam h) atTop (𝓝 0)

/-- Non-reconstruction at or below the threshold, Poisson tree. -/
def SubcritPoi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam), d * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.poissonAdvantage d hd lam h) atTop (𝓝 0)

/-- Proposition fnd:limit, regular tree (data processing: the depth `ℓ + 1` observation is a garbling of
the depth `ℓ` observation, the tree layer being independent of the spins). Refutation attempt: depth zero
to one (the advantage at depth zero is the maximum two thirds). -/
def AntitoneReg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    Antitone (OAI.ThreeState.regularAdvantage b lam h)

/-- Proposition fnd:limit, Poisson tree. -/
def AntitonePoi : Prop :=
  ∀ (d : ℝ) (hd : 1 < d) (lam : ℝ) (h : OAI.ThreeState.Admissible lam),
    Antitone (OAI.ThreeState.poissonAdvantage d hd lam h)

/-- `SubcritReg` on the TreeClauses model (same mathematical statement). -/
def SubcritTCReg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    (b : ℝ) * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.TreeClauses.advantage lam h (PMF.pure b)) atTop (𝓝 0)

/-- `SubcritPoi` on the TreeClauses model. -/
def SubcritTCPoi : Prop :=
  ∀ d : ℝ≥0, 1 < (d : ℝ) → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    (d : ℝ) * lam ^ 2 ≤ 1 →
    Tendsto (OAI.ThreeState.TreeClauses.advantage lam h (OAI.ThreeState.TreeClauses.poissonPMF d))
      atTop (𝓝 0)

/-- `AntitoneReg` on the TreeClauses model. -/
def AntitoneTCReg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    Antitone (OAI.ThreeState.TreeClauses.advantage lam h (PMF.pure b))

/-- `AntitonePoi` on the TreeClauses model. -/
def AntitoneTCPoi : Prop :=
  ∀ d : ℝ≥0, 1 < (d : ℝ) → ∀ (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam),
    Antitone (OAI.ThreeState.TreeClauses.advantage lam h (OAI.ThreeState.TreeClauses.poissonPMF d))

/-! ## Auditor facts on the frozen statements (proved) -/

theorem sq_le_one_of_adm {lam : ℝ} (h1 : -(1 / 2 : ℝ) ≤ lam) (h2 : lam ≤ 1) : lam ^ 2 ≤ 1 := by
  nlinarith

/-- `regular_reconstructs_above_KS` has no hypothesis `2 ≤ b`; its hypotheses imply it. -/
theorem tc_regular_forces_two (b : ℕ) (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam)
    (hKS : 1 < (b : ℝ) * lam ^ 2) : 2 ≤ b := by
  have hl := sq_le_one_of_adm h.1 h.2
  have hb : (1 : ℝ) < b := by nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b), sq_nonneg lam]
  exact_mod_cast hb

/-- `poisson_reconstructs_above_KS` has no hypothesis `1 < d`; its hypotheses imply it. -/
theorem tc_poisson_forces_one (d : ℝ≥0) (lam : ℝ) (h : OAI.ThreeState.TreeClauses.Admissible lam)
    (hKS : 1 < (d : ℝ) * lam ^ 2) : 1 < (d : ℝ) := by
  have hl := sq_le_one_of_adm h.1 h.2
  nlinarith [d.coe_nonneg, sq_nonneg lam]

theorem adm_one : OAI.ThreeState.Admissible 1 := ⟨by norm_num, le_rfl⟩

/-- The hypotheses of `regular_supercritical` are met (`b = 2`, `λ = 1`). -/
theorem frozen_nonvacuous_regular :
    OAI.ThreeState.Reconstructs (OAI.ThreeState.regularAdvantage 2 1 adm_one) :=
  OAI.ThreeState.regular_supercritical 2 le_rfl 1 adm_one (by norm_num)

/-- The hypotheses of `poisson_supercritical` are met (`d = 2`, `λ = 1`). -/
theorem frozen_nonvacuous_poisson :
    OAI.ThreeState.Reconstructs (OAI.ThreeState.poissonAdvantage 2 (by norm_num) 1 adm_one) :=
  OAI.ThreeState.poisson_supercritical 2 (by norm_num) 1 adm_one (by norm_num)

/-- The hypotheses of the TreeClauses statements are met. -/
theorem frozen_nonvacuous_tc :
    OAI.ThreeState.TreeClauses.Reconstructs 1 adm_one (PMF.pure 2) ∧
    OAI.ThreeState.TreeClauses.Reconstructs 1 adm_one (OAI.ThreeState.TreeClauses.poissonPMF 2) :=
  ⟨OAI.ThreeState.TreeClauses.Tree.regular_reconstructs_above_KS 2 1 adm_one (by norm_num),
   OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS 2 1 adm_one (by norm_num)⟩

/-! ## Reader A (against `ThreeStateSupercritical`) -/

section ReaderAClosure

theorem closure_A_threshold_regular (hB : BridgeA_reg) (hS : SubcritReg) :
    type_of% @ReaderA.reading_threshold_regular := by
  intro b hb lam h1 h2
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB b hb lam h]
  have hsup : 1 < (b : ℝ) * lam ^ 2 →
      ReaderA.Reconstructs (OAI.ThreeState.regularAdvantage b lam h) :=
    fun hc => OAI.ThreeState.regular_supercritical b hb lam h hc
  have hsub : (b : ℝ) * lam ^ 2 ≤ 1 →
      ReaderA.NonReconstructs (OAI.ThreeState.regularAdvantage b lam h) :=
    fun hc => hS b hb lam h hc
  exact ⟨hsup, hsub, fun he => hsub he.le, iff_of_sup_sub hsup hsub⟩

theorem closure_A_threshold_poisson (hB : BridgeA_poi) (hS : SubcritPoi) :
    type_of% @ReaderA.reading_threshold_poisson := by
  intro d hd lam h1 h2
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB d hd lam h]
  have hsup : 1 < d * lam ^ 2 →
      ReaderA.Reconstructs (OAI.ThreeState.poissonAdvantage d hd lam h) :=
    fun hc => OAI.ThreeState.poisson_supercritical d hd lam h hc
  have hsub : d * lam ^ 2 ≤ 1 →
      ReaderA.NonReconstructs (OAI.ThreeState.poissonAdvantage d hd lam h) :=
    fun hc => hS d hd lam h hc
  exact ⟨hsup, hsub, fun he => hsub he.le, iff_of_sup_sub hsup hsub⟩

theorem closure_A_limit_regular (hB : BridgeA_reg) (hA : AntitoneReg) :
    type_of% @ReaderA.reading_limit_regular := by
  intro b hb lam h1 h2
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB b hb lam h]
  exact ⟨hA b hb lam h, limit_of_antitone_nonneg (hA b hb lam h) fun _ => frozen_adv_nonneg _⟩

theorem closure_A_limit_poisson (hB : BridgeA_poi) (hA : AntitonePoi) :
    type_of% @ReaderA.reading_limit_poisson := by
  intro d hd lam h1 h2
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB d hd lam h]
  exact ⟨hA d hd lam h, limit_of_antitone_nonneg (hA d hd lam h) fun _ => frozen_adv_nonneg _⟩

theorem closure_A_negative_regular (hB : BridgeA_reg) (hS : SubcritReg) :
    type_of% @ReaderA.reading_negative_regular := by
  intro b hb
  refine ⟨fun lam h1 h2 => ?_, fun h4 => ?_⟩
  · rw [(closure_A_threshold_regular hB hS b hb lam h1 (by linarith)).2.2.2,
      neg_side_rpow (b : ℝ) (by positivity) lam h1 h2]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by exact_mod_cast h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨by exact_mod_cast h, h'⟩
  · subst h4
    exact (closure_A_threshold_regular hB hS 4 hb (-1 / 2) le_rfl (by norm_num)).2.1 (by norm_num)

theorem closure_A_negative_poisson (hB : BridgeA_poi) (hS : SubcritPoi) :
    type_of% @ReaderA.reading_negative_poisson := by
  intro d hd
  refine ⟨fun lam h1 h2 => ?_, fun h4 => ?_⟩
  · rw [(closure_A_threshold_poisson hB hS d hd lam h1 (by linarith)).2.2.2,
      neg_side_rpow d (by linarith) lam h1 h2]
  · subst h4
    exact (closure_A_threshold_poisson hB hS 4 hd (-1 / 2) le_rfl (by norm_num)).2.1 (by norm_num)

end ReaderAClosure

/-! ## Reader B (against `ThreeStateSupercritical`) -/

section ReaderBClosure

theorem closure_B_RegThreshold (hB : BridgeB_reg) (hS : SubcritReg) :
    type_of% @ReaderB.readingRegThreshold := by
  intro b hb lam hl
  obtain ⟨h1, h2⟩ := hl
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB b hb lam h]
  have hsup : 1 < (b : ℝ) * lam ^ 2 →
      ReaderB.Recon (OAI.ThreeState.regularAdvantage b lam h) :=
    fun hc => OAI.ThreeState.regular_supercritical b hb lam h hc
  have hsub : (b : ℝ) * lam ^ 2 ≤ 1 →
      ReaderB.NonRecon (OAI.ThreeState.regularAdvantage b lam h) :=
    fun hc => hS b hb lam h hc
  exact ⟨hsup, hsub, iff_of_sup_sub hsup hsub⟩

theorem closure_B_PoiThreshold (hB : BridgeB_poi) (hS : SubcritPoi) :
    type_of% @ReaderB.readingPoiThreshold := by
  intro d hd lam hl
  obtain ⟨h1, h2⟩ := hl
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB d hd lam h]
  have hsup : 1 < d * lam ^ 2 →
      ReaderB.Recon (OAI.ThreeState.poissonAdvantage d hd lam h) :=
    fun hc => OAI.ThreeState.poisson_supercritical d hd lam h hc
  have hsub : d * lam ^ 2 ≤ 1 →
      ReaderB.NonRecon (OAI.ThreeState.poissonAdvantage d hd lam h) :=
    fun hc => hS d hd lam h hc
  exact ⟨hsup, hsub, iff_of_sup_sub hsup hsub⟩

theorem closure_B_RegLimitFinite (hF : FiniteB_reg) (hB : BridgeB_reg) (hA : AntitoneReg) :
    type_of% @ReaderB.readingRegLimitFinite := by
  intro b hb lam hl
  refine ⟨hF b hb lam hl, ?_⟩
  obtain ⟨h1, h2⟩ := hl
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  unfold ReaderB.LimitExists
  rw [hB b hb lam h]
  exact ⟨hA b hb lam h, limit_of_antitone_nonneg (hA b hb lam h) fun _ => frozen_adv_nonneg _⟩

theorem closure_B_PoiLimitFinite (hF : FiniteB_poi) (hB : BridgeB_poi) (hA : AntitonePoi) :
    type_of% @ReaderB.readingPoiLimitFinite := by
  intro d hd lam hl
  refine ⟨hF d hd lam hl, ?_⟩
  obtain ⟨h1, h2⟩ := hl
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  unfold ReaderB.LimitExists
  rw [hB d hd lam h]
  exact ⟨hA d hd lam h, limit_of_antitone_nonneg (hA d hd lam h) fun _ => frozen_adv_nonneg _⟩

theorem closure_B_RegNegative (hB : BridgeB_reg) (hS : SubcritReg) :
    type_of% @ReaderB.readingRegNegative := by
  intro b hb lam hl hneg
  rw [(closure_B_RegThreshold hB hS b hb lam hl).2.2]
  exact neg_side_sqrt (b : ℝ) (by positivity) lam hl.1 hneg

theorem closure_B_PoiNegative (hB : BridgeB_poi) (hS : SubcritPoi) :
    type_of% @ReaderB.readingPoiNegative := by
  intro d hd lam hl hneg
  rw [(closure_B_PoiThreshold hB hS d hd lam hl).2.2]
  exact neg_side_sqrt d (by linarith) lam hl.1 hneg

theorem closure_B_RegThreeColoring (hB : BridgeB_reg) (hS : SubcritReg) :
    type_of% @ReaderB.readingRegThreeColoring :=
  (closure_B_RegThreshold hB hS 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

theorem closure_B_PoiThreeColoring (hB : BridgeB_poi) (hS : SubcritPoi) :
    type_of% @ReaderB.readingPoiThreeColoring :=
  (closure_B_PoiThreshold hB hS 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

end ReaderBClosure

/-! ## Reader C (against `ThreeStateTreeClauses`) -/

section ReaderCClosure

theorem closure_C_regular_threshold (hB : BridgeC_reg) (hS : SubcritTCReg) :
    type_of% @ReaderC.regular_threshold := by
  intro b hb lam hlam
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  rw [hB b hb lam h]
  have hsup : 1 < (b : ℝ) * lam ^ 2 → ∃ L : ℝ, 0 < L ∧
      Tendsto (OAI.ThreeState.TreeClauses.advantage lam h (PMF.pure b)) atTop (𝓝 L) :=
    fun hc => OAI.ThreeState.TreeClauses.Tree.regular_reconstructs_above_KS b lam h hc
  have hsub := hS b hb lam h
  exact ⟨fun hc => C_recon_of (hsup hc), fun hc => C_nonrecon_of (hsub hc), C_iff_of hsup hsub⟩

theorem closure_C_poisson_threshold (hB : BridgeC_poi) (hS : SubcritTCPoi) :
    type_of% @ReaderC.poisson_threshold := by
  intro d hd lam hlam
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  have hc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d (by linarith)
  rw [hB d hd lam h]
  have hsup : 1 < d * lam ^ 2 → ∃ L : ℝ, 0 < L ∧
      Tendsto (OAI.ThreeState.TreeClauses.advantage lam h
        (OAI.ThreeState.TreeClauses.poissonPMF d.toNNReal)) atTop (𝓝 L) := fun hk =>
    OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS d.toNNReal lam h (by rw [hc]; exact hk)
  have hsub : d * lam ^ 2 ≤ 1 → Tendsto (OAI.ThreeState.TreeClauses.advantage lam h
        (OAI.ThreeState.TreeClauses.poissonPMF d.toNNReal)) atTop (𝓝 0) := fun hk =>
    hS d.toNNReal (by rw [hc]; exact hd) lam h (by rw [hc]; exact hk)
  exact ⟨fun hk => C_recon_of (hsup hk), fun hk => C_nonrecon_of (hsub hk), C_iff_of hsup hsub⟩

theorem closure_C_regular_limit_exists (hB : BridgeC_reg) (hA : AntitoneTCReg) :
    type_of% @ReaderC.regular_limit_exists := by
  intro b hb lam hlam
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  rw [hB b hb lam h]
  have hanti : Antitone fun n =>
      ENNReal.ofReal (OAI.ThreeState.TreeClauses.advantage lam h (PMF.pure b) n) :=
    fun _ _ hmn => ENNReal.ofReal_le_ofReal (hA b hb lam h hmn)
  exact ⟨_, tendsto_atTop_iInf hanti, hanti⟩

theorem closure_C_poisson_limit_exists (hB : BridgeC_poi) (hA : AntitoneTCPoi) :
    type_of% @ReaderC.poisson_limit_exists := by
  intro d hd lam hlam
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  have hc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d (by linarith)
  rw [hB d hd lam h]
  have hanti : Antitone fun n => ENNReal.ofReal (OAI.ThreeState.TreeClauses.advantage lam h
      (OAI.ThreeState.TreeClauses.poissonPMF d.toNNReal) n) :=
    fun _ _ hmn => ENNReal.ofReal_le_ofReal (hA d.toNNReal (by rw [hc]; exact hd) lam h hmn)
  exact ⟨_, tendsto_atTop_iInf hanti, hanti⟩

theorem closure_C_regular_negative_side (hB : BridgeC_reg) (hS : SubcritTCReg) :
    type_of% @ReaderC.regular_negative_side := by
  intro b hb lam hlam
  rw [(closure_C_regular_threshold hB hS b hb lam ⟨hlam.1, by linarith [hlam.2]⟩).2.2]
  exact neg_side_rpow (b : ℝ) (by positivity) lam hlam.1 hlam.2

theorem closure_C_poisson_negative_side (hB : BridgeC_poi) (hS : SubcritTCPoi) :
    type_of% @ReaderC.poisson_negative_side := by
  intro d hd lam hlam
  rw [(closure_C_poisson_threshold hB hS d hd lam ⟨hlam.1, by linarith [hlam.2]⟩).2.2]
  exact neg_side_rpow d (by linarith) lam hlam.1 hlam.2

theorem closure_C_regular_four_nonrecon (hB : BridgeC_reg) (hS : SubcritTCReg) :
    type_of% @ReaderC.regular_four_nonrecon :=
  (closure_C_regular_threshold hB hS 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

theorem closure_C_poisson_four_nonrecon (hB : BridgeC_poi) (hS : SubcritTCPoi) :
    type_of% @ReaderC.poisson_four_nonrecon :=
  (closure_C_poisson_threshold hB hS 4 (by norm_num) (-1 / 2) ⟨le_rfl, by norm_num⟩).2.1 (by norm_num)

end ReaderCClosure

end ThreeStateClosure

#print axioms ThreeStateClosure.neg_side_sqrt
#print axioms ThreeStateClosure.neg_side_rpow
#print axioms ThreeStateClosure.tc_regular_forces_two
#print axioms ThreeStateClosure.tc_poisson_forces_one
#print axioms ThreeStateClosure.frozen_nonvacuous_regular
#print axioms ThreeStateClosure.frozen_nonvacuous_poisson
#print axioms ThreeStateClosure.frozen_nonvacuous_tc
#print axioms ThreeStateClosure.advGW_eq_advB
#print axioms ThreeStateClosure.bridge_poi_A_iff_B
#print axioms ThreeStateClosure.closure_A_threshold_regular
#print axioms ThreeStateClosure.closure_A_threshold_poisson
#print axioms ThreeStateClosure.closure_A_limit_regular
#print axioms ThreeStateClosure.closure_A_limit_poisson
#print axioms ThreeStateClosure.closure_A_negative_regular
#print axioms ThreeStateClosure.closure_A_negative_poisson
#print axioms ThreeStateClosure.closure_B_RegThreshold
#print axioms ThreeStateClosure.closure_B_PoiThreshold
#print axioms ThreeStateClosure.closure_B_RegLimitFinite
#print axioms ThreeStateClosure.closure_B_PoiLimitFinite
#print axioms ThreeStateClosure.closure_B_RegNegative
#print axioms ThreeStateClosure.closure_B_PoiNegative
#print axioms ThreeStateClosure.closure_B_RegThreeColoring
#print axioms ThreeStateClosure.closure_B_PoiThreeColoring
#print axioms ThreeStateClosure.closure_C_regular_threshold
#print axioms ThreeStateClosure.closure_C_poisson_threshold
#print axioms ThreeStateClosure.closure_C_regular_limit_exists
#print axioms ThreeStateClosure.closure_C_poisson_limit_exists
#print axioms ThreeStateClosure.closure_C_regular_negative_side
#print axioms ThreeStateClosure.closure_C_poisson_negative_side
#print axioms ThreeStateClosure.closure_C_regular_four_nonrecon
#print axioms ThreeStateClosure.closure_C_poisson_four_nonrecon
