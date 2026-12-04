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
conjunction or an iff that also contains non-reconstruction or monotonicity, so no reading is closed
outright: all are status (c), proved below modulo named Props. The supercritical conjunct of every threshold
reading is closed modulo the model bridge alone (`closure_X_sup_*`).

Named Props, two kinds.
* Bridges (reader model equals frozen model): `BridgeA_reg`, `BridgeA_poi`, `BridgeC_reg`, `BridgeC_poi`,
  and `BridgeB_reg`, `BridgeB_poi`, which are PROVED equivalent to reader A's (`bridge_reg_A_iff_B` via
  `advB_reg_eq`: reader B's regular sum over lists equals reader A's finite sum over tuples, lists of the
  wrong length carrying likelihood zero; `bridge_poi_A_iff_B` via `advGW_eq_advB`). So the open bridge facts
  are four: A regular, A Poisson, C regular, C Poisson. The missing facts: (i) the pushforward identity,
  the reader's ordered likelihood (tuples, lists, or labelled finsets of words) summed over a fibre of the
  forgetful map to the frozen `Multiset` observation equals the frozen `observedLaw` (frozen `iidList` as a
  product over a list of fixed length, then `PMF.map` to multisets, then reindexing tuples of fibres);
  (ii) aggregation, the reader's likelihood is constant on each fibre (fibres are orbits of recursive
  permutations of children), so the posterior is constant on a fibre and the fibre's terms add up to the
  frozen term (Lemma fnd:ordered); (iii) for reader C, the identification of its sum over labelled finsets
  of words with a recursive likelihood. None is in Mathlib; each is a recursion over the reader's
  observation type. Not proved in the time box. All are true (argument above; checked at depth zero, at
  `λ = 0`, `λ = 1`, on the fibre `{s,t}` at `b = 2`, depth one, and on null atoms).
* No frozen statement (scope document 229: non-reconstruction at or below the threshold is outside the
  selection): `SubcritReg`, `SubcritPoi`, `SubcritTCReg`, `SubcritTCPoi` (non-reconstruction for `dλ² ≤ 1`,
  stated on the frozen models), `AntitoneReg`, `AntitonePoi`, `AntitoneTCReg`, `AntitoneTCPoi`
  (Proposition fnd:limit, information degradation, on the frozen models). Refutation attempt beyond the
  edge checks at each definition: a population-dynamics simulation (forty thousand messages, depth forty,
  and depth one hundred sixty at the critical points) of both models showed the advantage nonincreasing in
  every case, decaying to zero below the threshold, decaying slowly at `b = 4`, `2λ = -1` and at `b = 2`,
  `2λ² = 1` (criticality), and settling at a positive value above it; nothing refutes them.

Proved, no Prop needed: reader B's finiteness conjuncts `finiteB_reg`, `finiteB_poi` (reader B's likelihood
is normalised, `likB_mass`, and each atom's term is at most its mass, `termB_le`, so `advE ≤ 3`).

Links (reader theorem: frozen theorem used; Props).
* A `reading_limit_regular`: none (no frozen statement); `BridgeA_reg`, `AntitoneReg`.
* A `reading_limit_poisson`: none; `BridgeA_poi`, `AntitonePoi`.
* A `reading_threshold_regular`: `regular_supercritical`; `BridgeA_reg`, `SubcritReg`.
* A `reading_threshold_poisson`: `poisson_supercritical`; `BridgeA_poi`, `SubcritPoi`.
* A `reading_negative_regular`, `reading_negative_poisson`: the threshold closures plus the proved
  arithmetic `neg_side_rpow`; same Props.
* B `readingRegLimitFinite`, `readingPoiLimitFinite`: none; finiteness proved, `BridgeB_*`, `Antitone*`.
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

/-- Reader B's own finiteness conjunct, regular model (proved below as `finiteB_reg`). -/
def FiniteB_reg : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ lam : ℝ, ReaderB.Admissible lam → ∀ ℓ : ℕ,
    ReaderB.advE (ReaderB.regPMF b) lam ℓ ≠ ⊤

/-- Reader B's finiteness conjunct, Poisson model (proved below as `finiteB_poi`). -/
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

/-! ## Proved: reader B's finiteness conjuncts (normalisation of reader B's likelihood)

For any offspring weight `π ≥ 0` with `∑ ofReal (π n) = 1` and admissible `λ`, the likelihoods of reader B
sum to one over `Obs k` for every root spin (`likB_mass`, by induction: lists split by length, tuples of a
fixed length factor), each atom's term `marg · tv` is at most `marg` (`termB_le`), so `advE ≤ 3 < ⊤`. Both
offspring weights of reader B qualify (`regPMF_mass`, `poiPMF_mass`). -/

theorem tsum_fin_prod {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, ∑' v : Fin n → α, ∏ i, f (v i) = (∑' a, f a) ^ n
  | 0 => by
      rw [tsum_eq_single (fun i => i.elim0) (fun v hv => absurd (Subsingleton.elim v _) hv)]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq, ENNReal.tsum_prod', pow_succ']
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp_rw [ENNReal.tsum_mul_left, tsum_fin_prod f n, ENNReal.tsum_mul_right]

theorem tsum_list_len {α : Type*} (f : α → ℝ≥0∞) (h : ℕ → ℝ≥0∞) :
    ∑' l : List α, h l.length * (l.map f).prod = ∑' n : ℕ, h n * (∑' a, f a) ^ n := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]
  rw [ENNReal.tsum_mul_left, tsum_fin_prod]

theorem ofReal_list_prod {β : Type*} (g : β → ℝ) :
    ∀ l : List β, (∀ x ∈ l, 0 ≤ g x) →
      ENNReal.ofReal (l.map g).prod = (l.map fun x => ENNReal.ofReal (g x)).prod
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        ENNReal.ofReal_mul (h a (by simp)), ofReal_list_prod g l fun x hx => h x (by simp [hx])]

theorem likB_succ (π : ℕ → ℝ) (lam : ℝ) (k : ℕ) (o : List (ReaderB.Obs k)) (s : ReaderB.Spin) :
    ReaderB.lik π lam (k + 1) o s =
      π o.length * (o.map fun c => ∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t).prod := rfl

theorem likB_nonneg (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) (lam : ℝ) (hl : ReaderB.Admissible lam) :
    ∀ (k : ℕ) (o : ReaderB.Obs k) (s : ReaderB.Spin), 0 ≤ ReaderB.lik π lam k o s
  | 0, o, s => by
      simp only [ReaderB.lik]; split_ifs <;> norm_num
  | k + 1, o, s => by
      simp only [ReaderB.lik]
      refine mul_nonneg (hπ _) (List.prod_nonneg fun x hx => ?_)
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg (ReaderB.K_nonneg hl s t) (likB_nonneg π hπ lam hl k c t)

theorem likB_mass (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) (hπ1 : ∑' n, ENNReal.ofReal (π n) = 1)
    (lam : ℝ) (hl : ReaderB.Admissible lam) :
    ∀ (k : ℕ) (s : ReaderB.Spin),
      ∑' o : ReaderB.Obs k, ENNReal.ofReal (ReaderB.lik π lam k o s) = 1
  | 0, s => by
      change ∑' o : Fin 3, ENNReal.ofReal (if o = s then 1 else 0) = 1
      rw [tsum_eq_single s (fun o ho => by simp [ho])]
      simp
  | k + 1, s => by
      have hg : ∀ c : ReaderB.Obs k, 0 ≤ ∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t :=
        fun c => Finset.sum_nonneg fun t _ =>
          mul_nonneg (ReaderB.K_nonneg hl s t) (likB_nonneg π hπ lam hl k c t)
      have hsum : ∑' c : ReaderB.Obs k,
          ENNReal.ofReal (∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t) = 1 := by
        have e1 : ∀ c : ReaderB.Obs k,
            ENNReal.ofReal (∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t) =
              ∑ t, ENNReal.ofReal (ReaderB.K lam s t) * ENNReal.ofReal (ReaderB.lik π lam k c t) :=
          fun c => by
            rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
              mul_nonneg (ReaderB.K_nonneg hl s t) (likB_nonneg π hπ lam hl k c t))]
            exact Finset.sum_congr rfl fun t _ => ENNReal.ofReal_mul (ReaderB.K_nonneg hl s t)
        rw [tsum_congr e1, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        simp_rw [ENNReal.tsum_mul_left, likB_mass π hπ hπ1 lam hl k, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => ReaderB.K_nonneg hl s t),
          ReaderB.K_row_sum, ENNReal.ofReal_one]
      have step : ∀ l : List (ReaderB.Obs k), ENNReal.ofReal (ReaderB.lik π lam (k + 1) l s) =
          ENNReal.ofReal (π l.length) * (l.map fun c =>
            ENNReal.ofReal (∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t)).prod := fun l => by
        rw [likB_succ, ENNReal.ofReal_mul (hπ _), ofReal_list_prod _ l (fun c _ => hg c)]
      change ∑' l : List (ReaderB.Obs k), ENNReal.ofReal (ReaderB.lik π lam (k + 1) l s) = 1
      rw [tsum_congr step]
      refine (tsum_list_len (fun c => ENNReal.ofReal (∑ t, ReaderB.K lam s t * ReaderB.lik π lam k c t))
        (fun n => ENNReal.ofReal (π n))).trans ?_
      simpa only [hsum, one_pow, mul_one] using hπ1

theorem termB_le (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : ReaderB.Obs ℓ)
    (hnn : ∀ s, 0 ≤ ReaderB.lik π lam ℓ o s) :
    ReaderB.marg π lam ℓ o * ReaderB.tv (ReaderB.post π lam ℓ o) (fun _ => 1 / 3) ≤
      ReaderB.marg π lam ℓ o := by
  have hj : ∀ s, 0 ≤ ReaderB.joint π lam ℓ o s := fun s => mul_nonneg (by norm_num) (hnn s)
  have hm0 : 0 ≤ ReaderB.marg π lam ℓ o := Finset.sum_nonneg fun s _ => hj s
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hne : ReaderB.marg π lam ℓ o ≠ 0 := hpos.ne'
    have hpost : ∀ s, ReaderB.post π lam ℓ o s =
        ReaderB.joint π lam ℓ o s / ReaderB.marg π lam ℓ o := fun s => by
      simp only [ReaderB.post, if_neg hne]
    have hsumj : ∑ s, ReaderB.joint π lam ℓ o s = ReaderB.marg π lam ℓ o := rfl
    unfold ReaderB.tv
    simp only [hpost]
    calc ReaderB.marg π lam ℓ o *
          ((1 / 2) * ∑ s, |ReaderB.joint π lam ℓ o s / ReaderB.marg π lam ℓ o - 1 / 3|)
        ≤ ReaderB.marg π lam ℓ o *
          ((1 / 2) * ∑ s, (ReaderB.joint π lam ℓ o s / ReaderB.marg π lam ℓ o + 1 / 3)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s _ => ?_) (by norm_num)) hm0
          have := div_nonneg (hj s) hm0
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      _ = ReaderB.marg π lam ℓ o := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, hsumj, div_self hne]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

theorem advE_le_three (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) (hπ1 : ∑' n, ENNReal.ofReal (π n) = 1)
    (lam : ℝ) (hl : ReaderB.Admissible lam) (ℓ : ℕ) : ReaderB.advE π lam ℓ ≤ 3 := by
  have hnn := likB_nonneg π hπ lam hl ℓ
  calc ReaderB.advE π lam ℓ
      ≤ ∑' o : ReaderB.Obs ℓ, ∑ s, ENNReal.ofReal (ReaderB.lik π lam ℓ o s) := by
        refine ENNReal.tsum_le_tsum fun o => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hnn o s)]
        refine ENNReal.ofReal_le_ofReal ((termB_le π lam ℓ o (hnn o)).trans ?_)
        exact Finset.sum_le_sum fun s _ => by
          have := hnn o s
          show (1 / 3) * ReaderB.lik π lam ℓ o s ≤ ReaderB.lik π lam ℓ o s
          linarith
    _ = ∑ s : ReaderB.Spin, ∑' o : ReaderB.Obs ℓ, ENNReal.ofReal (ReaderB.lik π lam ℓ o s) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = 3 := by simp [likB_mass π hπ hπ1 lam hl ℓ]

theorem regPMF_nonneg (b : ℕ) : ∀ n, 0 ≤ ReaderB.regPMF b n := fun n => by
  unfold ReaderB.regPMF; split_ifs <;> norm_num

theorem regPMF_mass (b : ℕ) : ∑' n, ENNReal.ofReal (ReaderB.regPMF b n) = 1 := by
  rw [tsum_eq_single b (fun n hn => by simp [ReaderB.regPMF, hn])]
  simp [ReaderB.regPMF]

theorem poiPMF_nonneg (d : ℝ) : ∀ n, 0 ≤ ReaderB.poiPMF d n := fun _ =>
  MeasureTheory.measureReal_nonneg

theorem poiPMF_mass (d : ℝ) : ∑' n, ENNReal.ofReal (ReaderB.poiPMF d n) = 1 := by
  have hf : ReaderB.poiPMF d = fun n => Real.exp (-((d.toNNReal : ℝ≥0) : ℝ)) *
      ((d.toNNReal : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ) :=
    funext fun n => ProbabilityTheory.poissonMeasure_real_singleton _ _
  have hs := ProbabilityTheory.hasSum_one_poissonMeasure d.toNNReal
  rw [hf, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq,
    ENNReal.ofReal_one]

theorem finiteB_reg : FiniteB_reg := fun b _ lam hl ℓ =>
  ne_top_of_le_ne_top (by simp) (advE_le_three _ (regPMF_nonneg b) (regPMF_mass b) lam hl ℓ)

theorem finiteB_poi : FiniteB_poi := fun d _ lam hl ℓ =>
  ne_top_of_le_ne_top (by simp) (advE_le_three _ (poiPMF_nonneg d) (poiPMF_mass d) lam hl ℓ)

/-! ## Proved: reader A's and reader B's regular models agree

`ιR` embeds reader A's `b`-tuples into reader B's lists (`List.ofFn`), injectively; reader B's regular
likelihood vanishes off its range (a list of length other than `b` has offspring mass zero, recursively),
and equals reader A's on it. So reader B's `ℝ≥0∞` sum is reader A's finite sum, and `BridgeB_reg` is
equivalent to `BridgeA_reg`. -/

def ιR (b : ℕ) : (k : ℕ) → ReaderA.ObsReg b k → ReaderB.Obs k
  | 0 => fun t => t
  | k + 1 => fun t => List.ofFn fun c : Fin b => ιR b k (t c)

theorem ιR_succ (b k : ℕ) (t : ReaderA.ObsReg b (k + 1)) :
    ιR b (k + 1) t = List.ofFn (fun c : Fin b => ιR b k (t c)) := rfl

theorem ιR_inj (b : ℕ) : ∀ k, Function.Injective (ιR b k)
  | 0 => fun _ _ h => h
  | k + 1 => fun t t' h => by
      have h0 : List.ofFn (fun c : Fin b => ιR b k (t c)) =
          List.ofFn (fun c : Fin b => ιR b k (t' c)) := h
      have h' := List.ofFn_injective h0
      exact funext fun c => ιR_inj b k (congrFun h' c)

theorem likB_ιR (b : ℕ) (lam : ℝ) : ∀ (k : ℕ) (t : ReaderA.ObsReg b k) (s : Fin 3),
    ReaderB.lik (ReaderB.regPMF b) lam k (ιR b k t) s = ReaderA.likReg b lam k t s
  | 0, t, s => rfl
  | k + 1, t, s => by
      rw [ιR_succ, likB_succ]
      simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
        ReaderB.regPMF, ↓reduceIte, one_mul]
      show _ = ∏ c : Fin b, ∑ j, ReaderA.K lam s j * ReaderA.likReg b lam k (t c) j
      refine Finset.prod_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      rw [likB_ιR b lam k (t c) j]
      rfl

theorem range_of_forall (b k : ℕ) (l : List (ReaderB.Obs k)) (hlen : l.length = b)
    (hall : ∀ c ∈ l, c ∈ Set.range (ιR b k)) :
    (show ReaderB.Obs (k + 1) from l) ∈ Set.range (ιR b (k + 1)) := by
  subst hlen
  choose f hf using hall
  refine ⟨fun i => f (l.get i) (by simp), ?_⟩
  have e : ∀ i : Fin l.length, ιR l.length k (f (l.get i) (by simp)) = l.get i := fun i => hf _ _
  exact (congrArg List.ofFn (funext e)).trans (List.ofFn_get l)

theorem likB_reg_support (b : ℕ) (lam : ℝ) : ∀ (k : ℕ) (o : ReaderB.Obs k) (s : Fin 3),
    ReaderB.lik (ReaderB.regPMF b) lam k o s ≠ 0 → o ∈ Set.range (ιR b k)
  | 0, o, _, _ => ⟨o, rfl⟩
  | k + 1, o, s, h => by
      rw [likB_succ (o := o)] at h
      have hlen : (show List (ReaderB.Obs k) from o).length = b := by
        by_contra hne
        apply h
        simp [ReaderB.regPMF, hne]
      have hall : ∀ c ∈ (show List (ReaderB.Obs k) from o), c ∈ Set.range (ιR b k) := by
        intro c hc
        have hprod := right_ne_zero_of_mul h
        have hc0 : ∑ t, ReaderB.K lam s t * ReaderB.lik (ReaderB.regPMF b) lam k c t ≠ 0 := by
          intro h0
          exact hprod (List.prod_eq_zero (List.mem_map.mpr ⟨c, hc, h0⟩))
        obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
        exact likB_reg_support b lam k c t (right_ne_zero_of_mul ht)
      exact range_of_forall b k o hlen hall

theorem advB_reg_eq (b : ℕ) (lam : ℝ) (hl : ReaderB.Admissible lam) :
    ReaderB.adv (ReaderB.regPMF b) lam = ReaderA.advReg b lam := by
  funext ℓ
  unfold ReaderB.adv ReaderB.advE ReaderA.advReg
  have hsupp : Function.support (fun o : ReaderB.Obs ℓ => ENNReal.ofReal
      (ReaderB.marg (ReaderB.regPMF b) lam ℓ o *
        ReaderB.tv (ReaderB.post (ReaderB.regPMF b) lam ℓ o) (fun _ => 1 / 3))) ⊆
      Set.range (ιR b ℓ) := by
    intro o ho
    by_contra hno
    apply ho
    have h0 : ∀ s, ReaderB.lik (ReaderB.regPMF b) lam ℓ o s = 0 := fun s => by
      by_contra hs
      exact hno (likB_reg_support b lam ℓ o s hs)
    have hm : ReaderB.marg (ReaderB.regPMF b) lam ℓ o = 0 := by
      simp [ReaderB.marg, ReaderB.joint, h0]
    simp [hm]
  rw [← (ιR_inj b ℓ).tsum_eq hsupp, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hnn := likB_nonneg _ (regPMF_nonneg b) lam hl ℓ (ιR b ℓ t)
  have hl' : (fun s => ReaderB.lik (ReaderB.regPMF b) lam ℓ (ιR b ℓ t) s) =
      ReaderA.likReg b lam ℓ t := funext fun s => likB_ιR b lam ℓ t s
  rw [ENNReal.toReal_ofReal, ← advTerm_eq lam ℓ _ _ hnn, hl']
  refine mul_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num) (hnn s))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem bridge_reg_A_iff_B : BridgeA_reg ↔ BridgeB_reg := by
  constructor
  · intro hA b hb lam h
    rw [advB_reg_eq b lam ⟨by linarith [h.1], h.2⟩]
    exact hA b hb lam h
  · intro hB b hb lam h
    rw [← advB_reg_eq b lam ⟨by linarith [h.1], h.2⟩]
    exact hB b hb lam h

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

/-- The supercritical conjunct of `reading_threshold_regular`, modulo the bridge only. -/
theorem closure_A_sup_regular (hB : BridgeA_reg) (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) (hc : 1 < (b : ℝ) * lam ^ 2) : ReaderA.Reconstructs (ReaderA.advReg b lam) := by
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB b hb lam h]
  exact OAI.ThreeState.regular_supercritical b hb lam h hc

/-- The supercritical conjunct of `reading_threshold_poisson`, modulo the bridge only. -/
theorem closure_A_sup_poisson (hB : BridgeA_poi) (d : ℝ) (hd : 1 < d) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) (hc : 1 < d * lam ^ 2) : ReaderA.Reconstructs (ReaderA.advGW d lam) := by
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  rw [hB d hd lam h]
  exact OAI.ThreeState.poisson_supercritical d hd lam h hc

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

theorem closure_B_RegLimitFinite (hB : BridgeB_reg) (hA : AntitoneReg) :
    type_of% @ReaderB.readingRegLimitFinite := by
  intro b hb lam hl
  refine ⟨finiteB_reg b hb lam hl, ?_⟩
  obtain ⟨h1, h2⟩ := hl
  have h : OAI.ThreeState.Admissible lam := ⟨by linarith, h2⟩
  unfold ReaderB.LimitExists
  rw [hB b hb lam h]
  exact ⟨hA b hb lam h, limit_of_antitone_nonneg (hA b hb lam h) fun _ => frozen_adv_nonneg _⟩

theorem closure_B_PoiLimitFinite (hB : BridgeB_poi) (hA : AntitonePoi) :
    type_of% @ReaderB.readingPoiLimitFinite := by
  intro d hd lam hl
  refine ⟨finiteB_poi d hd lam hl, ?_⟩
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

/-- The supercritical conjunct of `readingRegThreshold`, modulo `BridgeA_reg` only (via `advB_reg_eq`). -/
theorem closure_B_sup_regular (hB : BridgeA_reg) (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hl : ReaderB.Admissible lam) (hc : (b : ℝ) * lam ^ 2 > 1) :
    ReaderB.Recon (ReaderB.adv (ReaderB.regPMF b) lam) := by
  rw [advB_reg_eq b lam hl]
  exact closure_A_sup_regular hB b hb lam hl.1 hl.2 hc

/-- The supercritical conjunct of `readingPoiThreshold`, modulo `BridgeA_poi` only (via `advGW_eq_advB`). -/
theorem closure_B_sup_poisson (hB : BridgeA_poi) (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hl : ReaderB.Admissible lam) (hc : d * lam ^ 2 > 1) :
    ReaderB.Recon (ReaderB.adv (ReaderB.poiPMF d) lam) := by
  rw [← advGW_eq_advB d lam hl.1 hl.2]
  exact closure_A_sup_poisson hB d hd lam hl.1 hl.2 hc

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

/-- The supercritical conjunct of `regular_threshold`, modulo the bridge only. -/
theorem closure_C_sup_regular (hB : BridgeC_reg) (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) (hc : 1 < (b : ℝ) * lam ^ 2) :
    ReaderC.Recon (ReaderC.advRegular b lam) := by
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  rw [hB b hb lam h]
  exact C_recon_of (OAI.ThreeState.TreeClauses.Tree.regular_reconstructs_above_KS b lam h hc)

/-- The supercritical conjunct of `poisson_threshold`, modulo the bridge only. -/
theorem closure_C_sup_poisson (hB : BridgeC_poi) (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) (hc : 1 < d * lam ^ 2) :
    ReaderC.Recon (ReaderC.advPoisson d lam) := by
  have h : OAI.ThreeState.TreeClauses.Admissible lam := ⟨by linarith [hlam.1], hlam.2⟩
  have hd' : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d (by linarith)
  rw [hB d hd lam h]
  exact C_recon_of (OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS d.toNNReal lam h
    (by rw [hd']; exact hc))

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
#print axioms ThreeStateClosure.finiteB_reg
#print axioms ThreeStateClosure.finiteB_poi
#print axioms ThreeStateClosure.advB_reg_eq
#print axioms ThreeStateClosure.bridge_reg_A_iff_B
#print axioms ThreeStateClosure.closure_A_sup_regular
#print axioms ThreeStateClosure.closure_A_sup_poisson
#print axioms ThreeStateClosure.closure_B_sup_regular
#print axioms ThreeStateClosure.closure_B_sup_poisson
#print axioms ThreeStateClosure.closure_C_sup_regular
#print axioms ThreeStateClosure.closure_C_sup_poisson
