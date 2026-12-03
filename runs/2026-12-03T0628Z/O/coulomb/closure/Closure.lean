import Readings.coulomb
import ComparatorChallenges.CoulombCounterexample

/-!
# Closure of the `coulomb` family (target O, run 2026-12-03T0628Z)

Frozen statement: `OAI.Problem356.coulomb_counterexample_and_equal_infima`
(`ComparatorChallenges/CoulombCounterexample.lean`, scope document 373). Every closure below
obtains its witness from that theorem by name; no frozen statement is retyped.

## Bridges (all proved, all equalities / equivalences)

* Cost. `invDistance x y = ⊤ ↔ x = y` (`invDistance_eq_top_iff`) and off the diagonal it is
  `ofReal (1/‖x-y‖)` (`invDistance_of_ne`); hence reader A's `if x = y then ⊤ else ofReal (1/‖x-y‖)`
  pair term (`coulombPairA_eq`), reader A's `rieszPair 1` (`rieszPairA_one_eq`, via
  `Real.rpow_neg_one`), reader B's single `if any coincidence then ⊤ else ofReal (sum of inverses)`
  (`coulombCostB_eq`, via `ENNReal.ofReal_add`), reader C's `pairCost 3 1` with `dist ^ (-1)`
  (`pairCostC_eq`) all equal the frozen `coulombCost` pointwise. All three readers' triple types are
  `E3 × E3 × E3 = E3 × (E3 × E3)`, literally the frozen `Triple` (no reassociation needed).
* Couplings: `ReaderA.IsCoupling`, `· ∈ ReaderB.Couplings`, `ReaderC.IsCoupling` are `Iff.rfl` with
  `IsThreeCoupling`. Kantorovich values: `estarA_eq`, `kantorovichB_eq`, `estarC_eq`.
* Monge: the readers' `Measurable ∧ map = μ` pairs ↔ `Preserves T2 ∧ Preserves T3`
  (`preservingPairA_iff`, `mongePairB_iff`, `presMapC_iff`); costs = `graphCost`
  (`mongeCostA_eq`, `mongeCostB_eq`, `mongeCostC_eq`); Monge infima = `mongeValue`
  (`mongeInfA_eq`, `mongeInfB_eq`, `mongeInfC_eq`, via `iInf_and`).
* Density: `densityMeasure` is the same `volume.withDensity (ofReal ∘ ρ)` for all; regularity
  `ReaderA.IsSmoothDensity ↔ IsSmoothCompactProbabilityDensity` (`smoothDensityA_iff`; the extra
  `Integrable` follows from continuity and compact support), `ReaderB.IsGoodDensity ↔ …`
  (`goodDensityB_iff`; `∫⁻ ofReal ρ = 1 ↔ ∫ ρ = 1`), reader C's structure from/to the frozen predicate
  (`smoothDensityC_of`, `frozenRegularity_of_C`).
* Approach forms: frozen `FiniteMongeApproximation` (real `ε`, `≤ E + ofReal ε`, finite cost) gives
  reader A's sequence of finite-cost pairs with costs `→ E_*` (`seq_of_fma`, using
  `NoMongeOptimizer` for the lower squeeze), reader B's identical ε-form, and reader C's
  `ε : ℝ≥0∞`, strict `< E + ε` form (`eps_lt_of_fma`, also for `ε = ⊤`). Conversely equal infima
  and finiteness give `FiniteMongeApproximation` (`fma_of_eq`).

## Auditor facts about the frozen statement (proved)

* `invDistance` is `+∞` exactly on coincidence (`invDistance_eq_top_iff`); `coulombCost` is continuous
  into `ℝ≥0∞` (`continuous_coulombCost`), so all its lower integrals are genuine.
* `IsSmoothCompactProbabilityDensity` is the printed regularity: `ρ ≥ 0`, `ρ` and `√ρ` both `C^∞`
  (`ContDiff` order `↑(⊤ : ℕ∞)`, smooth, not analytic) with compact support, `∫ ρ = 1`; the Bochner
  integral is genuine and `ρ dx` is a probability measure (`regularity_integrable_prob`), so the
  `IsProbabilityMeasure` conjunct of `HasCoulombCounterexample` is redundant.
* Every preserving pair induces a three-coupling (`graph_isThreeCoupling`), so
  `kantorovichValue ≤ graphCost` and `kantorovichValue ≤ mongeValue` for probability measures
  (`kantorovich_le_graphCost`, `kantorovich_le_mongeValue`): `NoMongeOptimizer`'s `<` is the readers'
  `≠`. `mongeValue = kantorovichValue` is implied by `NoMongeOptimizer ∧ FiniteMongeApproximation`
  (`mongeValue_eq_of`). `FiniteMongeApproximation` also rules out the cheap reading of
  `NoMongeOptimizer` (all preserving pairs of infinite cost): finite-cost pairs exist.
* The frozen statement is existential with no hypotheses, so nothing in it can be vacuous; it matches
  the paper's thm:main + prop:equal-infima for one density, as readers A and B read them.

## Links (reader theorem → status)

Reader A
* `reading_thm_main` → closed (`closure_A_thm_main`).
* `reading_prop_equal_infima` → closed (`closure_A_prop_equal_infima`).
* `reading_abstract_sentence1` → closed (`closure_A_abstract_sentence1`).
* `reading_abstract_sentences12` → closed (`closure_A_abstract_sentences12`).
* `reading_abstract_sentence3` (all `d ≥ 2`, `s > 0`, Riesz) → (c) no frozen statement, DISCLOSED
  (scope 373: "the paper's inverse-power extensions in every dimension are outside this statement");
  its `d = 3, s = 1` instance is closed (`closure_A_abstract_sentence3_d3_s1`).
* `reading_thm_riesz` → (c) no frozen statement, disclosed; `d = 3, s = 1` instance closed
  (`closure_A_thm_riesz_d3_s1`, via `rieszCost 1 = coulombCost`).

Reader B
* `readingMain` → closed (`closure_B_main`).
* `readingEqualInfima` → closed (`closure_B_equal_infima`).
* `readingAbstract1` → closed (`closure_B_abstract1`).
* `readingAbstract2` → closed (`closure_B_abstract2`).
* `readingRiesz` → (c) no frozen statement, disclosed; `d = 3, s = 1` instance closed
  (`closure_B_riesz_d3_s1`).

Reader C
* `reader_main` → closed (`closure_C_main`).
* `reader_equal_infima` → (c) open: reader C states the proposition for EVERY density with the
  thm:main properties (universal), the frozen theorem gives it for its own witness only
  (`closure_C_main_and_infima` proves main + proposition for one density). Missing bridge, stated as
  the named Prop `MongeLeKantorovichSmooth` (Monge infimum ≤ Kantorovich value for every frozen-regular
  density: an equality-of-infima theorem for the Coulomb cost with absolutely continuous marginals,
  absent from Mathlib, which has no multi-marginal transport); the reading is proved modulo it
  (`closure_C_equal_infima_modulo`); the other direction is unconditional from the hypothesis. Not a
  gap we can prove: the universal claim is plausibly true, it is just not in the frozen statement.
* `reader_abstract_1` → closed (`closure_C_abstract_1`).
* `reader_abstract_2` → closed (`closure_C_abstract_2`).
* `reader_riesz` → (c) no frozen statement, disclosed; `d = 3, s = 1` instance closed
  (`closure_C_riesz_d3_s1`).

No undisclosed reading: every reading not covered is a Riesz / every-dimension claim, which scope
document 373 excludes explicitly, or reader C's universal form of the proposition (a reader choice
stronger than the paper's "the probability measure μ of Theorem", which readers A and B read as
the same constructed measure).
-/
open MeasureTheory Filter Topology
open scoped ENNReal

namespace CoulombClosure

section
open OAI.Problem356

/-! ## Auditor facts about the frozen definitions -/

/-- `invDistance` is `+∞` exactly on coincidence. -/
theorem invDistance_eq_top_iff (x y : E3) : invDistance x y = ⊤ ↔ x = y := by
  unfold invDistance
  rw [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero]

/-- Off the diagonal `invDistance` is the genuine `1 / ‖x - y‖`. -/
theorem invDistance_of_ne {x y : E3} (h : x ≠ y) :
    invDistance x y = ENNReal.ofReal (1 / ‖x - y‖) := by
  unfold invDistance
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [one_div, ENNReal.ofReal_inv_of_pos hpos]

theorem invDistance_eq_ite (x y : E3) :
    invDistance x y = if x = y then ⊤ else ENNReal.ofReal (1 / ‖x - y‖) := by
  split_ifs with h
  · exact (invDistance_eq_top_iff x y).2 h
  · exact invDistance_of_ne h

/-- The frozen cost is continuous into `ℝ≥0∞` (hence Borel), so its lower integrals are genuine. -/
theorem continuous_coulombCost : Continuous coulombCost := by
  have hI : ∀ f g : Triple → E3, Continuous f → Continuous g →
      Continuous (fun t => invDistance (f t) (g t)) := by
    intro f g hf hg
    have h0 : Continuous (fun t => ENNReal.ofReal ‖f t - g t‖) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.comp (hf.sub hg))
    unfold invDistance
    first
      | exact continuous_inv.comp h0
      | exact ENNReal.continuous_inv.comp h0
  have h1 : Continuous tripleFst := continuous_fst
  have h2 : Continuous tripleSnd := continuous_fst.comp continuous_snd
  have h3 : Continuous tripleThd := continuous_snd.comp continuous_snd
  exact ((hI _ _ h1 h2).add (hI _ _ h1 h3)).add (hI _ _ h2 h3)

/-- The frozen regularity makes `∫ ρ = 1` a genuine Bochner integral and `ρ dx` a probability
measure (so the `IsProbabilityMeasure` conjunct of `HasCoulombCounterexample` is redundant). -/
theorem regularity_integrable_prob {rho : E3 → ℝ} (h : IsSmoothCompactProbabilityDensity rho) :
    Integrable rho ∧ IsProbabilityMeasure (densityMeasure rho) := by
  obtain ⟨hnn, hsm, hcs, -, -, hint⟩ := h
  have hI : Integrable rho := hsm.continuous.integrable_of_hasCompactSupport hcs
  refine ⟨hI, ⟨?_⟩⟩
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnn), hint, ENNReal.ofReal_one]

/-- In the frozen conclusion, `mongeValue = kantorovichValue` is implied by the other conjuncts
(`NoMongeOptimizer` gives `≥`, `FiniteMongeApproximation` gives `≤`). -/
theorem mongeValue_eq_of {mu : Measure E3} (hno : NoMongeOptimizer mu)
    (hfma : FiniteMongeApproximation mu) : mongeValue mu = kantorovichValue mu := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨T2, T3, h2, h3, -, hle⟩ := hfma ε hε
    calc mongeValue mu ≤ graphCost mu T2 T3 :=
          iInf_le_of_le T2 (iInf_le_of_le T3 (iInf_le_of_le h2 (iInf_le_of_le h3 le_rfl)))
      _ ≤ _ := by simpa using hle
  · exact le_iInf fun T2 => le_iInf fun T3 => le_iInf fun h2 => le_iInf fun h3 =>
      (hno T2 T3 h2 h3).le

/-- Every preserving pair induces a three-coupling (the graph plan `(id, T2, T3)_# mu`). -/
theorem graph_isThreeCoupling {mu : Measure E3} [IsProbabilityMeasure mu] {T2 T3 : E3 → E3}
    (h2 : Preserves mu T2) (h3 : Preserves mu T3) :
    IsThreeCoupling mu (mu.map (fun x => (x, (T2 x, T3 x)))) := by
  have m2 := h2.1
  have m3 := h3.1
  have hm : Measurable (fun x : E3 => ((x, (T2 x, T3 x)) : Triple)) := by fun_prop
  have hf : Measurable tripleFst := measurable_fst
  have hs : Measurable tripleSnd := measurable_fst.comp measurable_snd
  have ht : Measurable tripleThd := measurable_snd.comp measurable_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · first
      | exact isProbabilityMeasure_map hm.aemeasurable
      | exact inferInstance
  · rw [Measure.map_map hf hm]; exact Measure.map_id
  · rw [Measure.map_map hs hm]; exact h2.2
  · rw [Measure.map_map ht hm]; exact h3.2

/-- Hence `kantorovichValue ≤ graphCost` for every preserving pair, and
`kantorovichValue ≤ mongeValue` (so the readers' `≠` and the frozen `<` agree). -/
theorem kantorovich_le_graphCost {mu : Measure E3} [IsProbabilityMeasure mu] {T2 T3 : E3 → E3}
    (h2 : Preserves mu T2) (h3 : Preserves mu T3) : kantorovichValue mu ≤ graphCost mu T2 T3 := by
  have m2 := h2.1
  have m3 := h3.1
  have hm : Measurable (fun x : E3 => ((x, (T2 x, T3 x)) : Triple)) := by fun_prop
  refine iInf_le_of_le _ (iInf_le_of_le (graph_isThreeCoupling h2 h3) (le_of_eq ?_))
  rw [lintegral_map continuous_coulombCost.measurable hm]
  rfl

theorem kantorovich_le_mongeValue (mu : Measure E3) [IsProbabilityMeasure mu] :
    kantorovichValue mu ≤ mongeValue mu :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h2 => le_iInf fun h3 =>
    kantorovich_le_graphCost h2 h3

/-! ## Consequences of `FiniteMongeApproximation` in the readers' forms -/

theorem seq_of_fma {mu : Measure E3} (hno : NoMongeOptimizer mu)
    (hfma : FiniteMongeApproximation mu) :
    ∃ T2 T3 : ℕ → E3 → E3, (∀ n, Preserves mu (T2 n) ∧ Preserves mu (T3 n)) ∧
      (∀ n, graphCost mu (T2 n) (T3 n) < ⊤) ∧
      Tendsto (fun n => graphCost mu (T2 n) (T3 n)) atTop (𝓝 (kantorovichValue mu)) := by
  have := fun n : ℕ => hfma (1 / ((n : ℝ) + 1)) (by positivity)
  choose T2 T3 h2 h3 hfin hle using this
  refine ⟨T2, T3, fun n => ⟨h2 n, h3 n⟩, hfin, ?_⟩
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hup := h0.const_add (kantorovichValue mu)
  rw [add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => (hno _ _ (h2 n) (h3 n)).le) hle

/-- Conversely, equal infima and a finite value give the frozen `FiniteMongeApproximation`. -/
theorem fma_of_eq {mu : Measure E3} (hfin : kantorovichValue mu < ⊤)
    (hmv : mongeValue mu = kantorovichValue mu) : FiniteMongeApproximation mu := by
  intro ε hε
  have hpos : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hlt : mongeValue mu < kantorovichValue mu + ENNReal.ofReal ε := by
    rw [hmv]; exact ENNReal.lt_add_right hfin.ne hpos
  simp only [mongeValue, iInf_lt_iff] at hlt
  obtain ⟨T2, T3, h2, h3, hc⟩ := hlt
  exact ⟨T2, T3, h2, h3, lt_trans hc (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩), hc.le⟩

theorem eps_lt_of_fma {mu : Measure E3} (hfin : kantorovichValue mu < ⊤)
    (hfma : FiniteMongeApproximation mu) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ T2 T3 : E3 → E3, Preserves mu T2 ∧ Preserves mu T3 ∧
      graphCost mu T2 T3 < ⊤ ∧ graphCost mu T2 T3 < kantorovichValue mu + ε := by
  intro ε hε
  by_cases htop : ε = ⊤
  · obtain ⟨T2, T3, h2, h3, hf, -⟩ := hfma 1 one_pos
    exact ⟨T2, T3, h2, h3, hf, by simpa [htop] using hf⟩
  · have hr : 0 < ε.toReal / 2 := half_pos (ENNReal.toReal_pos hε.ne' htop)
    obtain ⟨T2, T3, h2, h3, hf, hle⟩ := hfma _ hr
    have hlt : ENNReal.ofReal (ε.toReal / 2) < ε := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal hr.le htop]
      exact half_lt_self (ENNReal.toReal_pos hε.ne' htop)
    exact ⟨T2, T3, h2, h3, hf, lt_of_le_of_lt hle (ENNReal.add_lt_add_left hfin.ne hlt)⟩

/-! ## Bridges: reader A -/

theorem coulombPairA_eq (x y : E3) : ReaderA.coulombPair x y = invDistance x y := by
  rw [invDistance_eq_ite]; rfl

theorem coulombCostA_eq' (x y z : E3) :
    ReaderA.coulombCost x y z = coulombCost (x, (y, z)) := by
  simp only [ReaderA.coulombCost, coulombPairA_eq, coulombCost, tripleFst, tripleSnd, tripleThd]

theorem coulombCostA_eq (p : Triple) :
    ReaderA.coulombCost p.1 p.2.1 p.2.2 = coulombCost p := by
  simp only [ReaderA.coulombCost, coulombPairA_eq, coulombCost, tripleFst, tripleSnd, tripleThd]

theorem rieszPairA_one_eq (x y : E3) : ReaderA.rieszPair 1 x y = invDistance x y := by
  rw [invDistance_eq_ite, ReaderA.rieszPair, Real.rpow_neg_one, one_div]

theorem rieszCostA_one_eq (p : Triple) :
    ReaderA.rieszCost 1 p.1 p.2.1 p.2.2 = coulombCost p := by
  simp only [ReaderA.rieszCost, rieszPairA_one_eq, coulombCost, tripleFst, tripleSnd, tripleThd]

theorem isCouplingA_iff (mu : Measure E3) (pi : Measure Triple) :
    ReaderA.IsCoupling mu pi ↔ IsThreeCoupling mu pi := Iff.rfl

theorem planCostA_eq (pi : Measure Triple) :
    ReaderA.planCost ReaderA.coulombCost pi = ∫⁻ t, coulombCost t ∂pi := by
  simp only [ReaderA.planCost, coulombCostA_eq]

theorem estarA_eq (mu : Measure E3) : ReaderA.Estar mu = kantorovichValue mu := by
  simp only [ReaderA.Estar, ReaderA.kantorovich, planCostA_eq, kantorovichValue, isCouplingA_iff]

theorem mongeCostA_eq (mu : Measure E3) (T2 T3 : E3 → E3) :
    ReaderA.mongeCost ReaderA.coulombCost mu T2 T3 = graphCost mu T2 T3 := by
  simp only [ReaderA.mongeCost, coulombCostA_eq', graphCost]

theorem preservingPairA_iff (mu : Measure E3) (T2 T3 : E3 → E3) :
    ReaderA.IsPreservingPair mu T2 T3 ↔ Preserves mu T2 ∧ Preserves mu T3 := by
  simp only [ReaderA.IsPreservingPair, Preserves]; tauto

theorem mongeInfA_eq (mu : Measure E3) :
    ReaderA.mongeInf ReaderA.coulombCost mu = mongeValue mu := by
  simp only [ReaderA.mongeInf, mongeValue, mongeCostA_eq, preservingPairA_iff, iInf_and]

theorem smoothDensityA_of {rho : E3 → ℝ} (h : IsSmoothCompactProbabilityDensity rho) :
    ReaderA.IsSmoothDensity rho :=
  ⟨h.1, (regularity_integrable_prob h).1, h.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem smoothDensityA_iff (rho : E3 → ℝ) :
    ReaderA.IsSmoothDensity rho ↔ IsSmoothCompactProbabilityDensity rho :=
  ⟨fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.1⟩,
    smoothDensityA_of⟩

/-! ## Bridges: reader B -/

theorem coulombCostB_eq (p : Triple) : ReaderB.coulombCost p = coulombCost p := by
  obtain ⟨x, y, z⟩ := p
  simp only [ReaderB.coulombCost, coulombCost, tripleFst, tripleSnd, tripleThd]
  split_ifs with h
  · rcases h with h | h | h <;> simp [(invDistance_eq_top_iff _ _).2 h]
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [invDistance_of_ne h1, invDistance_of_ne h2, invDistance_of_ne h3, one_div, one_div,
      one_div, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]

theorem couplingsB_iff (mu : Measure E3) (pi : Measure Triple) :
    pi ∈ ReaderB.Couplings mu ↔ IsThreeCoupling mu pi := Iff.rfl

theorem kantorovichB_eq (mu : Measure E3) :
    ReaderB.Kantorovich ReaderB.coulombCost mu = kantorovichValue mu := by
  simp only [ReaderB.Kantorovich, coulombCostB_eq, kantorovichValue, couplingsB_iff]

theorem mongeCostB_eq (mu : Measure E3) (T2 T3 : E3 → E3) :
    ReaderB.mongeCost ReaderB.coulombCost mu T2 T3 = graphCost mu T2 T3 := by
  simp only [ReaderB.mongeCost, coulombCostB_eq, graphCost]

theorem mongePairB_iff (mu : Measure E3) (T2 T3 : E3 → E3) :
    ReaderB.IsMongePair mu T2 T3 ↔ Preserves mu T2 ∧ Preserves mu T3 := by
  simp only [ReaderB.IsMongePair, Preserves]; tauto

theorem mongeInfB_eq (mu : Measure E3) :
    ReaderB.mongeInf ReaderB.coulombCost mu = mongeValue mu := by
  simp only [ReaderB.mongeInf, mongeValue, mongeCostB_eq, mongePairB_iff, iInf_and]

theorem goodDensityB_of {rho : E3 → ℝ} (h : IsSmoothCompactProbabilityDensity rho) :
    ReaderB.IsGoodDensity rho := by
  have hp := (regularity_integrable_prob h).2
  refine ⟨h.1, ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have := hp.measure_univ
  rwa [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

theorem goodDensityB_iff (rho : E3 → ℝ) :
    ReaderB.IsGoodDensity rho ↔ IsSmoothCompactProbabilityDensity rho := by
  refine ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ?_⟩, goodDensityB_of⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h.1)
    h.2.2.1.continuous.aestronglyMeasurable, h.2.1, ENNReal.toReal_one]

/-! ## Bridges: reader C -/

theorem pairCostC_eq (x y : E3) : ReaderC.pairCost 3 1 x y = invDistance x y := by
  rw [invDistance_eq_ite, ReaderC.pairCost, Real.rpow_neg_one, dist_eq_norm, one_div]

theorem tripleCostC_eq (p : Triple) : ReaderC.tripleCost 3 1 p = coulombCost p := by
  simp only [ReaderC.tripleCost, pairCostC_eq, coulombCost, tripleFst, tripleSnd, tripleThd]

theorem isCouplingC_iff (mu : Measure E3) (pi : Measure Triple) :
    ReaderC.IsCoupling mu pi ↔ IsThreeCoupling mu pi := Iff.rfl

theorem estarC_eq (mu : Measure E3) : ReaderC.Estar 3 1 mu = kantorovichValue mu := by
  simp only [ReaderC.Estar, tripleCostC_eq, kantorovichValue, isCouplingC_iff]

theorem mongeCostC_eq (mu : Measure E3) (T2 T3 : E3 → E3) :
    ReaderC.MongeCost 3 1 mu T2 T3 = graphCost mu T2 T3 := by
  simp only [ReaderC.MongeCost, tripleCostC_eq, graphCost]

theorem presMapC_iff (mu : Measure E3) (T : E3 → E3) :
    ReaderC.IsPresMap mu T ↔ Preserves mu T := Iff.rfl

theorem mongeInfC_eq (mu : Measure E3) : ReaderC.MongeInf 3 1 mu = mongeValue mu := by
  simp only [ReaderC.MongeInf, mongeValue, mongeCostC_eq, presMapC_iff, iInf_and]

/-- The reader-C density structure built from the frozen regularity. -/
def smoothDensityC_of {rho : E3 → ℝ} (h : IsSmoothCompactProbabilityDensity rho) :
    ReaderC.SmoothDensity 3 :=
  ⟨rho, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩

theorem frozenRegularity_of_C (D : ReaderC.SmoothDensity 3) :
    IsSmoothCompactProbabilityDensity D.ρ :=
  ⟨D.nonneg, D.smooth, D.compact, D.sqrt_smooth, D.sqrt_compact, D.mass⟩

theorem muC_eq (D : ReaderC.SmoothDensity 3) : ReaderC.Mu D = densityMeasure D.ρ := rfl

/-! ## Packaged reader predicates from the frozen conjuncts -/

theorem fcpaA_of {mu : Measure E3} (hno : NoMongeOptimizer mu)
    (hfma : FiniteMongeApproximation mu) :
    ReaderA.FiniteCostPairsApproach ReaderA.coulombCost mu (ReaderA.Estar mu) := by
  obtain ⟨T2, T3, hp, hf, ht⟩ := seq_of_fma hno hfma
  refine ⟨T2, T3, fun n => (preservingPairA_iff _ _ _).2 (hp n), ?_, ?_⟩
  · simpa only [mongeCostA_eq] using hf
  · simpa only [mongeCostA_eq, estarA_eq] using ht

theorem nonattB_of {mu : Measure E3} (hfin : kantorovichValue mu < ⊤)
    (hatt : KantorovichAttained mu) (hno : NoMongeOptimizer mu) :
    ReaderB.NonattainmentProps ReaderB.coulombCost mu := by
  obtain ⟨pi, hpi, hpic⟩ := hatt
  refine ⟨by rw [kantorovichB_eq]; exact hfin, ⟨pi, hpi, ?_⟩, ?_⟩
  · rw [kantorovichB_eq]; simpa only [coulombCostB_eq] using hpic
  · intro T2 T3 h
    rw [mongePairB_iff] at h
    rw [kantorovichB_eq, mongeCostB_eq]
    exact hno _ _ h.1 h.2

theorem infimaB_of {mu : Measure E3} (hmv : mongeValue mu = kantorovichValue mu)
    (hfma : FiniteMongeApproximation mu) : ReaderB.InfimaProps ReaderB.coulombCost mu := by
  refine ⟨by rw [mongeInfB_eq, kantorovichB_eq]; exact hmv, fun ε hε => ?_⟩
  obtain ⟨T2, T3, h2, h3, hf, hle⟩ := hfma ε hε
  exact ⟨T2, T3, (mongePairB_iff _ _ _).2 ⟨h2, h3⟩, by rw [mongeCostB_eq]; exact hf,
    by rw [mongeCostB_eq, kantorovichB_eq]; exact hle⟩

theorem mainC_of (D : ReaderC.SmoothDensity 3) (hfin : kantorovichValue (densityMeasure D.ρ) < ⊤)
    (hatt : KantorovichAttained (densityMeasure D.ρ)) (hno : NoMongeOptimizer (densityMeasure D.ρ)) :
    ReaderC.MainProps 3 1 D := by
  obtain ⟨pi, hpi, hpic⟩ := hatt
  refine ⟨?_, ⟨pi, hpi, ?_⟩, ?_⟩
  · rw [muC_eq, estarC_eq]; exact hfin.ne
  · rw [muC_eq, estarC_eq]; simpa only [tripleCostC_eq] using hpic
  · intro T2 T3 h2 h3
    rw [muC_eq, estarC_eq, mongeCostC_eq]
    exact hno _ _ h2 h3

theorem infimaC_of (D : ReaderC.SmoothDensity 3) (hfin : kantorovichValue (densityMeasure D.ρ) < ⊤)
    (hno : NoMongeOptimizer (densityMeasure D.ρ))
    (hmv : mongeValue (densityMeasure D.ρ) = kantorovichValue (densityMeasure D.ρ))
    (hfma : FiniteMongeApproximation (densityMeasure D.ρ)) : ReaderC.InfimaProps 3 1 D := by
  refine ⟨by rw [muC_eq, mongeInfC_eq, estarC_eq]; exact hmv, ?_, ?_⟩
  · intro T2 T3 h2 h3
    rw [muC_eq, estarC_eq, mongeCostC_eq]
    exact hno _ _ h2 h3
  · intro ε hε
    obtain ⟨T2, T3, h2, h3, hf, hlt⟩ := eps_lt_of_fma hfin hfma ε hε
    refine ⟨T2, T3, h2, h3, ?_, ?_⟩
    · rw [muC_eq, mongeCostC_eq]; exact hf
    · rw [muC_eq, mongeCostC_eq, estarC_eq]; exact hlt

/-! ## Closures: reader A -/

theorem closure_A_thm_main : type_of% @ReaderA.reading_thm_main := by
  obtain ⟨rho, ⟨hreg, -, hfin, ⟨pi, hpi, hpic⟩, hno⟩, -, -⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  refine ⟨rho, smoothDensityA_of hreg, ?_, ⟨pi, hpi, ?_⟩, ?_⟩
  · rw [estarA_eq]; exact hfin
  · rw [planCostA_eq, estarA_eq]; exact hpic
  · intro T2 T3 hT
    rw [preservingPairA_iff] at hT
    rw [estarA_eq, mongeCostA_eq]
    exact hno T2 T3 hT.1 hT.2

theorem closure_A_prop_equal_infima : type_of% @ReaderA.reading_prop_equal_infima := by
  obtain ⟨rho, ⟨hreg, -, hfin, ⟨pi, hpi, hpic⟩, hno⟩, hmv, hfma⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  refine ⟨rho, smoothDensityA_of hreg, ?_, ⟨pi, hpi, ?_⟩, ?_, ?_, fcpaA_of hno hfma⟩
  · rw [estarA_eq]; exact hfin
  · rw [planCostA_eq, estarA_eq]; exact hpic
  · intro T2 T3 hT
    rw [preservingPairA_iff] at hT
    rw [estarA_eq, mongeCostA_eq]
    exact hno T2 T3 hT.1 hT.2
  · rw [mongeInfA_eq, estarA_eq]; exact hmv

theorem closure_A_abstract_sentence1 : type_of% @ReaderA.reading_abstract_sentence1 := by
  obtain ⟨rho, hreg, -, hatt, hstrict⟩ := closure_A_thm_main
  exact ⟨rho, hreg, hatt, fun T2 T3 hT => (hstrict T2 T3 hT).ne'⟩

theorem closure_A_abstract_sentences12 : type_of% @ReaderA.reading_abstract_sentences12 := by
  obtain ⟨rho, hreg, -, hatt, hstrict, hmv, T2, T3, hp, -, ht⟩ := closure_A_prop_equal_infima
  exact ⟨rho, hreg, hatt, fun T2 T3 hT => (hstrict T2 T3 hT).ne', hmv, T2, T3, hp, ht⟩

theorem rieszCostA_one_fun : (ReaderA.rieszCost (d := 3) 1) = ReaderA.coulombCost := by
  funext x y z
  simp only [ReaderA.rieszCost, ReaderA.coulombCost, ReaderA.rieszPair, ReaderA.coulombPair,
    Real.rpow_neg_one, one_div]

/-- Partial closure of `thm:riesz` (no frozen statement): its `d = 3`, `s = 1` instance. -/
theorem closure_A_thm_riesz_d3_s1 :
    type_of% (ReaderA.reading_thm_riesz 3 (by norm_num) 1 one_pos) := by
  rw [rieszCostA_one_fun]
  exact closure_A_prop_equal_infima

/-- Partial closure of the abstract's third sentence (no frozen statement): `d = 3`, `s = 1`. -/
theorem closure_A_abstract_sentence3_d3_s1 :
    type_of% (ReaderA.reading_abstract_sentence3 3 (by norm_num) 1 one_pos) := by
  rw [rieszCostA_one_fun]
  obtain ⟨rho, ⟨hnn, hI, hint, hsm, -⟩, hatt, hne, hmv, hseq⟩ := closure_A_abstract_sentences12
  exact ⟨rho, hnn, hI, hint, hsm, hatt, hne, hmv, hseq⟩

/-! ## Closures: reader B -/

theorem closure_B_main : type_of% @ReaderB.readingMain := by
  obtain ⟨rho, ⟨hreg, -, hfin, hatt, hno⟩, -, -⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  exact ⟨rho, goodDensityB_of hreg, nonattB_of hfin hatt hno⟩

theorem closure_B_equal_infima : type_of% @ReaderB.readingEqualInfima := by
  obtain ⟨rho, ⟨hreg, -, hfin, hatt, hno⟩, hmv, hfma⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  exact ⟨rho, goodDensityB_of hreg, nonattB_of hfin hatt hno, infimaB_of hmv hfma⟩

theorem closure_B_abstract1 : type_of% @ReaderB.readingAbstract1 := by
  obtain ⟨rho, hreg, -, hatt, hstrict⟩ := closure_B_main
  exact ⟨rho, hreg, hatt, fun T2 T3 hT => (hstrict T2 T3 hT).ne'⟩

theorem closure_B_abstract2 : type_of% @ReaderB.readingAbstract2 := by
  obtain ⟨rho, hreg, ⟨-, -, hstrict⟩, hinf⟩ := closure_B_equal_infima
  exact ⟨rho, hreg, fun T2 T3 hT => (hstrict T2 T3 hT).ne', hinf⟩

theorem rieszCostB_one_fun : ReaderB.rieszCost 3 1 = ReaderB.coulombCost := by
  funext x
  simp only [ReaderB.rieszCost, ReaderB.coulombCost, Real.rpow_neg_one]

/-- Partial closure of `thm:riesz` (no frozen statement): its `d = 3`, `s = 1` instance. -/
theorem closure_B_riesz_d3_s1 : type_of% (ReaderB.readingRiesz 3 (by norm_num) 1 one_pos) := by
  rw [rieszCostB_one_fun]
  exact closure_B_equal_infima

/-! ## Closures: reader C -/

theorem closure_C_main : type_of% @ReaderC.reader_main := by
  obtain ⟨rho, ⟨hreg, -, hfin, hatt, hno⟩, -, -⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  exact ⟨smoothDensityC_of hreg, mainC_of (smoothDensityC_of hreg) hfin hatt hno⟩

/-- Reader C's main theorem and its proposition for one and the same density (what the frozen
theorem gives; the reading `reader_equal_infima` itself is universal, see below). -/
theorem closure_C_main_and_infima :
    ∃ D : ReaderC.SmoothDensity 3, ReaderC.MainProps 3 1 D ∧ ReaderC.InfimaProps 3 1 D := by
  obtain ⟨rho, ⟨hreg, -, hfin, hatt, hno⟩, hmv, hfma⟩ :=
    OAI.Problem356.coulomb_counterexample_and_equal_infima
  exact ⟨smoothDensityC_of hreg, mainC_of (smoothDensityC_of hreg) hfin hatt hno,
    infimaC_of (smoothDensityC_of hreg) hfin hno hmv hfma⟩

theorem closure_C_abstract_1 : type_of% @ReaderC.reader_abstract_1 := by
  obtain ⟨D, ⟨-, -, hstrict⟩⟩ := closure_C_main
  exact ⟨D, fun T2 T3 h2 h3 => (hstrict T2 T3 h2 h3).ne'⟩

theorem closure_C_abstract_2 : type_of% @ReaderC.reader_abstract_2 := by
  obtain ⟨D, -, hmv, -, heps⟩ := closure_C_main_and_infima
  exact ⟨D, hmv, fun ε hε => by
    obtain ⟨T2, T3, h2, h3, -, hlt⟩ := heps ε hε
    exact ⟨T2, T3, h2, h3, hlt⟩⟩

/-- Partial closure of `thm:riesz` (no frozen statement): its `d = 3`, `s = 1` instance. -/
theorem closure_C_riesz_d3_s1 : type_of% (ReaderC.reader_riesz 3 (by norm_num) 1 one_pos) :=
  closure_C_main_and_infima

/-- The missing fact for reader C's `reader_equal_infima` (universal over densities): the Monge
infimum is at most the Kantorovich value for EVERY frozen-regular density. The frozen theorem
gives it only for its own witness. -/
def MongeLeKantorovichSmooth : Prop :=
  ∀ rho : E3 → ℝ, IsSmoothCompactProbabilityDensity rho →
    mongeValue (densityMeasure rho) ≤ kantorovichValue (densityMeasure rho)

/-- `reader_equal_infima` modulo `MongeLeKantorovichSmooth` (status (c)). -/
theorem closure_C_equal_infima_modulo (hM : MongeLeKantorovichSmooth) :
    type_of% @ReaderC.reader_equal_infima := by
  intro D hD
  obtain ⟨hfin, -, hstrict⟩ := hD
  have hno : NoMongeOptimizer (densityMeasure D.ρ) := fun T2 T3 h2 h3 => by
    have := hstrict T2 T3 h2 h3
    rwa [muC_eq, estarC_eq, mongeCostC_eq] at this
  have hfin' : kantorovichValue (densityMeasure D.ρ) < ⊤ := by
    rw [muC_eq, estarC_eq] at hfin; exact lt_top_iff_ne_top.2 hfin
  have hmv : mongeValue (densityMeasure D.ρ) = kantorovichValue (densityMeasure D.ρ) :=
    le_antisymm (hM _ (frozenRegularity_of_C D))
      (le_iInf fun T2 => le_iInf fun T3 => le_iInf fun h2 => le_iInf fun h3 => (hno T2 T3 h2 h3).le)
  exact infimaC_of D hfin' hno hmv (fma_of_eq hfin' hmv)

end

end CoulombClosure

#print axioms CoulombClosure.invDistance_eq_top_iff
#print axioms CoulombClosure.continuous_coulombCost
#print axioms CoulombClosure.regularity_integrable_prob
#print axioms CoulombClosure.mongeValue_eq_of
#print axioms CoulombClosure.graph_isThreeCoupling
#print axioms CoulombClosure.kantorovich_le_mongeValue
#print axioms CoulombClosure.smoothDensityA_iff
#print axioms CoulombClosure.goodDensityB_iff
#print axioms CoulombClosure.closure_A_thm_main
#print axioms CoulombClosure.closure_A_prop_equal_infima
#print axioms CoulombClosure.closure_A_abstract_sentence1
#print axioms CoulombClosure.closure_A_abstract_sentences12
#print axioms CoulombClosure.closure_A_thm_riesz_d3_s1
#print axioms CoulombClosure.closure_A_abstract_sentence3_d3_s1
#print axioms CoulombClosure.closure_B_main
#print axioms CoulombClosure.closure_B_equal_infima
#print axioms CoulombClosure.closure_B_abstract1
#print axioms CoulombClosure.closure_B_abstract2
#print axioms CoulombClosure.closure_B_riesz_d3_s1
#print axioms CoulombClosure.closure_C_main
#print axioms CoulombClosure.closure_C_main_and_infima
#print axioms CoulombClosure.closure_C_abstract_1
#print axioms CoulombClosure.closure_C_abstract_2
#print axioms CoulombClosure.closure_C_riesz_d3_s1
#print axioms CoulombClosure.closure_C_equal_infima_modulo
