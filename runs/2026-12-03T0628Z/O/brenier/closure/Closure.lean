import Readings.brenier
import ComparatorChallenges.Brenier

/-!
# Closure of family `brenier` (challenge `Brenier`, scope document 374)

Frozen statements: `OAI.Problem358.one_third_stability` and `OAI.Problem358.one_third_exponent_is_sharp`.

## Bridges (all proved below, section `Core`)

* `uniform_isProb`: for `K` compact with nonempty interior, `uniformMeasure K` is a probability measure
  (`0 < volume K < ⊤`, so the normalisation is genuine). The readers' `uniformOn` / `unif` / `unifK` are
  literally the frozen `uniformMeasure` (same term, definitional).
* `ae_mem_of_map` (auditor): an (optimal) map `T` with `T_# ρ = μ`, `μ Yᶜ = 0` lands in `Y` `ρ`-a.e.; hence for
  compact `Y` the optimal maps are bounded a.e.
* `l2_eq_mapL2Dist` (auditor): for two such maps the Bochner integral in the frozen `mapL2Dist` is of an
  integrable function (bounded a.e. by `(2R)²` on a probability space), so `mapL2Dist` is a genuine integral, never
  the junk `0`, and `ENNReal.ofReal (mapL2Dist ρ T S) = (∫⁻ ‖T x - S x‖² dρ)^{1/2}` (the readers' form).
* `infCost_lt_top` (auditor): for probability measures supported in a compact `Y` the infimum inside the frozen
  `wasserstein2` is finite (the product coupling costs at most `(2R)²`), so the `toReal` is not junk, and
  `W2e_eq`: `ENNReal.ofReal (wasserstein2 μ ν) = (⨅ couplings, cost)^{1/2}`.
* `rpow_biInf`: `(⨅ i ∈ s, f i)^p = ⨅ i ∈ s, f i ^ p` for `p > 0` (reader A takes the root inside the infimum).
* `MOpt_of_frozen`: a frozen optimal map (optimal among all couplings) is optimal among maps (the readers' notion).
* `ae_eq_of_MOpt` (auditor): the frozen uniqueness clause (every optimal *plan* is the graph plan) implies that every
  map-optimal map in the readers' sense is `ρ`-a.e. equal to the frozen map (`graphPlan T = graphPlan T₀ ⇒ T =ᵐ T₀`,
  `ae_eq_of_graph_eq`). So the frozen uniqueness is stronger than the readers' a.e. uniqueness, and the readers'
  "for all optimal maps" estimates follow from the frozen "there exist unique optimal maps" ones.
* `cube_eq_Icc`, `cube_compact`, `cube_convex`, `cube_interior`: the frozen cube `{|x i| ≤ 1}` is the readers'
  `[-1,1]^d` and a convex body (so the frozen hypotheses are satisfiable).
* `threeA`, `threeB`, `threeC`: frozen `HasExactlyThreeAtoms` gives each reader's three-atom predicate
  (weights `ℝ≥0`, `ℝ≥0∞`, `ℝ` respectively); `audit_threeAtoms_iff`: for a probability measure supported in the
  container, the frozen predicate is equivalent to reader B's (atoms in the container and total mass one follow).
* Constants: the frozen sharpness takes `constant > 0`; the readers allow `C = 0`; `core_sharp` applies the frozen
  theorem with `C + 1`. The readers' `C : ℝ≥0` is `C'.toNNReal` of the frozen real constant `C' ≥ 0`.

## Links (every reading theorem is closed)

Reader A
* `reading_ot_map_exists_unique` → closed (`closure_A_ot_map_exists_unique`), from `one_third_stability` with
  `first = second = μ` (existence), uniqueness via `ae_eq_of_MOpt`.
* `reading_main_stability` → closed, `one_third_stability` + bridges.
* `reading_main_sharpness` → closed, `one_third_exponent_is_sharp` (constant `C + 1`) + bridges.
* `reading_abstract_holder_uniform` → closed (empty `Y`: no probability measure on it; else main stability).
* `reading_abstract_exponent_optimal` → closed (`K = Y = cube`, a convex body; sharpness).
* `reading_abstract_no_sqrt` → closed (sharpness at exponent `1/2`).
Reader B
* `readingExistsUnique`, `readingStability` → closed, `one_third_stability`.
* `readingSharp`, `readingSquareRootFails` → closed, `one_third_exponent_is_sharp`.
* `readingAbstract` → closed (conjunction of the two above).
Reader C
* `reading_stability` → closed, `one_third_stability`.
* `reading_sharp`, `reading_letrouit_disproof` → closed, `one_third_exponent_is_sharp`.

## Auditor findings on the frozen statement

* Not degenerate: `wasserstein2` of compactly supported probability measures is the honest root of a finite infimum
  (`infCost_lt_top`), `mapL2Dist` of the optimal maps is an honest integral (`l2_eq_mapL2Dist`), `uniformMeasure`
  is a probability measure, and the cube satisfies the stability hypotheses.
* `IsUniqueQuadraticOptimalMap` is stronger than the paper's "unique up to a ρ-null set" (uniqueness among all
  optimal plans, which also gives a.e. uniqueness among maps, `ae_eq_of_MOpt`).
* `one_third_exponent_is_sharp` says the printed sharpness: for every `d ≥ 2`, every exponent `> 1/3` and every
  constant, a pair of distinct three-atom targets on the cube violates the bound, with `W₂ > 0`; the `C = 0` case
  the readers include follows. In particular the square-root estimate fails (`closure_A_no_sqrt`, ...).
* No reading states a claim that no frozen statement covers.
-/

namespace BrenierClosure

open MeasureTheory
open scoped ENNReal NNReal
open OAI.Problem358

section Core

variable {d : ℕ}

/-- Quadratic cost of a map, in the frozen integrand. -/
noncomputable def mcost (ρ : Measure (E d)) (T : E d → E d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x - T x‖ ^ 2) ∂ρ

/-- Optimality among maps (the readers' notion). -/
def MOpt (ρ μ : Measure (E d)) (T : E d → E d) : Prop :=
  Measurable T ∧ ρ.map T = μ ∧
    ∀ S : E d → E d, Measurable S → ρ.map S = μ → mcost ρ T ≤ mcost ρ S

/-- `L²(ρ)` distance in `ℝ≥0∞`. -/
noncomputable def l2 (ρ : Measure (E d)) (T S : E d → E d) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖T x - S x‖ ^ 2) ∂ρ) ^ (1 / 2 : ℝ)

/-- The infimum inside the frozen `wasserstein2`. -/
noncomputable def infCost (μ ν : Measure (E d)) : ℝ≥0∞ :=
  sInf {cost : ℝ≥0∞ | ∃ plan : Measure (E d × E d), IsCoupling μ ν plan ∧ quadraticPlanCost plan = cost}

/-- `W₂` in `ℝ≥0∞`. -/
noncomputable def W2e (μ ν : Measure (E d)) : ℝ≥0∞ :=
  (⨅ π ∈ {π : Measure (E d × E d) | IsCoupling μ ν π}, quadraticPlanCost π) ^ (1 / 2 : ℝ)

theorem infCost_eq_iInf (μ ν : Measure (E d)) :
    infCost μ ν = ⨅ π ∈ {π : Measure (E d × E d) | IsCoupling μ ν π}, quadraticPlanCost π := by
  rw [infCost, ← sInf_image]
  rfl

theorem enorm_sq (x : E d) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem edist_sq (x y : E d) : edist x y ^ 2 = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem w2_nonneg (μ ν : Measure (E d)) : 0 ≤ wasserstein2 μ ν := Real.sqrt_nonneg _

theorem uniform_isProb {K : Set (E d)} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    IsProbabilityMeasure (uniformMeasure K) := by
  have h0 : volume K ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos (volume : Measure (E d)) hint)
      (measure_mono interior_subset)).ne'
  have ht : volume K ≠ ∞ := hK.measure_lt_top.ne
  constructor
  rw [uniformMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

/-- Auditor: a map pushing `ρ` to a measure supported in `Y` lands in `Y` `ρ`-a.e. -/
theorem ae_mem_of_map {ρ μ : Measure (E d)} {T : E d → E d} {Y : Set (E d)} (hT : Measurable T)
    (hmap : ρ.map T = μ) (hY : μ Yᶜ = 0) : ∀ᵐ x ∂ρ, T x ∈ Y := by
  have h : ∀ᵐ y ∂(ρ.map T), y ∈ Y := by rw [hmap]; exact ae_iff.2 hY
  exact ae_of_ae_map hT.aemeasurable h

theorem sq_bound {R : ℝ} {a b : E d} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖a - b‖ ^ 2 ≤ (2 * R) ^ 2 := by
  have h1 := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith

/-- Auditor: the infimum in the frozen `wasserstein2` is finite for probability measures supported in a compact
set, so its `toReal` is not junk. -/
theorem infCost_lt_top {μ ν : Measure (E d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Set (E d)} (hY : IsCompact Y) (hμ : μ Yᶜ = 0) (hν : ν Yᶜ = 0) : infCost μ ν < ∞ := by
  obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall 0
  have hcpl : IsCoupling μ ν (μ.prod ν) := ⟨inferInstance, by simp, by simp⟩
  have h1 : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Y := by
    have : ∀ᵐ y ∂((μ.prod ν).map Prod.fst), y ∈ Y := by rw [hcpl.2.1]; exact ae_iff.2 hμ
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Y := by
    have : ∀ᵐ y ∂((μ.prod ν).map Prod.snd), y ∈ Y := by rw [hcpl.2.2]; exact ae_iff.2 hν
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have hle : quadraticPlanCost (μ.prod ν) ≤ ENNReal.ofReal ((2 * R) ^ 2) := by
    calc quadraticPlanCost (μ.prod ν)
        ≤ ∫⁻ _p, ENNReal.ofReal ((2 * R) ^ 2) ∂(μ.prod ν) := by
          apply lintegral_mono_ae
          filter_upwards [h1, h2] with p hp1 hp2
          exact ENNReal.ofReal_le_ofReal
            (sq_bound (mem_closedBall_zero_iff.mp (hR hp1)) (mem_closedBall_zero_iff.mp (hR hp2)))
      _ = ENNReal.ofReal ((2 * R) ^ 2) := by simp
  have hinf : infCost μ ν ≤ quadraticPlanCost (μ.prod ν) := sInf_le ⟨_, hcpl, rfl⟩
  exact lt_of_le_of_lt (hinf.trans hle) ENNReal.ofReal_lt_top

theorem W2e_eq {μ ν : Measure (E d)} (h : infCost μ ν < ∞) :
    W2e μ ν = ENNReal.ofReal (wasserstein2 μ ν) := by
  rw [W2e, ← infCost_eq_iInf]
  show _ = ENNReal.ofReal (Real.sqrt (infCost μ ν).toReal)
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal h.ne]

theorem rpow_biInf {ι : Type*} (s : Set ι) (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨅ i ∈ s, f i) ^ p = ⨅ i ∈ s, f i ^ p := by
  have he : ∀ x : ℝ≥0∞, ENNReal.orderIsoRpow p hp x = x ^ p := fun x => rfl
  simp only [← he, OrderIso.map_iInf]

theorem graph_meas {T : E d → E d} (hT : Measurable T) : Measurable fun x => (x, T x) := by
  fun_prop

theorem graph_coupling {ρ μ : Measure (E d)} [IsProbabilityMeasure ρ] {T : E d → E d}
    (hT : Measurable T) (hmap : ρ.map T = μ) : IsCoupling ρ μ (graphPlan ρ T) := by
  refine ⟨by unfold graphPlan; infer_instance, ?_, ?_⟩
  · rw [graphPlan, Measure.map_map measurable_fst (graph_meas hT)]
    exact Measure.map_id
  · rw [graphPlan, Measure.map_map measurable_snd (graph_meas hT)]
    exact hmap

theorem graph_cost (ρ : Measure (E d)) {T : E d → E d} (hT : Measurable T) :
    quadraticPlanCost (graphPlan ρ T) = mcost ρ T := by
  have hm : Measurable fun pair : E d × E d => ENNReal.ofReal (‖pair.1 - pair.2‖ ^ 2) := by
    fun_prop
  rw [quadraticPlanCost, graphPlan, lintegral_map hm (graph_meas hT)]
  rfl

theorem ae_eq_of_graph_eq {ρ : Measure (E d)} {T S : E d → E d} (hT : Measurable T)
    (hS : Measurable S) (h : graphPlan ρ T = graphPlan ρ S) : T =ᵐ[ρ] S := by
  have hm : MeasurableSet {p : E d × E d | p.2 = T p.1} :=
    measurableSet_eq_fun measurable_snd (hT.comp measurable_fst)
  have h1 : graphPlan ρ T {p : E d × E d | p.2 = T p.1}ᶜ = 0 := by
    rw [graphPlan, Measure.map_apply (graph_meas hT) hm.compl]
    convert measure_empty (μ := ρ)
    ext x
    simp
  rw [h, graphPlan, Measure.map_apply (graph_meas hS) hm.compl] at h1
  show ∀ᵐ x ∂ρ, T x = S x
  rw [ae_iff]
  refine measure_mono_null ?_ h1
  intro x hx
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff] at hx ⊢
  exact fun h' => hx h'.symm

theorem MOpt_of_frozen {ρ μ : Measure (E d)} [IsProbabilityMeasure ρ] {T : E d → E d}
    (h : IsQuadraticOptimalMap ρ μ T) : MOpt ρ μ T := by
  refine ⟨h.1, h.2.1, fun S hS hSm => ?_⟩
  rw [← graph_cost ρ h.1, ← graph_cost ρ hS]
  exact h.2.2 _ (graph_coupling hS hSm)

/-- Auditor: the frozen uniqueness (among plans) gives a.e. uniqueness among map-optimal maps. -/
theorem ae_eq_of_MOpt {ρ μ : Measure (E d)} [IsProbabilityMeasure ρ] {T₀ T : E d → E d}
    (h0 : IsUniqueQuadraticOptimalMap ρ μ T₀) (h : MOpt ρ μ T) : T =ᵐ[ρ] T₀ := by
  apply ae_eq_of_graph_eq h.1 h0.1.1
  apply h0.2 _ (graph_coupling h.1 h.2.1)
  rw [graph_cost ρ h.1, graph_cost ρ h0.1.1]
  exact h.2.2 T₀ h0.1.1 h0.1.2.1

theorem l2_congr {ρ : Measure (E d)} {T T₀ S S₀ : E d → E d} (hT : T =ᵐ[ρ] T₀) (hS : S =ᵐ[ρ] S₀) :
    l2 ρ T S = l2 ρ T₀ S₀ := by
  unfold l2
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hT, hS] with x h1 h2
  rw [h1, h2]

/-- Auditor: `mapL2Dist` of maps into a compact set is a genuine (integrable) Bochner integral. -/
theorem l2_eq_mapL2Dist {ρ : Measure (E d)} [IsFiniteMeasure ρ] {T S : E d → E d}
    {μ ν : Measure (E d)} {Y : Set (E d)} (hY : IsCompact Y) (hT : Measurable T) (hS : Measurable S)
    (hTm : ρ.map T = μ) (hSm : ρ.map S = ν) (hμ : μ Yᶜ = 0) (hν : ν Yᶜ = 0) :
    l2 ρ T S = ENNReal.ofReal (mapL2Dist ρ T S) := by
  obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall 0
  have h1 := ae_mem_of_map hT hTm hμ
  have h2 := ae_mem_of_map hS hSm hν
  have hint : Integrable (fun x => ‖T x - S x‖ ^ 2) ρ := by
    refine Integrable.mono' (integrable_const ((2 * R) ^ 2)) ?_ ?_
    · exact (by fun_prop : Measurable fun x => ‖T x - S x‖ ^ 2).aestronglyMeasurable
    · filter_upwards [h1, h2] with x hx1 hx2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_bound (mem_closedBall_zero_iff.mp (hR hx1)) (mem_closedBall_zero_iff.mp (hR hx2))
  rw [l2, mapL2Dist, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]

/-- The frozen cube is the readers' `[-1,1]^d`. -/
theorem cube_eq_Icc : cube d = {x : E d | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  ext x
  simp [cube, abs_le]

theorem cube_subset_ball : cube d ⊆ Metric.closedBall (0 : E d) (Real.sqrt d) := by
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := hx i
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
    _ = d := by simp

theorem cube_closed : IsClosed (cube d) := by
  have : cube d = ⋂ i, (fun x : E d => x i) ⁻¹' Set.Icc (-1) 1 := by
    ext x
    simp [cube, abs_le]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

theorem cube_compact : IsCompact (cube d) :=
  Metric.isCompact_of_isClosed_isBounded cube_closed
    (Metric.isBounded_closedBall.subset cube_subset_ball)

theorem cube_interior : (interior (cube d)).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨Metric.ball 0 1, fun x hx => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩⟩
  simp only [cube, Set.mem_setOf_eq]
  intro i
  have h1 := PiLp.norm_apply_le x i
  rw [mem_ball_zero_iff] at hx
  rw [← Real.norm_eq_abs]
  linarith

theorem cube_convex : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab
  simp only [cube, Set.mem_setOf_eq] at hx hy ⊢
  intro i
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  rw [abs_le]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith [mul_nonneg ha (by linarith [h1.1] : (0 : ℝ) ≤ x i + 1),
    mul_nonneg hb (by linarith [h2.1] : (0 : ℝ) ≤ y i + 1),
    mul_nonneg ha (by linarith [h1.2] : (0 : ℝ) ≤ 1 - x i),
    mul_nonneg hb (by linarith [h2.2] : (0 : ℝ) ≤ 1 - y i)]

/-- Core stability (map-optimal form, `ℝ≥0∞` form), from `one_third_stability`. -/
theorem core_stability (hd : 2 ≤ d) (K Y : Set (E d)) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hYc : IsCompact Y) (hYne : Y.Nonempty) :
    ∃ C : ℝ≥0, ∀ μ ν : Measure (E d), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ Yᶜ = 0 → ν Yᶜ = 0 → ∀ T S : E d → E d,
        MOpt (uniformMeasure K) μ T → MOpt (uniformMeasure K) ν S →
          l2 (uniformMeasure K) T S ≤ (C : ℝ≥0∞) * W2e μ ν ^ (1 / 3 : ℝ) := by
  haveI := uniform_isProb hKc hKi
  obtain ⟨C, hC0, hC⟩ := one_third_stability d K Y hd hKc hKv hKi hYc hYne
  refine ⟨C.toNNReal, fun μ ν hμ hν hμY hνY T S hT hS => ?_⟩
  have := hμ
  have := hν
  obtain ⟨T₀, S₀, hT₀, hS₀, hle⟩ := hC μ ν hμ hν hμY hνY
  rw [l2_congr (ae_eq_of_MOpt hT₀ hT) (ae_eq_of_MOpt hS₀ hS),
    l2_eq_mapL2Dist hYc hT₀.1.1 hS₀.1.1 hT₀.1.2.1 hS₀.1.2.1 hμY hνY,
    W2e_eq (infCost_lt_top hYc hμY hνY),
    ENNReal.ofReal_rpow_of_nonneg (w2_nonneg μ ν) (by norm_num)]
  have hc : ((C.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C := rfl
  rw [hc, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal hle

/-- Core existence and a.e. uniqueness of map-optimal maps, from `one_third_stability`. -/
theorem core_exists_unique (hd : 2 ≤ d) (K Y : Set (E d)) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hYc : IsCompact Y) (hYne : Y.Nonempty) (μ : Measure (E d))
    (hμ : IsProbabilityMeasure μ) (hμY : μ Yᶜ = 0) :
    (∃ T, MOpt (uniformMeasure K) μ T) ∧
      ∀ T T', MOpt (uniformMeasure K) μ T → MOpt (uniformMeasure K) μ T' →
        T =ᵐ[uniformMeasure K] T' := by
  haveI := uniform_isProb hKc hKi
  obtain ⟨C, -, hC⟩ := one_third_stability d K Y hd hKc hKv hKi hYc hYne
  obtain ⟨T₀, -, hT₀, -, -⟩ := hC μ μ hμ hμ hμY hμY
  exact ⟨⟨T₀, MOpt_of_frozen hT₀.1⟩,
    fun T T' h h' => (ae_eq_of_MOpt hT₀ h).trans (ae_eq_of_MOpt hT₀ h').symm⟩

/-- Core sharpness (map-optimal form, any `C ≥ 0`), from `one_third_exponent_is_sharp`. -/
theorem core_sharp (hd : 2 ≤ d) (α : ℝ) (hα : 1 / 3 < α) (C : ℝ≥0) :
    ∃ μ ν : Measure (E d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ (cube d)ᶜ = 0 ∧ ν (cube d)ᶜ = 0 ∧
      HasExactlyThreeAtoms μ (cube d) ∧ HasExactlyThreeAtoms ν (cube d) ∧
      (∃ T, MOpt (uniformMeasure (cube d)) μ T) ∧ (∃ S, MOpt (uniformMeasure (cube d)) ν S) ∧
      ∀ T S : E d → E d, MOpt (uniformMeasure (cube d)) μ T → MOpt (uniformMeasure (cube d)) ν S →
        (C : ℝ≥0∞) * W2e μ ν ^ α < l2 (uniformMeasure (cube d)) T S := by
  haveI := uniform_isProb (d := d) cube_compact cube_interior
  obtain ⟨μ, ν, T₀, S₀, hμ, hν, hμY, hνY, h3μ, h3ν, -, hT₀, hS₀, -, hlt⟩ :=
    one_third_exponent_is_sharp d hd α hα ((C : ℝ) + 1) (by positivity)
  refine ⟨μ, ν, hμ, hν, hμY, hνY, h3μ, h3ν, ⟨T₀, MOpt_of_frozen hT₀.1⟩, ⟨S₀, MOpt_of_frozen hS₀.1⟩,
    fun T S hT hS => ?_⟩
  have := hμ
  have := hν
  rw [l2_congr (ae_eq_of_MOpt hT₀ hT) (ae_eq_of_MOpt hS₀ hS),
    l2_eq_mapL2Dist cube_compact hT₀.1.1 hS₀.1.1 hT₀.1.2.1 hS₀.1.2.1 hμY hνY,
    W2e_eq (infCost_lt_top cube_compact hμY hνY),
    ENNReal.ofReal_rpow_of_nonneg (w2_nonneg μ ν) (by linarith)]
  have hpow : 0 ≤ wasserstein2 μ ν ^ α := Real.rpow_nonneg (w2_nonneg μ ν) _
  have hlt' : ((C : ℝ) + 1) * wasserstein2 μ ν ^ α
      < mapL2Dist (uniformMeasure (cube d)) T₀ S₀ := hlt
  have key : (C : ℝ) * wasserstein2 μ ν ^ α < mapL2Dist (uniformMeasure (cube d)) T₀ S₀ :=
    lt_of_le_of_lt (by nlinarith) hlt'
  have hpos : 0 < mapL2Dist (uniformMeasure (cube d)) T₀ S₀ :=
    lt_of_le_of_lt (mul_nonneg C.coe_nonneg hpow) key
  have hc : ((C : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_coe_nnreal).symm
  rw [hc, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 key

theorem weights_ne_top {w : Fin 3 → ℝ≥0∞} (hsum : ∑ i, w i = 1) (i : Fin 3) : w i ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (fun j _ => by simp) (Finset.mem_univ i)).trans hsum.le)

theorem threeA {μ : Measure (E d)} {Y : Set (E d)} (h : HasExactlyThreeAtoms μ Y) :
    ReaderA.HasExactlyThreeAtoms μ := by
  obtain ⟨y, hy, -, w, hw, hsum, hμ⟩ := h
  refine ⟨y, fun i => (w i).toNNReal, hy,
    fun i => ENNReal.toNNReal_pos (hw i).ne' (weights_ne_top hsum i), ?_⟩
  rw [hμ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.coe_toNNReal (weights_ne_top hsum i)]

theorem threeB {μ : Measure (E d)} {Y : Set (E d)} (h : HasExactlyThreeAtoms μ Y) :
    ReaderB.ThreeAtoms μ := by
  obtain ⟨y, hy, -, w, hw, -, hμ⟩ := h
  exact ⟨y, w, hy, hw, hμ⟩

theorem threeC {μ : Measure (E d)} {Y : Set (E d)} (h : HasExactlyThreeAtoms μ Y) :
    ReaderC.IsThreeAtom μ := by
  obtain ⟨y, hy, -, w, hw, hsum, hμ⟩ := h
  refine ⟨y, hy, fun i => (w i).toReal,
    fun i => ENNReal.toReal_pos (hw i).ne' (weights_ne_top hsum i), ?_, ?_⟩
  · show ∑ i, (w i).toReal = 1
    rw [← ENNReal.toReal_sum (fun i _ => weights_ne_top hsum i), hsum, ENNReal.toReal_one]
  · rw [hμ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_toReal (weights_ne_top hsum i)]

/-- Auditor: for a probability measure supported in the container, the frozen `HasExactlyThreeAtoms` is
reader B's three-atom predicate (atoms in the container and unit total mass are automatic). -/
theorem audit_threeAtoms_iff {μ : Measure (E d)} {Y : Set (E d)} [IsProbabilityMeasure μ]
    (hμY : μ Yᶜ = 0) : HasExactlyThreeAtoms μ Y ↔ ReaderB.ThreeAtoms μ := by
  constructor
  · exact threeB
  · rintro ⟨y, w, hy, hw, hμ⟩
    refine ⟨y, hy, fun i => ?_, w, hw, ?_, hμ⟩
    · by_contra hi
      have h1 : w i ≤ μ Yᶜ := by
        rw [hμ, Measure.finsetSum_apply]
        calc w i = w i * Measure.dirac (y i) Yᶜ := by
              rw [Measure.dirac_apply_of_mem (show y i ∈ Yᶜ from hi), mul_one]
          _ = (w i • Measure.dirac (y i)) Yᶜ := by rw [Measure.smul_apply, smul_eq_mul]
          _ ≤ ∑ j, (w j • Measure.dirac (y j)) Yᶜ :=
              Finset.single_le_sum (f := fun j => (w j • Measure.dirac (y j)) Yᶜ)
                (fun j _ => by simp) (Finset.mem_univ i)
      rw [hμY] at h1
      exact (hw i).ne' (le_antisymm h1 (by simp))
    · have h := measure_univ (μ := μ)
      rw [hμ, Measure.finsetSum_apply] at h
      simpa [Measure.smul_apply, smul_eq_mul, measure_univ] using h

end Core

/-! ## Reader A -/

section ReaderAClosure

variable {d : ℕ}

theorem A_cost : (@ReaderA.cost d) = @mcost d := by
  funext ρ T
  unfold ReaderA.cost mcost
  congr 1
  funext x
  exact enorm_sq _

theorem A_opt : (@ReaderA.IsOTMap d) = @MOpt d := by
  funext ρ μ T
  unfold ReaderA.IsOTMap MOpt
  rw [A_cost]

theorem A_L2 : (@ReaderA.L2dist d) = @l2 d := by
  funext ρ T S
  unfold ReaderA.L2dist l2
  congr 2
  funext x
  exact enorm_sq _

theorem A_W2 : (@ReaderA.W2 d) = @W2e d := by
  funext μ ν
  have h : ∀ π : Measure (E d × E d), (∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π) = quadraticPlanCost π := fun π => by
    unfold quadraticPlanCost
    congr 1
    funext p
    exact enorm_sq _
  unfold ReaderA.W2 W2e
  simp only [h]
  rw [rpow_biInf _ _ (by norm_num : (0 : ℝ) < 1 / 2)]
  rfl

theorem A_cube : ReaderA.cube d = cube d := by
  rw [cube_eq_Icc]
  rfl

end ReaderAClosure

theorem closure_A_ot_map_exists_unique : type_of% @ReaderA.reading_ot_map_exists_unique := by
  intro d hd K Y hK hY hYne μ hμ
  rw [A_opt]
  exact core_exists_unique hd K Y hK.1 hK.2.1 hK.2.2 hY hYne μ hμ.1 hμ.2

theorem closure_A_main_stability : type_of% @ReaderA.reading_main_stability := by
  intro d hd K Y hK hY hYne
  obtain ⟨C, hC⟩ := core_stability hd K Y hK.1 hK.2.1 hK.2.2 hY hYne
  refine ⟨C, fun μ ν hμ hν T S hT hS => ?_⟩
  rw [A_opt] at hT hS
  rw [A_L2, A_W2]
  exact hC μ ν hμ.1 hν.1 hμ.2 hν.2 T S hT hS

theorem closure_A_main_sharpness : type_of% @ReaderA.reading_main_sharpness := by
  intro d hd α hα C
  obtain ⟨μ, ν, hμ, hν, hμY, hνY, h3μ, h3ν, hTe, hSe, hlt⟩ := core_sharp hd α hα C
  rw [A_cube, A_opt, A_L2, A_W2]
  exact ⟨μ, ν, ⟨hμ, hμY⟩, ⟨hν, hνY⟩, threeA h3μ, threeA h3ν, hTe, hSe, hlt⟩

theorem closure_A_abstract_holder_uniform : type_of% @ReaderA.reading_abstract_holder_uniform := by
  intro d hd K hK Y hY
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · refine ⟨0, fun μ ν hμ _ => ?_⟩
    exfalso
    haveI := hμ.1
    have h := hμ.2
    rw [Set.compl_empty, measure_univ] at h
    exact one_ne_zero h
  · exact closure_A_main_stability hd K Y hK hY hYne

theorem closure_A_abstract_exponent_optimal : type_of% @ReaderA.reading_abstract_exponent_optimal := by
  intro d hd α hα
  refine ⟨ReaderA.cube d, ReaderA.cube d, ?_, ?_, ?_, ?_⟩
  · rw [A_cube]
    exact ⟨cube_compact, cube_convex, cube_interior⟩
  · rw [A_cube]
    exact cube_compact
  · exact ⟨0, fun i => by simp⟩
  · rintro ⟨C, hC⟩
    obtain ⟨μ, ν, hμ, hν, -, -, ⟨T, hT⟩, ⟨S, hS⟩, hlt⟩ := closure_A_main_sharpness hd α hα C
    exact absurd (hC μ ν hμ hν T S hT hS) (not_le.2 (hlt T S hT hS))

theorem closure_A_abstract_no_sqrt : type_of% @ReaderA.reading_abstract_no_sqrt := by
  rintro d hd ⟨C, hC⟩
  obtain ⟨μ, ν, hμ, hν, h3μ, h3ν, ⟨T, hT⟩, ⟨S, hS⟩, hlt⟩ :=
    closure_A_main_sharpness hd (1 / 2) (by norm_num) C
  exact absurd (hC μ ν hμ hν h3μ h3ν T S hT hS) (not_le.2 (hlt T S hT hS))

/-! ## Reader B (its definitions are the frozen integrands verbatim; the bridges are definitional) -/

theorem B_cube {d : ℕ} : ReaderB.cube d = cube d := by
  rw [cube_eq_Icc]
  rfl

theorem closure_B_existsUnique : type_of% @ReaderB.readingExistsUnique := by
  intro d hd K Y hK hY hYne μ hμ
  exact core_exists_unique hd K Y hK.1 hK.2.1 hK.2.2 hY hYne μ hμ.1 hμ.2

theorem closure_B_stability : type_of% @ReaderB.readingStability := by
  intro d hd K Y hK hY hYne
  obtain ⟨C, hC⟩ := core_stability hd K Y hK.1 hK.2.1 hK.2.2 hY hYne
  exact ⟨C, fun μ hμ ν hν T S hT hS => hC μ ν hμ.1 hν.1 hμ.2 hν.2 T S hT hS⟩

theorem closure_B_sharp : type_of% @ReaderB.readingSharp := by
  intro d hd p hp C
  obtain ⟨μ, ν, hμ, hν, hμY, hνY, h3μ, h3ν, ⟨T, hT⟩, ⟨S, hS⟩, hlt⟩ := core_sharp hd p hp C
  rw [B_cube]
  exact ⟨μ, ⟨hμ, hμY⟩, ν, ⟨hν, hνY⟩, threeB h3μ, threeB h3ν, T, S, hT, hS, hlt T S hT hS⟩

theorem closure_B_squareRootFails : type_of% @ReaderB.readingSquareRootFails := by
  intro d hd C
  exact closure_B_sharp hd (1 / 2) (by norm_num) C

theorem closure_B_abstract : type_of% @ReaderB.readingAbstract := by
  intro d hd
  exact ⟨fun K Y hK hY hYne => closure_B_stability hd K Y hK hY hYne,
    fun p hp C => closure_B_sharp hd p hp C⟩

/-! ## Reader C -/

section ReaderCClosure

variable {d : ℕ}

theorem C_cost : (@ReaderC.cost d) = @mcost d := by
  funext ρ T
  unfold ReaderC.cost mcost
  congr 1
  funext x
  exact edist_sq _ _

theorem C_opt : (@ReaderC.IsOptMap d) = @MOpt d := by
  funext ρ μ T
  unfold ReaderC.IsOptMap ReaderC.IsPushTo MOpt
  rw [C_cost]
  exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun S hS hS' => h3 S ⟨hS, hS'⟩⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun S hS => h3 S hS.1 hS.2⟩⟩

theorem C_L2 : (@ReaderC.L2dist d) = @l2 d := by
  funext ρ T S
  unfold ReaderC.L2dist l2
  congr 2
  funext x
  exact edist_sq _ _

theorem C_W2 : (@ReaderC.W2 d) = @W2e d := by
  funext μ ν
  have h : ∀ π : Measure (E d × E d), (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) = quadraticPlanCost π := fun π => by
    unfold quadraticPlanCost
    congr 1
    funext p
    exact edist_sq _ _
  unfold ReaderC.W2 W2e
  simp only [h]
  rfl

theorem C_cube : ReaderC.cubeSet d = cube d := by
  rw [cube_eq_Icc]
  rfl

end ReaderCClosure

theorem closure_C_stability : type_of% @ReaderC.reading_stability := by
  intro d hd K Y hK hY
  obtain ⟨C, hC⟩ := core_stability hd K Y hK.1 hK.2.1 hK.2.2 hY.1 hY.2
  refine ⟨C, fun μ hμ ν hν T S hT hS => ?_⟩
  rw [C_opt] at hT hS
  rw [C_L2, C_W2]
  exact hC μ ν hμ.1 hν.1 hμ.2 hν.2 T S hT hS

theorem closure_C_sharp : type_of% @ReaderC.reading_sharp := by
  intro d hd β hβ C
  obtain ⟨μ, ν, hμ, hν, hμY, hνY, h3μ, h3ν, ⟨T, hT⟩, ⟨S, hS⟩, hlt⟩ := core_sharp hd β hβ C
  rw [C_cube, C_opt, C_L2, C_W2]
  exact ⟨μ, ν, ⟨hμ, hμY⟩, ⟨hν, hνY⟩, threeC h3μ, threeC h3ν, T, S, hT, hS, hlt T S hT hS⟩

theorem closure_C_letrouit_disproof : type_of% @ReaderC.reading_letrouit_disproof := by
  rintro d hd ⟨C, hC⟩
  obtain ⟨μ, ν, hμ, hν, h3μ, h3ν, T, S, hT, hS, hlt⟩ :=
    closure_C_sharp hd (1 / 2) (by norm_num) C
  exact absurd (hC μ ν hμ hν h3μ h3ν T S hT hS) (not_le.2 hlt)

end BrenierClosure

#print axioms BrenierClosure.closure_A_ot_map_exists_unique
#print axioms BrenierClosure.closure_A_main_stability
#print axioms BrenierClosure.closure_A_main_sharpness
#print axioms BrenierClosure.closure_A_abstract_holder_uniform
#print axioms BrenierClosure.closure_A_abstract_exponent_optimal
#print axioms BrenierClosure.closure_A_abstract_no_sqrt
#print axioms BrenierClosure.closure_B_existsUnique
#print axioms BrenierClosure.closure_B_stability
#print axioms BrenierClosure.closure_B_sharp
#print axioms BrenierClosure.closure_B_squareRootFails
#print axioms BrenierClosure.closure_B_abstract
#print axioms BrenierClosure.closure_C_stability
#print axioms BrenierClosure.closure_C_sharp
#print axioms BrenierClosure.closure_C_letrouit_disproof
#print axioms BrenierClosure.infCost_lt_top
#print axioms BrenierClosure.l2_eq_mapL2Dist
#print axioms BrenierClosure.ae_eq_of_MOpt
#print axioms BrenierClosure.audit_threeAtoms_iff
