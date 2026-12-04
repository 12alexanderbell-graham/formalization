import Readings.directional
import ComparatorChallenges.DirectionalWalk
import ComparatorChallenges.DirectionalBallisticity

/-!
# Closure of family `directional` (O151), part 1: `DirectionalWalk` and `DirectionalBallisticity`

Run 2026-12-03T2228Z. Readings: `Readings.directional` (readers A, B, C). Frozen statements:
`OAI.DirectionalZeroOne.directional_zero_one` and
`OAI.DirectionalTransience.directional_transience_implies_ballisticity`. The corollary
(`VelocityHemisphere`) declares the same names as `DirectionalBallisticity` and is closed in
`Closure2.lean`.

## Links (reader theorem, status, frozen theorem or bridge)

* `ReaderA.reading_ballisticity_unique`, `ReaderB.readingVelocityUnique`,
  `ReaderC.velocity_unique`: (a) closed outright (no frozen theorem needed: two disjoint
  events of probability one under a probability law; the velocity events are measurable,
  proved below). Disclosed (scope 220: "The limiting velocity is unique").
* `ReaderA.reading_zeroone_main`: (c) closed modulo `BridgeA_ZO`, from `directional_zero_one`.
* `ReaderB.readingZeroOne`: (c) modulo `BridgeB_ZO`, from `directional_zero_one`.
* `ReaderC.zeroOne_main`: (c) modulo `BridgeC_ZO` (`closure_C_zeroone`), and modulo the weaker
  `CylC_ZO` (`closure_C_zeroone_cyl`), from `directional_zero_one`.
* `ReaderA.reading_ballisticity_main`, `ReaderA.reading_ballisticity_ballistic`: (c) modulo
  `BridgeA_DT`, from `directional_transience_implies_ballisticity`.
* `ReaderB.readingBallisticityMain`, `ReaderB.readingBallisticityInParticular`: (c) modulo
  `BridgeB_DT`, same frozen theorem.
* `ReaderC.directional_implies_velocity`, `ReaderC.directional_implies_ballistic`: (c) modulo
  `BridgeC_DT`, and modulo the weaker `CylC_DT` (`closure_C_main_cyl`,
  `closure_C_ballistic_cyl`), same frozen theorem.
  The "in particular" (ballistic) readings are derived from the velocity in a few lines
  (`ballistic_of_velocity`); no frozen theorem states them; disclosed (scope 220 title
  "ballisticity", and "convergence of X_n/n to a deterministic velocity with positive
  projection").

## The bridges (named Props, each the one missing fact)

Every reader builds the annealed law differently from the frozen files, which run one
Ionescu-Tulcea chain on the joint state `(environment, site)` with the environment drawn once
from `infinitePi` and kept constant. The rows are transported by `rowZO` (to the frozen
`[0,1]`-valued row subtype) and `rowDT` (to the frozen `NNReal` row subtype), both measurable
(proved below).
* `BridgeA_ZO`, `BridgeA_DT`: reader A's annealed law (the lower integral over `infinitePi μ`
  of the quenched Ionescu-Tulcea trajectory measure from `δ_0`) equals the frozen annealed
  law of the transported row law on every measurable path event.
* `BridgeB_ZO`, `BridgeB_DT`: for every walk in reader B's sense (`IsWalk`: environment law,
  start, one-step conditional expectations given environment and past), the law of the path
  equals the frozen annealed law on every measurable path event.
* `BridgeC_ZO`, `BridgeC_DT`: for every quenched family in reader C's sense (cylinder formula,
  measurable in the environment), reader C's annealed law equals the frozen annealed law on
  every measurable path event.
Reader C's two bridges are PROVED from smaller Props: `bridgeC_ZO_of_cyl : CylC_ZO → BridgeC_ZO`
and `bridgeC_DT_of_cyl : CylC_DT → BridgeC_DT`, using `ext_of_cyl` (proved: two probability
measures on `ℕ → α`, `α` countable with measurable singletons, that agree on the point cylinders
`{X_0 = y_0, …, X_n = y_n}` are equal; the initial-segment cylinders form a π-system generating
the product σ-field) and `annealedC_measure` (reader C's annealed law is the measure
`(envLaw μ).bind (Q 0)`). `CylC_ZO`, `CylC_DT` state only that the frozen annealed law gives the
point cylinder `{X_0 = y_0, …, X_n = y_n}` the mass
`∫ 1{y_0 = 0} ∏_{k<n} ω(y_k, y_{k+1} - y_k) dℙ(ω)` (reader C's `stepProb`). The missing
mathematics is now one computation on Mathlib's side: the finite-dimensional marginals of
`Kernel.trajMeasure` for the frozen joint chain (an induction over `Kernel.partialTraj` with the
environment coordinate kept constant). For readers A and B it is the same computation for
reader A's quenched trajectory measure (plus its measurability in `ω`), and for reader B the
joint law of `(environment, X_0, …, X_n)` from the conditional expectations in `IsWalk`; both
were beyond the time box and are left as `BridgeA_*`, `BridgeB_*`.

Refutation attempts on every bridge and cylinder Prop (all failed; the Props are true):
`d = 0`: the row type is empty (a sum over no steps is not one), so no probability row law
exists and the Props are vacuous there; `d = 1`: the two steps are distinct, and the frozen
transition puts on `x + e` the summed mass of all steps landing there, which is exactly
`stepProb`; non-measurable maps under `Measure.map`: `rowZO`, `rowDT`, the frozen initial and
position maps are measurable (proved); non-measurable events: excluded by hypothesis, and every
event the closures use is proved measurable; `ENNReal.ofReal` of the cylinder product: the
product is nonnegative, no truncation; reader A's `lintegral` of a possibly non-measurable
integrand: the quenched cylinder masses are finite products of coordinate maps of `ω`, so the
integrand is measurable and the lower integral is the integral; reader B's `condExp`: the
history σ-field is below the ambient one (`env`, `X n` measurable by `IsWalk`) and `P` is
finite, so `condExp` is not the junk zero; its a.e. one-step law still determines the joint law
by induction; reader C's cylinder formula holds for every environment, and its family is
measurable in `ω` by hypothesis. Existence of reader B walks and reader C families (needed so
that those readings are not vacuously true) holds by Ionescu-Tulcea but is not proved here.

## Auditor findings on the frozen statements (proved below)
* `annealed_isProb`, `annealedLaw_isProb`: both frozen annealed laws are probability measures
  (no junk `Measure.map` of a non-measurable map, no zero `infinitePi`).
* `measurableSet_escape`, `measurableSet_velocity`: the frozen event sets are measurable, so the
  measures are genuine values, not outer-measure values.
* `strictEllipticity_nonvacuous`, `uniformElliptic_nonvacuous`: the ellipticity hypotheses are
  met (Dirac mass at the uniform row) in every dimension at least one.
* `DirectionalTransience.environmentLaw` is `Measure.infinitePi`, which is the zero measure when
  a factor is not a probability measure; every frozen theorem assumes `IsProbabilityMeasure`.
* `HasVelocity` divides by `n` at `n = 0` (junk value zero), irrelevant along `atTop`.
* Not proved: an instance of `DirectionallyTransient` (true by the strong law of large numbers
  for, e.g., a deterministic uniformly elliptic environment with drift `e_1`, so the
  ballisticity hypothesis is satisfiable; not formalized in the time box).
* The frozen statements say what the scope lines and the printed theorems say (dimension
  bounds, strict versus uniform ellipticity, any nonzero real direction, Euclidean unit sphere
  `dot ℓ ℓ = 1`, deterministic velocity with positive projection, annealed law from the origin
  with the environment drawn once).
-/

namespace DirectionalClosure

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## General helpers -/

lemma prob_one_iff_ae {α : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    {S : Set α} (hS : MeasurableSet S) : m S = 1 ↔ ∀ᵐ x ∂m, x ∈ S := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hS).symm

lemma measurable_coord_fun {d : ℕ} {β : Type*} [MeasurableSpace β] (f : (Fin d → ℤ) → β)
    (n : ℕ) : Measurable (fun X : ℕ → Fin d → ℤ => f (X n)) :=
  (measurable_of_countable f).comp (measurable_pi_apply n)

/-- The escape event `{X_n · ℓ → +∞}` (frozen and readers' forms, up to unfolding). -/
def escSet {d : ℕ} (ℓ : Fin d → ℝ) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n => ∑ i, (X n i : ℝ) * ℓ i) atTop atTop}

/-- The frozen velocity event `{X_n / n → v}`. -/
def velSet {d : ℕ} (v : Fin d → ℝ) : Set (ℕ → Fin d → ℤ) :=
  {X | Tendsto (fun n : ℕ => fun i => (X n i : ℝ) / (n : ℝ)) atTop (𝓝 v)}

/-- The escape event is measurable. -/
lemma measurableSet_escape {d : ℕ} (ℓ : Fin d → ℝ) : MeasurableSet (escSet ℓ) :=
  measurableSet_tendsto atTop
    (fun n => measurable_coord_fun (fun z : Fin d → ℤ => ∑ i, (z i : ℝ) * ℓ i) n)

/-- The frozen velocity event is measurable. -/
lemma measurableSet_velocity {d : ℕ} (v : Fin d → ℝ) : MeasurableSet (velSet v) :=
  measurableSet_tendsto (𝓝 v)
    (fun n => measurable_coord_fun (fun z : Fin d → ℤ => fun i => (z i : ℝ) / (n : ℝ)) n)

/-- From an a.s. velocity with positive projection to the ballistic event. -/
lemma ballistic_of_velocity {d : ℕ} {x : ℕ → Fin d → ℤ} {v ℓ : Fin d → ℝ}
    (hv : Tendsto (fun n : ℕ => fun i => (x n i : ℝ) / (n : ℝ)) atTop (𝓝 v))
    (hpos : 0 < ∑ i, v i * ℓ i) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (∑ i, (x n i : ℝ) * ℓ i) / n := by
  refine ⟨(∑ i, v i * ℓ i) / 2, by positivity, ?_⟩
  have h1 : Tendsto (fun n : ℕ => ∑ i, (x n i : ℝ) / n * ℓ i) atTop (𝓝 (∑ i, v i * ℓ i)) :=
    tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 hv i).mul_const (ℓ i)
  have h2 : Tendsto (fun n : ℕ => (∑ i, (x n i : ℝ) * ℓ i) / n) atTop
      (𝓝 (∑ i, v i * ℓ i)) := by
    refine h1.congr fun n => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact h2.eventually (eventually_ge_nhds (by linarith))

/-! ## Row transport -/

/-- The readers' common row subtype (A, B and C write the same subtype). -/
abbrev RRow (d : ℕ) := {p : Fin d × Bool → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

lemma rrow_le_one {d : ℕ} (p : RRow d) (e : Fin d × Bool) : p.1 e ≤ 1 := by
  have h := Finset.single_le_sum (f := p.1) (fun e _ => p.2.1 e) (Finset.mem_univ e)
  rwa [p.2.2] at h

/-- Readers' row to the frozen zero-one row (entries in `[0,1]`). -/
def rowZO {d : ℕ} (p : RRow d) : OAI.DirectionalZeroOne.Row d :=
  (⟨p.1, fun e => ⟨p.2.1 e, rrow_le_one p e⟩, p.2.2⟩ :
    {q : Fin d × Bool → ℝ // (∀ e, q e ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ e, q e = 1})

lemma measurable_rowZO {d : ℕ} : Measurable (rowZO (d := d)) :=
  measurable_subtype_coe.subtype_mk

/-- Readers' row to the frozen transience row (`NNReal` entries). -/
def rowDT {d : ℕ} (p : RRow d) : OAI.DirectionalTransience.Row d :=
  ⟨fun e => Real.toNNReal (p.1 e), by
    rw [← Real.toNNReal_sum_of_nonneg (fun e _ => p.2.1 e), p.2.2, Real.toNNReal_one]⟩

lemma measurable_rowDT {d : ℕ} : Measurable (rowDT (d := d)) := by
  apply Measurable.subtype_mk
  exact measurable_pi_iff.mpr fun e =>
    measurable_real_toNNReal.comp ((measurable_pi_apply e).comp measurable_subtype_coe)

instance isProb_mapZO {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (rowZO (d := d))) :=
  inferInstance

instance isProb_mapDT {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (rowDT (d := d))) :=
  inferInstance

lemma measurableSet_rrow_pos {d : ℕ} :
    MeasurableSet {p : RRow d | ∀ e, 0 < p.1 e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_lt measurable_const ((measurable_pi_apply e).comp measurable_subtype_coe)

lemma measurableSet_rrow_ge {d : ℕ} (κ : ℝ) :
    MeasurableSet {p : RRow d | ∀ e, κ ≤ p.1 e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le measurable_const ((measurable_pi_apply e).comp measurable_subtype_coe)

lemma measurable_zo_val {d : ℕ} :
    Measurable (fun p : OAI.DirectionalZeroOne.Row d => (p.val : Fin d × Bool → ℝ)) :=
  measurable_subtype_coe

lemma measurableSet_zo_pos {d : ℕ} :
    MeasurableSet {p : OAI.DirectionalZeroOne.Row d | ∀ e, 0 < p.val e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_lt measurable_const ((measurable_pi_apply e).comp measurable_zo_val)

lemma measurableSet_dt_ge {d : ℕ} (κ : ℝ≥0) :
    MeasurableSet {p : OAI.DirectionalTransience.Row d | ∀ e, κ ≤ p.1 e} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e =>
    measurableSet_le measurable_const ((measurable_pi_apply e).comp measurable_subtype_coe)

/-- Strict ellipticity transported. -/
lemma strict_transport {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ]
    (hμ : μ {p : RRow d | ∀ e, 0 < p.1 e} = 1) :
    OAI.DirectionalZeroOne.StrictEllipticity (μ.map (rowZO (d := d))) := by
  unfold OAI.DirectionalZeroOne.StrictEllipticity
  rw [ae_map_iff measurable_rowZO.aemeasurable measurableSet_zo_pos]
  exact (prob_one_iff_ae measurableSet_rrow_pos).1 hμ

/-- Uniform ellipticity transported. -/
lemma uniform_transport {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ]
    (hμ : ∃ κ : ℝ, 0 < κ ∧ μ {p : RRow d | ∀ e, κ ≤ p.1 e} = 1) :
    OAI.DirectionalTransience.UniformElliptic (μ.map (rowDT (d := d))) := by
  obtain ⟨κ, hκ, h⟩ := hμ
  refine ⟨κ.toNNReal, Real.toNNReal_pos.2 hκ, ?_⟩
  rw [ae_map_iff measurable_rowDT.aemeasurable (measurableSet_dt_ge _)]
  filter_upwards [(prob_one_iff_ae (measurableSet_rrow_ge κ)).1 h] with p hp e
  exact Real.toNNReal_le_toNNReal (hp e)

/-! ## Auditor: the frozen annealed laws are probability measures; ellipticity is satisfiable -/

/-- The frozen initial-law and position maps are measurable (so `Measure.map` is not junk). -/
lemma measurable_initialZO {d : ℕ} (x : Fin d → ℤ) :
    Measurable (fun ω : OAI.DirectionalZeroOne.Environment d => (ω, x)) :=
  measurable_id.prodMk measurable_const

lemma measurable_positionsZO {d : ℕ} :
    Measurable (fun z : (ℕ → OAI.DirectionalZeroOne.State d) => fun n => (z n).2) :=
  measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply n)

lemma measurable_initialDT {d : ℕ} :
    Measurable (fun ω : OAI.DirectionalTransience.Environment d => (ω, (0 : Fin d → ℤ))) :=
  measurable_id.prodMk measurable_const

lemma measurable_positionsDT {d : ℕ} :
    Measurable (fun z : (ℕ → OAI.DirectionalTransience.State d) => fun n => (z n).2) :=
  measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply n)

instance annealed_isProb {d : ℕ} (μ : Measure (OAI.DirectionalZeroOne.Row d))
    [IsProbabilityMeasure μ] (x : Fin d → ℤ) :
    IsProbabilityMeasure (OAI.DirectionalZeroOne.annealed μ x) := by
  haveI : IsProbabilityMeasure (OAI.DirectionalZeroOne.initialLaw μ x) := by
    unfold OAI.DirectionalZeroOne.initialLaw OAI.DirectionalZeroOne.environmentLaw
    infer_instance
  unfold OAI.DirectionalZeroOne.annealed; infer_instance

instance annealedLaw_isProb {d : ℕ} (ν : Measure (OAI.DirectionalTransience.Row d))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (OAI.DirectionalTransience.annealedLaw ν) := by
  haveI : IsProbabilityMeasure (OAI.DirectionalTransience.initialLaw ν) := by
    unfold OAI.DirectionalTransience.initialLaw OAI.DirectionalTransience.environmentLaw
    infer_instance
  unfold OAI.DirectionalTransience.annealedLaw; infer_instance

lemma uniform_sum {d : ℕ} (hd : 1 ≤ d) :
    ∑ _e : Fin d × Bool, (1 : ℝ) / (2 * d) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  have : (d : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The uniform row of the frozen zero-one model. -/
noncomputable def uniformZO {d : ℕ} (hd : 1 ≤ d) : OAI.DirectionalZeroOne.Row d :=
  (⟨fun _ => 1 / (2 * d), fun _ => ⟨by positivity, by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith⟩, uniform_sum hd⟩ :
    {q : Fin d × Bool → ℝ // (∀ e, q e ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ e, q e = 1})

theorem strictEllipticity_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    OAI.DirectionalZeroOne.StrictEllipticity (Measure.dirac (uniformZO hd)) := by
  unfold OAI.DirectionalZeroOne.StrictEllipticity
  rw [ae_dirac_iff measurableSet_zo_pos]
  intro e
  show (0 : ℝ) < 1 / (2 * d)
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- The uniform row of the frozen transience model. -/
noncomputable def uniformDT {d : ℕ} (hd : 1 ≤ d) : OAI.DirectionalTransience.Row d :=
  ⟨fun _ => Real.toNNReal (1 / (2 * d)), by
    rw [← Real.toNNReal_sum_of_nonneg (fun e _ => by positivity), uniform_sum hd,
      Real.toNNReal_one]⟩

theorem uniformElliptic_nonvacuous {d : ℕ} (hd : 1 ≤ d) :
    OAI.DirectionalTransience.UniformElliptic (Measure.dirac (uniformDT hd)) := by
  have hpos : (0 : ℝ) < 1 / (2 * d) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  refine ⟨Real.toNNReal (1 / (2 * d)), Real.toNNReal_pos.2 hpos, ?_⟩
  rw [ae_dirac_iff (measurableSet_dt_ge _)]
  intro e
  exact le_rfl

/-! ## Readers' annealed laws: monotone, at most one -/

instance quenchedA_isProb {d : ℕ} (ω : ReaderA.Env d) (x : ReaderA.Site d) :
    IsProbabilityMeasure (ReaderA.quenched ω x) := by
  unfold ReaderA.quenched; infer_instance

instance envLawA_isProb {d : ℕ} (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ReaderA.envLaw μ) := by
  unfold ReaderA.envLaw; infer_instance

instance envLawC_isProb {d : ℕ} (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ReaderC.envLaw μ) := by
  unfold ReaderC.envLaw; infer_instance

lemma annealedA_mono {d : ℕ} (μ : Measure (ReaderA.Row d)) {S T : Set (ℕ → Fin d → ℤ)}
    (h : S ⊆ T) : ReaderA.annealed μ 0 S ≤ ReaderA.annealed μ 0 T :=
  lintegral_mono fun _ => measure_mono h

lemma annealedA_le_one {d : ℕ} (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ]
    (S : Set (ℕ → Fin d → ℤ)) : ReaderA.annealed μ 0 S ≤ 1 := by
  calc ReaderA.annealed μ 0 S ≤ ∫⁻ _, 1 ∂(ReaderA.envLaw μ) := lintegral_mono fun _ => prob_le_one
    _ = 1 := by rw [lintegral_one, measure_univ]

lemma annealedC_mono {d : ℕ} (μ : Measure (ReaderC.Row d)) (Q : ReaderC.Site d →
    ReaderC.Env d → Measure (ReaderC.Path d)) {S T : Set (ℕ → Fin d → ℤ)}
    (h : S ⊆ T) : ReaderC.annealed μ Q 0 S ≤ ReaderC.annealed μ Q 0 T :=
  lintegral_mono fun _ => measure_mono h

lemma annealedC_le_one {d : ℕ} (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d))
    (hQ : ReaderC.IsQuenchedFamily Q) (S : Set (ℕ → Fin d → ℤ)) :
    ReaderC.annealed μ Q 0 S ≤ 1 := by
  calc ReaderC.annealed μ Q 0 S ≤ ∫⁻ _, 1 ∂(ReaderC.envLaw μ) :=
        lintegral_mono fun ω => by
          haveI := ((hQ 0).1 ω).1
          exact prob_le_one
    _ = 1 := by rw [lintegral_one, measure_univ]

/-! ## Uniqueness of the velocity: closed outright (all three readers) -/

theorem closure_A_unique : type_of% @ReaderA.reading_ballisticity_unique := by
  intro d _ ν _ _ v w hv hw
  by_contra hne
  have hmeas : MeasurableSet (ReaderA.eventLLN (d := d) v) :=
    measurableSet_tendsto (𝓝 v)
      (fun n => measurable_coord_fun (fun z => ((n : ℝ)⁻¹ • ReaderA.castE z)) n)
  have hle : ∀ ω, ReaderA.quenched ω 0 (ReaderA.eventLLN v) +
      ReaderA.quenched ω 0 (ReaderA.eventLLN w) ≤ 1 := by
    intro ω
    calc _ ≤ ReaderA.quenched ω 0 (ReaderA.eventLLN v) +
          ReaderA.quenched ω 0 (ReaderA.eventLLN v)ᶜ :=
          add_le_add le_rfl (measure_mono fun X hXw hXv => hne (tendsto_nhds_unique hXv hXw))
      _ = 1 := by rw [measure_add_measure_compl hmeas, measure_univ]
  have h2 : (2 : ℝ≥0∞) ≤ 1 := by
    calc (2 : ℝ≥0∞) = ReaderA.annealed ν 0 (ReaderA.eventLLN v) +
          ReaderA.annealed ν 0 (ReaderA.eventLLN w) := by rw [hv, hw]; norm_num
      _ ≤ ∫⁻ ω, (ReaderA.quenched ω 0 (ReaderA.eventLLN v) +
          ReaderA.quenched ω 0 (ReaderA.eventLLN w)) ∂(ReaderA.envLaw ν) := le_lintegral_add _ _
      _ ≤ ∫⁻ _, 1 ∂(ReaderA.envLaw ν) := lintegral_mono hle
      _ = 1 := by rw [lintegral_one, measure_univ]
  norm_num at h2

theorem closure_B_unique : type_of% @ReaderB.readingVelocityUnique := by
  intro d _ ν _ _ Ξ _ P _ env X hW v w hv hw
  have hm : ∀ u, MeasurableSet (ReaderB.VelEv X u) := fun u =>
    measurableSet_tendsto (𝓝 u) (fun n =>
      (measurable_of_countable (fun z => (n : ℝ)⁻¹ • ReaderB.castvec z)).comp (hW.X_meas n))
  have h1 := (prob_one_iff_ae (hm v)).1 hv
  have h2 := (prob_one_iff_ae (hm w)).1 hw
  obtain ⟨ξ, hξ1, hξ2⟩ := (h1.and h2).exists
  exact tendsto_nhds_unique hξ1 hξ2

theorem closure_C_unique : type_of% @ReaderC.velocity_unique := by
  intro d ν _ Q hQ v w hv hw
  by_contra hne
  have hmeas : MeasurableSet (ReaderC.velocityEvent (d := d) v) :=
    measurableSet_tendsto (𝓝 v)
      (fun n => measurable_coord_fun (fun z : Fin d → ℤ => fun j => (n : ℝ)⁻¹ * (z j : ℝ)) n)
  have hle : ∀ ω, Q 0 ω (ReaderC.velocityEvent v) + Q 0 ω (ReaderC.velocityEvent w) ≤ 1 := by
    intro ω
    haveI := ((hQ 0).1 ω).1
    calc _ ≤ Q 0 ω (ReaderC.velocityEvent v) + Q 0 ω (ReaderC.velocityEvent v)ᶜ :=
          add_le_add le_rfl (measure_mono fun X hXw hXv => hne (tendsto_nhds_unique hXv hXw))
      _ = 1 := by rw [measure_add_measure_compl hmeas, measure_univ]
  have h2 : (2 : ℝ≥0∞) ≤ 1 := by
    calc (2 : ℝ≥0∞) = ReaderC.annealed ν Q 0 (ReaderC.velocityEvent v) +
          ReaderC.annealed ν Q 0 (ReaderC.velocityEvent w) := by rw [hv, hw]; norm_num
      _ ≤ ∫⁻ ω, (Q 0 ω (ReaderC.velocityEvent v) + Q 0 ω (ReaderC.velocityEvent w))
          ∂(ReaderC.envLaw ν) := le_lintegral_add _ _
      _ ≤ ∫⁻ _, 1 ∂(ReaderC.envLaw ν) := lintegral_mono hle
      _ = 1 := by rw [lintegral_one, measure_univ]
  norm_num at h2

/-! ## Bridges (c): the missing law identifications -/

/-- Reader A's annealed law is the frozen zero-one annealed law of the transported row law. -/
def BridgeA_ZO : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] (B : Set (ℕ → Fin d → ℤ)),
    MeasurableSet B →
      ReaderA.annealed μ 0 B = OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0 B

/-- The path law of any reader-B walk is the frozen zero-one annealed law. -/
def BridgeB_ZO : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderB.Row d)) [IsProbabilityMeasure μ] {Ξ : Type}
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (env : Ξ → ReaderB.Env d)
    (X : ℕ → Ξ → ReaderB.Zd d), ReaderB.IsWalk d μ 0 P env X →
    ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      P ((fun ξ n => X n ξ) ⁻¹' B) = OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0 B

/-- Reader C's annealed law (any quenched family) is the frozen zero-one annealed law. -/
def BridgeC_ZO : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d)),
    ReaderC.IsQuenchedFamily Q → ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      ReaderC.annealed μ Q 0 B = OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0 B

/-- Reader A's annealed law is the frozen transience annealed law of the transported row law. -/
def BridgeA_DT : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderA.Row d)) [IsProbabilityMeasure μ] (B : Set (ℕ → Fin d → ℤ)),
    MeasurableSet B →
      ReaderA.annealed μ 0 B = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B

/-- The path law of any reader-B walk is the frozen transience annealed law. -/
def BridgeB_DT : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderB.Row d)) [IsProbabilityMeasure μ] {Ξ : Type}
    [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (env : Ξ → ReaderB.Env d)
    (X : ℕ → Ξ → ReaderB.Zd d), ReaderB.IsWalk d μ 0 P env X →
    ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      P ((fun ξ n => X n ξ) ⁻¹' B) = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B

/-- Reader C's annealed law (any quenched family) is the frozen transience annealed law. -/
def BridgeC_DT : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d)),
    ReaderC.IsQuenchedFamily Q → ∀ B : Set (ℕ → Fin d → ℤ), MeasurableSet B →
      ReaderC.annealed μ Q 0 B = OAI.DirectionalTransience.annealedLaw (μ.map rowDT) B

/-! ## Uniqueness from point cylinders (proved), and reader C's bridges reduced to cylinders -/

/-- Initial-segment cylinders `{p | ∀ k < n, p k = y k}`. -/
def segCyl {α : Type*} (n : ℕ) (y : ℕ → α) : Set (ℕ → α) := {p | ∀ k < n, p k = y k}

def segCyls (α : Type*) : Set (Set (ℕ → α)) := {S | ∃ n y, S = segCyl n y}

lemma segCyl_inter_of_le {α : Type*} {n m : ℕ} {y z : ℕ → α} (hnm : n ≤ m)
    (hne : (segCyl n y ∩ segCyl m z).Nonempty) : segCyl n y ∩ segCyl m z = segCyl m z := by
  obtain ⟨p, hp1, hp2⟩ := hne
  ext q
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro hq
    refine ⟨fun k hk => ?_, hq⟩
    rw [hq k (lt_of_lt_of_le hk hnm), ← hp2 k (lt_of_lt_of_le hk hnm), hp1 k hk]

lemma isPiSystem_segCyls (α : Type*) : IsPiSystem (segCyls α) := by
  rintro _ ⟨n, y, rfl⟩ _ ⟨m, z, rfl⟩ hne
  rcases le_total n m with h | h
  · exact ⟨m, z, segCyl_inter_of_le h hne⟩
  · rw [Set.inter_comm] at hne ⊢
    exact ⟨n, y, segCyl_inter_of_le h hne⟩

lemma measurableSet_segCyl {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (y : ℕ → α) : MeasurableSet (segCyl n y) := by
  have : segCyl n y = ⋂ k, ⋂ (_ : k < n), (fun p : ℕ → α => p k) ⁻¹' {y k} := by
    ext p; simp [segCyl]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurable_pi_apply k (measurableSet_singleton _)

lemma pi_eq_generate_segCyls {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) =
      MeasurableSpace.generateFrom (segCyls α) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    have hm : @Measurable _ _ (MeasurableSpace.generateFrom (segCyls α)) _
        (fun p : ℕ → α => p n) := by
      apply @measurable_to_countable' α (ℕ → α) _ _ (MeasurableSpace.generateFrom (segCyls α))
      intro x
      have : (fun p : ℕ → α => p n) ⁻¹' {x} =
          ⋃ y : Fin n → α, segCyl (n + 1) (fun k => if h : k < n then y ⟨k, h⟩ else x) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, segCyl,
          Set.mem_setOf_eq]
        constructor
        · intro hp
          refine ⟨fun k => p k.1, fun k hk => ?_⟩
          by_cases h : k < n
          · simp [h]
          · have : k = n := by omega
            subst this; simp [hp]
        · rintro ⟨y, hy⟩
          simpa using hy n (Nat.lt_succ_self n)
      rw [this]
      exact MeasurableSet.iUnion fun y => MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
    exact hm.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨n, y, rfl⟩
    exact measurableSet_segCyl n y

/-- Two probability measures on `ℕ → α` with the same point-cylinder values are equal. -/
theorem ext_of_cyl {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (m1 m2 : Measure (ℕ → α)) [IsProbabilityMeasure m1] [IsProbabilityMeasure m2]
    (h : ∀ (n : ℕ) (y : Fin (n + 1) → α),
      m1 {p | ∀ k : Fin (n + 1), p k.1 = y k} = m2 {p | ∀ k : Fin (n + 1), p k.1 = y k}) :
    m1 = m2 := by
  refine ext_of_generate_finite (segCyls α) pi_eq_generate_segCyls
    (isPiSystem_segCyls α) ?_ (by simp)
  rintro _ ⟨n, y, rfl⟩
  cases n with
  | zero =>
    have : segCyl 0 y = Set.univ := by ext p; simp [segCyl]
    rw [this]; simp
  | succ n =>
    have : segCyl (n + 1) y =
        {p | ∀ k : Fin (n + 1), p k.1 = (fun k : Fin (n + 1) => y k.1) k} := by
      ext p
      simp only [segCyl, Set.mem_setOf_eq]
      exact ⟨fun hp k => hp k.1 k.2, fun hp k hk => hp ⟨k, hk⟩⟩
    rw [this]
    exact h n _

/-- Reader C's annealed law is a probability measure (the bind of its quenched family). -/
lemma annealedC_measure {d : ℕ} (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (Q : ReaderC.Site d → ReaderC.Env d → Measure (ReaderC.Path d))
    (hQ : ReaderC.IsQuenchedFamily Q) :
    IsProbabilityMeasure ((ReaderC.envLaw μ).bind (Q 0)) ∧
      ∀ S, MeasurableSet S → (ReaderC.envLaw μ).bind (Q 0) S = ReaderC.annealed μ Q 0 S := by
  have hQm : Measurable (Q 0) := Measure.measurable_of_measurable_coe _ (hQ 0).2
  have hMB : ∀ S, MeasurableSet S → (ReaderC.envLaw μ).bind (Q 0) S = ReaderC.annealed μ Q 0 S :=
    fun S hS => Measure.bind_apply hS hQm.aemeasurable
  refine ⟨⟨?_⟩, hMB⟩
  rw [hMB _ MeasurableSet.univ]
  unfold ReaderC.annealed
  calc ∫⁻ ω, Q 0 ω Set.univ ∂(ReaderC.envLaw μ) = ∫⁻ _, 1 ∂(ReaderC.envLaw μ) :=
        lintegral_congr fun ω => by
          have := ((hQ 0).1 ω).1
          exact measure_univ
    _ = 1 := by rw [lintegral_one, measure_univ]

lemma measurableSet_pcyl {d : ℕ} (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    MeasurableSet {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} := by
  have : {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} =
      ⋂ k : Fin (n + 1), (fun p : ℕ → Fin d → ℤ => p k.1) ⁻¹' {y k} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun k => measurable_pi_apply k.1 (measurableSet_singleton _)

/-- The frozen zero-one annealed law has reader C's cylinder values (the one missing fact
behind `BridgeC_ZO`; `bridgeC_ZO_of_cyl` proves `BridgeC_ZO` from it). -/
def CylC_ZO : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ),
    OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0 {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ)

/-- The frozen transience annealed law has reader C's cylinder values. -/
def CylC_DT : Prop :=
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ),
    OAI.DirectionalTransience.annealedLaw (μ.map rowDT) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ)

theorem bridgeC_ZO_of_cyl (h : CylC_ZO) : BridgeC_ZO := by
  intro d μ _ Q hQ B hB
  obtain ⟨hP, hMB⟩ := annealedC_measure μ Q hQ
  have hEq : (ReaderC.envLaw μ).bind (Q 0) =
      OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0 :=
    ext_of_cyl _ _ fun n y => by
      rw [hMB _ (measurableSet_pcyl n y), h d μ n y]
      unfold ReaderC.annealed
      exact lintegral_congr fun ω => ((hQ 0).1 ω).2 n y
  rw [← hMB B hB, hEq]

theorem bridgeC_DT_of_cyl (h : CylC_DT) : BridgeC_DT := by
  intro d μ _ Q hQ B hB
  obtain ⟨hP, hMB⟩ := annealedC_measure μ Q hQ
  have hEq : (ReaderC.envLaw μ).bind (Q 0) =
      OAI.DirectionalTransience.annealedLaw (μ.map rowDT) :=
    ext_of_cyl _ _ fun n y => by
      rw [hMB _ (measurableSet_pcyl n y), h d μ n y]
      unfold ReaderC.annealed
      exact lintegral_congr fun ω => ((hQ 0).1 ω).2 n y
  rw [← hMB B hB, hEq]

/-! ## Zero-one law: closed modulo the bridges -/

lemma ofLp_ne_zero {d : ℕ} {ℓ : EuclideanSpace ℝ (Fin d)} (hℓ : ℓ ≠ 0) :
    (WithLp.ofLp ℓ : Fin d → ℝ) ≠ 0 := fun h => hℓ (by simpa using congrArg (WithLp.toLp 2) h)

theorem closure_A_zeroone (hBr : BridgeA_ZO) : type_of% @ReaderA.reading_zeroone_main := by
  intro d hd μ _ hμ ℓ hℓ
  have h : ReaderA.annealed μ 0 (ReaderA.eventA ℓ) = OAI.DirectionalZeroOne.annealed
      (μ.map rowZO) 0 (escSet (WithLp.ofLp ℓ)) :=
    hBr d μ _ (measurableSet_escape (WithLp.ofLp ℓ))
  rw [h]
  exact OAI.DirectionalZeroOne.directional_zero_one d hd _ (strict_transport μ hμ) _
    (ofLp_ne_zero hℓ)

theorem closure_B_zeroone (hBr : BridgeB_ZO) : type_of% @ReaderB.readingZeroOne := by
  intro d hd μ _ hμ ℓ hℓ Ξ _ P _ env X hW
  have h : P (ReaderB.A X ℓ) = OAI.DirectionalZeroOne.annealed (μ.map rowZO) 0
      (escSet ℓ) := hBr d μ P env X hW _ (measurableSet_escape ℓ)
  rw [h]
  exact OAI.DirectionalZeroOne.directional_zero_one d hd _ (strict_transport μ hμ) ℓ hℓ

theorem closure_C_zeroone (hBr : BridgeC_ZO) : type_of% @ReaderC.zeroOne_main := by
  intro d hd μ _ hμ Q hQ ℓ hℓ
  have h : ReaderC.annealed μ Q 0 (ReaderC.escape ℓ) = OAI.DirectionalZeroOne.annealed
      (μ.map rowZO) 0 (escSet ℓ) := hBr d μ Q hQ _ (measurableSet_escape ℓ)
  rw [h]
  exact OAI.DirectionalZeroOne.directional_zero_one d hd _ (strict_transport μ hμ) ℓ hℓ

/-! ## Ballisticity: closed modulo the bridges -/

lemma euclid_inner {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v u = ∑ i, v i * u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma euclid_norm_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ = 1 ↔ ∑ i, u i * u i = 1 := by
  rw [← euclid_inner, real_inner_self_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 := norm_nonneg u
    nlinarith

lemma velA_sub {d : ℕ} (v : Fin d → ℝ) :
    velSet v ⊆ ReaderA.eventLLN (WithLp.toLp 2 v) := by
  intro X hX
  have h := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto v).comp hX
  refine h.congr fun n => ?_
  simp only [Function.comp, ReaderA.castE, ← WithLp.toLp_smul]
  congr 1
  funext i
  simp [div_eq_inv_mul]

/-- Reader A: the frozen main theorem through the bridge. -/
lemma frozen_main_A (hBr : BridgeA_DT) {d : ℕ} (hd : 2 ≤ d) (ν : Measure (ReaderA.Row d))
    [IsProbabilityMeasure ν] (hν : ReaderA.UniformlyElliptic ν)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ‖ℓ‖ = 1) (hA : ReaderA.annealed ν 0 (ReaderA.eventA ℓ) = 1) :
    ∃ v : Fin d → ℝ, 0 < ∑ i, v i * ℓ i ∧ ReaderA.annealed ν 0 (velSet v) = 1 := by
  have hdot : OAI.DirectionalTransience.dot (WithLp.ofLp ℓ) (WithLp.ofLp ℓ) = 1 :=
    (euclid_norm_one ℓ).1 hℓ
  have h : ReaderA.annealed ν 0 (ReaderA.eventA ℓ) = OAI.DirectionalTransience.annealedLaw
      (ν.map rowDT) (escSet (WithLp.ofLp ℓ)) :=
    hBr d ν _ (measurableSet_escape (WithLp.ofLp ℓ))
  have htr : OAI.DirectionalTransience.DirectionallyTransient (ν.map rowDT) (WithLp.ofLp ℓ) := by
    rw [h] at hA
    exact (prob_one_iff_ae (measurableSet_escape (WithLp.ofLp ℓ))).1 hA
  obtain ⟨v, hv, hvel⟩ := OAI.DirectionalTransience.directional_transience_implies_ballisticity
    d hd _ inferInstance (uniform_transport ν hν) _ hdot htr
  refine ⟨v, hv, ?_⟩
  rw [hBr d ν _ (measurableSet_velocity v)]
  exact (prob_one_iff_ae (measurableSet_velocity v)).2 hvel

/-- Reader A, main theorem, modulo `BridgeA_DT`. -/
theorem closure_A_main (hBr : BridgeA_DT) : type_of% @ReaderA.reading_ballisticity_main := by
  intro d hd ν _ hν ℓ hℓ hA
  obtain ⟨v, hv, h1⟩ := frozen_main_A hBr hd ν hν ℓ hℓ hA
  refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
  · rw [euclid_inner]; exact hv
  · apply le_antisymm (annealedA_le_one ν _)
    rw [← h1]
    exact annealedA_mono ν (velA_sub v)

/-- Reader A, "in particular" (ballistic), modulo `BridgeA_DT`. -/
theorem closure_A_ballistic (hBr : BridgeA_DT) :
    type_of% @ReaderA.reading_ballisticity_ballistic := by
  intro d hd ν _ hν ℓ hℓ hA
  obtain ⟨v, hv, h1⟩ := frozen_main_A hBr hd ν hν ℓ hℓ hA
  apply le_antisymm (annealedA_le_one ν _)
  rw [← h1]
  exact annealedA_mono ν fun X hX => ballistic_of_velocity hX hv

lemma velB_eq {d : ℕ} {Ξ : Type} (X : ℕ → Ξ → Fin d → ℤ) (v : Fin d → ℝ) :
    ReaderB.VelEv X v = (fun ξ n => X n ξ) ⁻¹' velSet v := by
  ext ξ
  simp only [ReaderB.VelEv, velSet, Set.mem_setOf_eq, Set.mem_preimage]
  have : (fun n : ℕ => (n : ℝ)⁻¹ • ReaderB.castvec (X n ξ)) =
      fun n : ℕ => fun i => (X n ξ i : ℝ) / (n : ℝ) := by
    funext n i
    simp [ReaderB.castvec, div_eq_inv_mul]
  rw [this]

lemma dot_of_sphere {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∑ i, ℓ i ^ 2 = 1) :
    OAI.DirectionalTransience.dot ℓ ℓ = 1 := by
  rw [← hℓ]; exact Finset.sum_congr rfl fun i _ => (sq (ℓ i)).symm

/-- Reader B, main theorem, modulo `BridgeB_DT`. -/
theorem closure_B_main (hBr : BridgeB_DT) : type_of% @ReaderB.readingBallisticityMain := by
  intro d hd ν _ hν ℓ hℓ Ξ _ P _ env X hW htr
  have h : P (ReaderB.A X ℓ) = OAI.DirectionalTransience.annealedLaw (ν.map rowDT)
      (escSet ℓ) := hBr d ν P env X hW _ (measurableSet_escape ℓ)
  have htr' : OAI.DirectionalTransience.DirectionallyTransient (ν.map rowDT) ℓ := by
    rw [h] at htr
    exact (prob_one_iff_ae (measurableSet_escape ℓ)).1 htr
  obtain ⟨v, hv, hvel⟩ := OAI.DirectionalTransience.directional_transience_implies_ballisticity
    d hd _ inferInstance (uniform_transport ν hν) ℓ (dot_of_sphere hℓ) htr'
  refine ⟨v, hv, ?_⟩
  rw [velB_eq, hBr d ν P env X hW _ (measurableSet_velocity v)]
  exact (prob_one_iff_ae (measurableSet_velocity v)).2 hvel

/-- Reader B, "in particular", modulo `BridgeB_DT`. -/
theorem closure_B_ballistic (hBr : BridgeB_DT) :
    type_of% @ReaderB.readingBallisticityInParticular := by
  intro d hd ν _ hν ℓ hℓ Ξ _ P _ env X hW htr
  obtain ⟨v, hv, hvel⟩ :=
    closure_B_main hBr d hd ν hν ℓ hℓ P env X hW htr
  apply le_antisymm prob_le_one
  rw [← hvel]
  apply measure_mono
  intro ξ hξ
  rw [velB_eq] at hξ
  exact ballistic_of_velocity hξ hv

lemma velC_eq {d : ℕ} (v : Fin d → ℝ) : ReaderC.velocityEvent v = velSet v := by
  ext X
  simp only [ReaderC.velocityEvent, velSet, Set.mem_setOf_eq]
  have : (fun n : ℕ => fun j => (n : ℝ)⁻¹ * (X n j : ℝ)) =
      fun n : ℕ => fun i => (X n i : ℝ) / (n : ℝ) := by
    funext n i
    rw [div_eq_inv_mul]
  rw [this]

/-- Reader C, main theorem, modulo `BridgeC_DT`. -/
theorem closure_C_main (hBr : BridgeC_DT) : type_of% @ReaderC.directional_implies_velocity := by
  intro d hd ν _ hν Q hQ ℓ hℓ hA
  have h : ReaderC.annealed ν Q 0 (ReaderC.escape ℓ) = OAI.DirectionalTransience.annealedLaw
      (ν.map rowDT) (escSet ℓ) :=
    hBr d ν Q hQ _ (measurableSet_escape ℓ)
  have htr' : OAI.DirectionalTransience.DirectionallyTransient (ν.map rowDT) ℓ := by
    rw [h] at hA
    exact (prob_one_iff_ae (measurableSet_escape ℓ)).1 hA
  obtain ⟨v, hv, hvel⟩ := OAI.DirectionalTransience.directional_transience_implies_ballisticity
    d hd _ inferInstance (uniform_transport ν hν) ℓ (dot_of_sphere hℓ) htr'
  refine ⟨v, hv, ?_⟩
  rw [velC_eq, hBr d ν Q hQ _ (measurableSet_velocity v)]
  exact (prob_one_iff_ae (measurableSet_velocity v)).2 hvel

/-- Reader C, "in particular", modulo `BridgeC_DT`. -/
theorem closure_C_ballistic (hBr : BridgeC_DT) :
    type_of% @ReaderC.directional_implies_ballistic := by
  intro d hd ν _ hν Q hQ ℓ hℓ hA
  obtain ⟨v, hv, hvel⟩ := closure_C_main hBr d hd ν hν Q hQ ℓ hℓ hA
  apply le_antisymm (annealedC_le_one ν Q hQ _)
  rw [← hvel]
  apply annealedC_mono
  intro X hX
  rw [velC_eq] at hX
  obtain ⟨c, hc, hev⟩ := ballistic_of_velocity hX hv
  refine ⟨c, hc, hev.mono fun n hn => ?_⟩
  simpa only [ReaderC.dot, div_eq_inv_mul] using hn

/-! ## Reader C through the cylinder Props (weaker hypotheses than the bridges) -/

theorem closure_C_zeroone_cyl (h : CylC_ZO) : type_of% @ReaderC.zeroOne_main :=
  closure_C_zeroone (bridgeC_ZO_of_cyl h)

theorem closure_C_main_cyl (h : CylC_DT) : type_of% @ReaderC.directional_implies_velocity :=
  closure_C_main (bridgeC_DT_of_cyl h)

theorem closure_C_ballistic_cyl (h : CylC_DT) :
    type_of% @ReaderC.directional_implies_ballistic :=
  closure_C_ballistic (bridgeC_DT_of_cyl h)

end DirectionalClosure

#print axioms DirectionalClosure.closure_A_unique
#print axioms DirectionalClosure.closure_B_unique
#print axioms DirectionalClosure.closure_C_unique
#print axioms DirectionalClosure.closure_A_zeroone
#print axioms DirectionalClosure.closure_B_zeroone
#print axioms DirectionalClosure.closure_C_zeroone
#print axioms DirectionalClosure.closure_A_main
#print axioms DirectionalClosure.closure_A_ballistic
#print axioms DirectionalClosure.closure_B_main
#print axioms DirectionalClosure.closure_B_ballistic
#print axioms DirectionalClosure.closure_C_main
#print axioms DirectionalClosure.closure_C_ballistic
#print axioms DirectionalClosure.closure_C_zeroone_cyl
#print axioms DirectionalClosure.closure_C_main_cyl
#print axioms DirectionalClosure.closure_C_ballistic_cyl
#print axioms DirectionalClosure.bridgeC_ZO_of_cyl
#print axioms DirectionalClosure.bridgeC_DT_of_cyl
#print axioms DirectionalClosure.ext_of_cyl
#print axioms DirectionalClosure.annealed_isProb
#print axioms DirectionalClosure.annealedLaw_isProb
#print axioms DirectionalClosure.strictEllipticity_nonvacuous
#print axioms DirectionalClosure.uniformElliptic_nonvacuous
