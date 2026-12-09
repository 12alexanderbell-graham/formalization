import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedA
import Readings.DilutedB
import Closure.DJunk
import Closure.DModelB

/-!
# Closure.DModelA: reader A's model data and `F_N` versus the frozen statement

Reader A (`ReaderDA`) states the diluted spin glass theorem for a marginal law `μθ`, a field law
`μh`, a density `α`, integrability in lower-Lebesgue form (`Integrability`) and an existential
coupling (`FactorizationPositivity`, with the identity and the bound almost surely for each `s`).
Its `F_N` integrates `log Z_N` against a product measure with a Poisson coordinate and infinite
i.i.d. sequences of interactions and index tuples, of which only the first `M_N` are used.

* A1 (`integrability_iff`): `Integrability μθ μh ↔ Integrable Bnorm μθ ∧ Integrable |·| μh`.
* A2 (`factorizationPositivity_iff`): `FactorizationPositivity p μθ ↔ ∃ R, R.Positive`
  (reader B's representation).
* A3 (`integrable_logZ_A`, `FN_eq_Fpress`): for `N ≥ 1` and `α ≥ 0`, under integrability,
  `log Z_N` is integrable against reader A's `disorder` and `FN p α μθ μh N = Fpress μθ μh α N`.
  Route: integrate the Poisson coordinate last (`integral_prod`, `integral_poissonMeasure`);
  for fixed `M`, push the infinite products forward by the restriction to `Fin M`
  (`infinitePi_map_restrA`), which gives reader B's `disorderLaw`.
* Packaged: `readerA_data_to_frozen`, `frozen_to_readerA_data` (with the `Tendsto` equivalence
  along `n + 1`).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ## A1: integrability -/

section A1
variable {p : ℕ}

theorem Btheta_eq_norm (θ : ReaderDA.Θ p) : ReaderDA.Bθ θ = ‖θ‖ := (norm_eq_Bnorm θ).symm

theorem measurable_Btheta : Measurable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) := by
  have : (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) = fun θ => ‖θ‖ := funext Btheta_eq_norm
  rw [this]
  exact continuous_norm.measurable

theorem Btheta_nonneg (θ : ReaderDA.Θ p) : 0 ≤ ReaderDA.Bθ θ := by
  rw [Btheta_eq_norm]; exact norm_nonneg _

theorem integrable_iff_lintegral_ofReal_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    Integrable f μ ↔ ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞ :=
  ⟨fun h => (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).1 h.2,
    fun h => ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 h⟩⟩

/-- **A1.** Reader A's lower-Lebesgue integrability is reader B's (Bochner) integrability. -/
theorem integrability_iff (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) :
    ReaderDA.Integrability μθ μh ↔
      Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
        Integrable (fun h : ℝ => |h|) μh := by
  unfold ReaderDA.Integrability
  rw [ENNReal.add_lt_top]
  exact and_congr (integrable_iff_lintegral_ofReal_lt_top measurable_Btheta Btheta_nonneg).symm
    (integrable_iff_lintegral_ofReal_lt_top continuous_abs.measurable abs_nonneg).symm

theorem integrable_norm_of_integrability {μθ : Measure (ReaderDA.Θ p)} {μh : Measure ℝ}
    (h : ReaderDA.Integrability μθ μh) : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ := by
  have h1 := ((integrability_iff μθ μh).1 h).1
  have : (fun θ : ReaderDA.Θ p => ‖θ‖) = fun θ => ReaderDB.Bnorm θ := funext norm_eq_Bnorm
  rw [this]
  exact h1

end A1

/-! ## A2: the factorization -/

section A2
variable {p : ℕ}

/-- **A2.** Reader A's coupling hypothesis is exactly a positive reader-B representation. -/
theorem factorizationPositivity_iff (μθ : Measure (ReaderDA.Θ p)) :
    ReaderDA.FactorizationPositivity p μθ ↔ ∃ R : ReaderDB.Representation p μθ, R.Positive := by
  constructor
  · rintro ⟨Ω, mΩ, P, hP, θ', a, b, f, hθm, ham, hbm, hfm, hlaw, hfi, hfd, hbi, hapos, hid, hbd,
      hmom⟩
    let R : ReaderDB.Representation p μθ :=
      { Ω := Ω, P := P, θ := θ', a := a, b := b, f := f
        θ_meas := hθm, a_meas := ham, b_meas := hbm, f_meas := hfm, law := hlaw
        a_pos := hapos
        factor := ae_all_iff.2 hid
        bound := ae_all_iff.2 hbd
        f_indep := hfi
        f_ident := hfd
        b_indep := hbi }
    exact ⟨R, hmom⟩
  · rintro ⟨R, hR⟩
    exact ⟨R.Ω, R.mΩ, R.P, R.isProb, R.θ, R.a, R.b, R.f, R.θ_meas, R.a_meas, R.b_meas, R.f_meas,
      R.law, R.f_indep, R.f_ident, R.b_indep, R.a_pos,
      fun s => R.factor.mono fun ω h => h s, fun s => R.bound.mono fun ω h => h s, hR⟩

end A2

/-! ## A3: the pressure -/

section A3
variable {p : ℕ}

theorem unifFin_eq (N : ℕ) [NeZero N] : ReaderDA.unifFin N = ReaderDB.unif N := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [ReaderDA.unifFin, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton x),
    PMF.uniformOfFintype_apply]
  simp [ReaderDB.unif, ENNReal.coe_inv (NeZero.ne (N : ℝ≥0))]

instance isProbabilityMeasure_unifFin (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (ReaderDA.unifFin N) := by
  unfold ReaderDA.unifFin; infer_instance

/-- Restriction of a sequence to its first `M` terms. -/
def restrA (M : ℕ) {X : Type*} (x : ℕ → X) : Fin M → X := fun k => x k

theorem measurable_restrA {X : Type*} [MeasurableSpace X] (M : ℕ) :
    Measurable (restrA M (X := X)) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (k : ℕ)

/-- The restriction marginal of an infinite i.i.d. product. -/
theorem infinitePi_map_restrA {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (M : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (restrA M) = Measure.pi fun _ : Fin M => μ := by
  classical
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_restrA M) (MeasurableSet.univ_pi hs)]
  have hpre : restrA M ⁻¹' Set.univ.pi s =
      Set.pi (↑(Finset.range M)) (fun i => if h : i < M then s ⟨i, h⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio, restrA]
    constructor
    · intro h i hi
      rw [dif_pos hi]
      exact h ⟨i, hi⟩
    · intro h k
      have := h k k.isLt
      rwa [dif_pos k.isLt] at this
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_range (fun i => μ (if h : i < M then s ⟨i, h⟩ else Set.univ))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [dif_pos k.isLt]
  · intro i _
    split_ifs
    · exact hs _
    · exact MeasurableSet.univ

/-- The joint restriction map of reader A's disorder (without the Poisson coordinate). -/
def restrDis (M : ℕ) {N : ℕ} :
    (ℕ → ReaderDA.Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ) →
      (Fin M → ReaderDB.Theta p) × (Fin M → Fin p → Fin N) × (Fin N → ℝ) :=
  Prod.map (restrA M) (Prod.map (restrA M) id)

theorem measurable_restrDis (M N : ℕ) : Measurable (restrDis (p := p) M (N := N)) :=
  (measurable_restrA M).prodMap ((measurable_restrA M).prodMap measurable_id)

/-- Reader A's disorder without the Poisson coordinate. -/
noncomputable def disRest (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) (N : ℕ) [NeZero N]
    [IsProbabilityMeasure μθ] :
    Measure ((ℕ → ReaderDA.Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ)) :=
  (Measure.infinitePi fun _ : ℕ => μθ).prod
    ((Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin p => ReaderDA.unifFin N).prod
      (Measure.pi fun _ : Fin N => μh))

instance isProbabilityMeasure_disRest (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) (N : ℕ)
    [NeZero N] [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh] :
    IsProbabilityMeasure (disRest μθ μh N) := by
  unfold disRest; infer_instance

theorem disorder_eq (α : ℝ) (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) (N : ℕ) [NeZero N]
    [IsProbabilityMeasure μθ] :
    ReaderDA.disorder p α μθ μh N = (poissonMeasure (α * N).toNNReal).prod (disRest μθ μh N) :=
  rfl

/-- For fixed `M`, the restriction pushes reader A's disorder forward to reader B's
`disorderLaw N M`. -/
theorem map_restrDis (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) [IsProbabilityMeasure μθ]
    [IsProbabilityMeasure μh] (N M : ℕ) [NeZero N] :
    (disRest μθ μh N).map (restrDis M) = ReaderDB.disorderLaw μθ μh N M := by
  unfold disRest restrDis ReaderDB.disorderLaw
  rw [← Measure.map_prod_map _ _ (measurable_restrA M)
      ((measurable_restrA M).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_restrA M) measurable_id, Measure.map_id,
    infinitePi_map_restrA, infinitePi_map_restrA, unifFin_eq]

theorem Z_eq_Zfun {N : ℕ} (M : ℕ) (θs : ℕ → ReaderDA.Θ p) (idx : ℕ → Fin p → Fin N)
    (h : Fin N → ℝ) :
    ReaderDA.Z M θs idx h = ReaderDB.Zfun N M (restrA M θs) (restrA M idx) h := by
  unfold ReaderDA.Z ReaderDB.Zfun ReaderDA.negH ReaderDB.negH
  simp only [Finset.sum_range]
  rfl

theorem logZ_section_eq {N : ℕ} (M : ℕ) :
    (fun y : (ℕ → ReaderDA.Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ) =>
      Real.log (ReaderDA.Z M y.1 y.2.1 y.2.2)) =
      (fun z : (Fin M → ReaderDB.Theta p) × (Fin M → Fin p → Fin N) × (Fin N → ℝ) =>
        Real.log (ReaderDB.Zfun N M z.1 z.2.1 z.2.2)) ∘ restrDis M := by
  funext y
  simp only [Function.comp, restrDis, Prod.map, id]
  rw [Z_eq_Zfun]

theorem measurable_logZ_section {N : ℕ} (M : ℕ) :
    Measurable (fun y : (ℕ → ReaderDA.Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ) =>
      Real.log (ReaderDA.Z M y.1 y.2.1 y.2.2)) := by
  rw [logZ_section_eq]
  exact measurable_logZ.comp (measurable_restrDis M N)

theorem measurable_logZ_A {N : ℕ} :
    Measurable (fun ω : ℕ × (ℕ → ReaderDA.Θ p) × (ℕ → Fin p → Fin N) × (Fin N → ℝ) =>
      Real.log (ReaderDA.Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) :=
  measurable_from_prod_countable_right fun M => measurable_logZ_section M

/-- Integral of reader B's integrand's norm, bounded. -/
theorem integral_norm_logZ_le {N k : ℕ} [NeZero N] (μθ : Measure (ReaderDB.Theta p)) (μh : Measure ℝ)
    [IsProbabilityMeasure μθ] [IsProbabilityMeasure μh]
    (hθ : Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) μθ)
    (hh : Integrable (fun x : ℝ => |x|) μh) :
    ∫ ω, ‖Real.log (ReaderDB.Zfun N k ω.1 ω.2.1 ω.2.2)‖ ∂(ReaderDB.disorderLaw μθ μh N k) ≤
      ((N : ℝ) * Real.log 2 + N * ∫ x, |x| ∂μh) + k * ∫ θ, ‖θ‖ ∂μθ := by
  have g1 : Integrable (fun θs : Fin k → ReaderDB.Theta p => ∑ j, ‖θs j‖)
      (Measure.pi fun _ => μθ) := integrable_sum_eval μθ hθ
  have g2 : Integrable (fun h : Fin N → ℝ => ∑ i, |h i|) (Measure.pi fun _ => μh) :=
    integrable_sum_eval μh hh
  unfold ReaderDB.disorderLaw
  rw [← unifFin_eq]
  set ν := Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin p => ReaderDA.unifFin N
  have G1 : Integrable (fun ω : (Fin k → ReaderDB.Theta p) ×
      ((Fin k → Fin p → Fin N) × (Fin N → ℝ)) => ∑ j, ‖ω.1 j‖)
      ((Measure.pi fun _ : Fin k => μθ).prod (ν.prod (Measure.pi fun _ : Fin N => μh))) :=
    g1.comp_fst _
  have G2 : Integrable (fun ω : (Fin k → ReaderDB.Theta p) ×
      ((Fin k → Fin p → Fin N) × (Fin N → ℝ)) => ∑ i, |ω.2.2 i|)
      ((Measure.pi fun _ : Fin k => μθ).prod (ν.prod (Measure.pi fun _ : Fin N => μh))) :=
    (g2.comp_snd _).comp_snd _
  calc _ ≤ ∫ ω : (Fin k → ReaderDB.Theta p) × ((Fin k → Fin p → Fin N) × (Fin N → ℝ)),
        ((N : ℝ) * Real.log 2 + (∑ j, ‖ω.1 j‖ + ∑ i, |ω.2.2 i|))
        ∂((Measure.pi fun _ : Fin k => μθ).prod (ν.prod (Measure.pi fun _ : Fin N => μh))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_const _).add (G1.add G2)) (Eventually.of_forall fun ω => ?_)
        beta_reduce
        rw [Real.norm_eq_abs]
        exact abs_logZ_le _ _ _
    _ = _ := by
        have G12 : Integrable (fun ω : (Fin k → ReaderDB.Theta p) ×
            ((Fin k → Fin p → Fin N) × (Fin N → ℝ)) => ∑ j, ‖ω.1 j‖ + ∑ i, |ω.2.2 i|)
            ((Measure.pi fun _ : Fin k => μθ).prod (ν.prod (Measure.pi fun _ : Fin N => μh))) :=
          G1.add G2
        rw [integral_add (integrable_const _) G12, integral_add G1 G2,
          integral_const, integral_fun_fst (fun θs : Fin k → ReaderDB.Theta p => ∑ j, ‖θs j‖),
          integral_fun_snd (fun y : (Fin k → Fin p → Fin N) × (Fin N → ℝ) => ∑ i, |y.2 i|),
          integral_fun_snd (fun h : Fin N → ℝ => ∑ i, |h i|),
          integral_sum_eval μθ hθ, integral_sum_eval μh hh]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring

variable (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) [IsProbabilityMeasure μθ]
  [IsProbabilityMeasure μh]

theorem integrable_logZ_section_A {N : ℕ} [NeZero N] (M : ℕ)
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun x : ℝ => |x|) μh) :
    Integrable (fun y => Real.log (ReaderDA.Z M y.1 y.2.1 y.2.2)) (disRest μθ μh N) := by
  rw [logZ_section_eq, ← integrable_map_measure _ (measurable_restrDis M N).aemeasurable,
    map_restrDis]
  · exact integrable_logZ μθ μh hθ hh
  · exact measurable_logZ.aestronglyMeasurable

theorem integral_logZ_section_A {N : ℕ} [NeZero N] (M : ℕ) :
    ∫ y, Real.log (ReaderDA.Z M y.1 y.2.1 y.2.2) ∂(disRest μθ μh N) =
      ∫ ω, Real.log (ReaderDB.Zfun N M ω.1 ω.2.1 ω.2.2) ∂(ReaderDB.disorderLaw μθ μh N M) := by
  rw [← map_restrDis μθ μh N M, integral_map (measurable_restrDis M N).aemeasurable
    measurable_logZ.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [Z_eq_Zfun]
  rfl

theorem integral_norm_logZ_section_A {N : ℕ} [NeZero N] (M : ℕ) :
    ∫ y, ‖Real.log (ReaderDA.Z M y.1 y.2.1 y.2.2)‖ ∂(disRest μθ μh N) =
      ∫ ω, ‖Real.log (ReaderDB.Zfun N M ω.1 ω.2.1 ω.2.2)‖ ∂(ReaderDB.disorderLaw μθ μh N M) := by
  rw [← map_restrDis μθ μh N M, integral_map (measurable_restrDis M N).aemeasurable
    measurable_logZ.norm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [Z_eq_Zfun]
  rfl

/-- **A3 (integrability).** `log Z_N` is integrable against reader A's disorder law. -/
theorem integrable_logZ_A (α : ℝ) (N : ℕ) [NeZero N]
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun x : ℝ => |x|) μh) :
    Integrable (fun ω => Real.log (ReaderDA.Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
      (ReaderDA.disorder p α μθ μh N) := by
  rw [disorder_eq, integrable_prod_iff measurable_logZ_A.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun M => integrable_logZ_section_A μθ μh M hθ hh, ?_⟩
  refine (integrable_poisson_affine (α * N).toNNReal
    ((N : ℝ) * Real.log 2 + N * ∫ x, |x| ∂μh) (∫ θ, ‖θ‖ ∂μθ)).mono'
    (Measurable.of_discrete).aestronglyMeasurable (Eventually.of_forall fun M => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_norm_logZ_section_A μθ μh M).trans_le (integral_norm_logZ_le μθ μh hθ hh)

theorem integrable_logZ_A_of_integrability (α : ℝ) (N : ℕ) [NeZero N]
    (hint : ReaderDA.Integrability μθ μh) :
    Integrable (fun ω => Real.log (ReaderDA.Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
      (ReaderDA.disorder p α μθ μh N) :=
  integrable_logZ_A μθ μh α N (integrable_norm_of_integrability hint)
    ((integrability_iff μθ μh).1 hint).2

/-- **A3.** For `N ≥ 1` and `α ≥ 0`, reader A's `F_N` is reader B's `Fpress`. -/
theorem FN_eq_Fpress {α : ℝ} (hα : 0 ≤ α) (N : ℕ) [NeZero N]
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun x : ℝ => |x|) μh) :
    ReaderDA.FN p α μθ μh N = ReaderDB.Fpress μθ μh α N := by
  have hI := integrable_logZ_A μθ μh α N hθ hh
  unfold ReaderDA.FN ReaderDB.Fpress ReaderDB.ElogZ
  congr 1
  rw [disorder_eq] at hI ⊢
  rw [integral_prod _ hI, integral_poissonMeasure]
  refine tsum_congr fun M => ?_
  rw [smul_eq_mul, integral_logZ_section_A μθ μh M,
    Real.coe_toNNReal _ (mul_nonneg hα (Nat.cast_nonneg N))]
  rfl

theorem FN_eq_Fpress_of_integrability {α : ℝ} (hα : 0 ≤ α) (N : ℕ) [NeZero N]
    (hint : ReaderDA.Integrability μθ μh) :
    ReaderDA.FN p α μθ μh N = ReaderDB.Fpress μθ μh α N :=
  FN_eq_Fpress μθ μh hα N (integrable_norm_of_integrability hint)
    ((integrability_iff μθ μh).1 hint).2

end A3

/-! ## A3 against the frozen `pressure` -/

section Frozen
variable {p : ℕ}

theorem FN_eq_pressure (M : Model p) (hM : Admissible M) (n : ℕ) :
    ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1) = pressure M (n + 1) := by
  have hI := repOfModel_integrable M hM
  have hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) (thetaLaw M) := by
    have : (fun θ : ReaderDA.Θ p => ‖θ‖) = fun θ => ReaderDB.Bnorm θ := funext norm_eq_Bnorm
    rw [this]; exact hI.1
  rw [FN_eq_Fpress _ _ (NNReal.coe_nonneg _) (n + 1) hθ hI.2,
    pressure_eq_Fpress_of_admissible M hM]

theorem tendsto_FN_iff_pressure (M : Model p) (hM : Admissible M) (L : ℝ) :
    Tendsto (fun n : ℕ => ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1))
      atTop (𝓝 L) ↔ Tendsto (pressure M) atTop (𝓝 L) := by
  have : (fun n : ℕ => ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1)) =
      fun n => pressure M (n + 1) := funext (FN_eq_pressure M hM)
  rw [this]
  exact tendsto_add_atTop_iff_nat 1

/-- Reader A's `F_N` is the frozen `pressure` of `modelOfRep`. -/
theorem FN_eq_pressure_modelOfRep {μθ : Measure (ReaderDA.Θ p)} [IsProbabilityMeasure μθ]
    {α : ℝ} (hα : 0 ≤ α) (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (R : ReaderDB.Representation p μθ) (hint : ReaderDA.Integrability μθ μh) (n : ℕ) :
    ReaderDA.FN p α μθ μh (n + 1) = pressure (modelOfRep α R μh) (n + 1) := by
  rw [FN_eq_Fpress_of_integrability μθ μh hα (n + 1) hint]
  exact Fpress_eq_pressure_modelOfRep hα μh R ((integrability_iff μθ μh).1 hint) (n + 1)

end Frozen

/-! ## Packaged directions -/

section Packaged
variable {p : ℕ}

/-- Reader A's data ⇒ an admissible frozen model with the same `θ`-law, field law, density and
`F_N` for every `N ≥ 1`; hence the same convergence statement. -/
theorem readerA_data_to_frozen (hp : Even p) (hp2 : 2 ≤ p) {α : ℝ} (hα : 0 < α)
    {μθ : Measure (ReaderDA.Θ p)} [IsProbabilityMeasure μθ] (μh : Measure ℝ)
    [IsProbabilityMeasure μh] (hint : ReaderDA.Integrability μθ μh)
    (hfac : ReaderDA.FactorizationPositivity p μθ) :
    ∃ M : Model p, Admissible M ∧ thetaLaw M = μθ ∧ M.field.toMeasure = μh ∧
      (M.alpha : ℝ) = α ∧ (∀ n : ℕ, pressure M (n + 1) = ReaderDA.FN p α μθ μh (n + 1)) ∧
      ∀ L : ℝ, Tendsto (fun n : ℕ => ReaderDA.FN p α μθ μh (n + 1)) atTop (𝓝 L) ↔
        Tendsto (pressure M) atTop (𝓝 L) := by
  obtain ⟨R, hR⟩ := (factorizationPositivity_iff μθ).1 hfac
  have hEq : ∀ n : ℕ, pressure (modelOfRep α R μh) (n + 1) = ReaderDA.FN p α μθ μh (n + 1) :=
    fun n => (FN_eq_pressure_modelOfRep hα.le μh R hint n).symm
  refine ⟨modelOfRep α R μh,
    admissible_modelOfRep hp hp2 hα μh R hR ((integrability_iff μθ μh).1 hint),
    modelOfRep_theta α R μh, rfl, modelOfRep_alpha hα.le R μh, hEq, fun L => ?_⟩
  have : (fun n : ℕ => ReaderDA.FN p α μθ μh (n + 1)) =
      fun n => pressure (modelOfRep α R μh) (n + 1) := funext fun n => (hEq n).symm
  rw [this]
  exact tendsto_add_atTop_iff_nat 1

/-- Frozen model ⇒ reader A's data satisfying all of `reading_main`'s hypotheses, with the same
`F_N` for every `N ≥ 1` and the same convergence statement. -/
theorem frozen_to_readerA_data (M : Model p) (hM : Admissible M) :
    (Even p ∧ 2 ≤ p ∧ 0 < (M.alpha : ℝ) ∧
      ReaderDA.Integrability (thetaLaw M) M.field.toMeasure ∧
      ReaderDA.FactorizationPositivity p (thetaLaw M)) ∧
    (∀ n : ℕ, pressure M (n + 1) =
      ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1)) ∧
    ∀ L : ℝ, Tendsto (fun n : ℕ =>
        ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1)) atTop (𝓝 L) ↔
      Tendsto (pressure M) atTop (𝓝 L) :=
  ⟨⟨hM.even, hM.arity, by exact_mod_cast hM.density,
      (integrability_iff _ _).2 (repOfModel_integrable M hM),
      (factorizationPositivity_iff _).2 ⟨repOfModel M hM, repOfModel_positive M hM⟩⟩,
    fun n => (FN_eq_pressure M hM n).symm, tendsto_FN_iff_pressure M hM⟩

/-- Fidelity check: the hypotheses above are those of reader A's `reading_main`. -/
example (M : Model p) (hM : Admissible M) :
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
        ReaderDA.FN p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure (n + 1)) atTop (𝓝 L) ∧
      (L : EReal) = ⨅ r : ℕ, ReaderDA.Phi p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r := by
  obtain ⟨⟨he, h2, hα, hint, hfac⟩, -, -⟩ := frozen_to_readerA_data M hM
  exact ReaderDA.reading_main p h2 he _ hα _ _ hint hfac

end Packaged

end ClosureD

#print axioms ClosureD.integrability_iff
#print axioms ClosureD.factorizationPositivity_iff
#print axioms ClosureD.unifFin_eq
#print axioms ClosureD.infinitePi_map_restrA
#print axioms ClosureD.map_restrDis
#print axioms ClosureD.integrable_logZ_A
#print axioms ClosureD.FN_eq_Fpress
#print axioms ClosureD.FN_eq_pressure
#print axioms ClosureD.tendsto_FN_iff_pressure
#print axioms ClosureD.FN_eq_pressure_modelOfRep
#print axioms ClosureD.readerA_data_to_frozen
#print axioms ClosureD.frozen_to_readerA_data
