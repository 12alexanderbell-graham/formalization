import Readings.bernoulli
import ComparatorChallenges.BernoulliNonflatInSeven

/-!
# Closure of family `bernoulli` (O118), run 2026-12-02T2028Z

Frozen statement: `ComparatorChallenges/BernoulliNonflatInSeven.lean`, one theorem
`OAI.Bernoulli.nonflat_in_seven : ∃ u : Space 7 → ℝ, GlobalMinimizer u ∧ Nonzero u ∧
OneHomogeneous u ∧ ¬ Flat u` (the second sentence of Theorem 1.1, "nonflat" read as nonzero and
nonflat, as all three readers did). Nothing else of the paper is frozen.

## Bridges (all proved here, no `sorry`)
* `vec_iff`: reader B's vector integration by parts `∫ v ∇φ = -∫ φ G` ⇔ the frozen directional
  identities `∀ h, ∫ v ∂_hφ = -∫ ⟪G,h⟫ φ` (for `L²` data on a finite-measure set, via
  `integral_inner` and `ext_inner_left`).
* `toA`: reader A's `H¹_loc` (`L²` on compacts; weak gradient tested on `univ` with integrability
  built in) follows from the frozen ballwise `H1Loc` (compact sets sit in balls; a test function
  on `univ` is supported in a ball, so the integrals over `univ` and over the ball agree).
* `seq_to_eps`: the readers' sequential `H¹₀` (lower integral of `|φ_k-w|²+|∇φ_k-G|²` tends to 0)
  ⇒ the frozen `ε`-approximation in `eLpNorm`. (Readers' `H¹₀` is a hypothesis on competitors, so
  only this direction is needed.)
* `energyA_eq`/`energyB_eq`/`energyC_eq`: the readers' lower-integral energies equal
  `ENNReal.ofReal` of the frozen Bochner energy for `H¹` data on a ball (the frozen integrand is
  integrable there: `energy_int`), so the frozen comparison transfers. No junk on either side.
* `wg_unique`: `L²` weak gradients on an open finite-measure set are unique a.e. (Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, tested against an orthonormal basis).
  Needed for reader C, whose minimality quantifies over every weak gradient of `u` and `v` and
  whose `H¹₀` uses its own existential gradient.
* `gm_congr`: the frozen `GlobalMinimizer` is invariant under a.e. modification. Needed for
  reader C, who asks `u ≥ 0` everywhere (frozen: a.e.); the closure uses `max u 0`.

## Links (reader theorem → status)
Reader A
* `reading_thm_1_1_flat` (d ≤ 6 ⇒ flat): OPEN, no frozen statement (classification in d ≤ 6).
* `reading_thm_1_1_nonflat_seven`: CLOSED, `closure_A_reading_thm_1_1_nonflat_seven`
  (`nonflat_in_seven` + `toA`).
* `reading_dstar_isLeast`, `reading_dstar_eq`: OPEN; existence half closed
  (`closure_A_seven_mem`, `closure_A_dStar_le : dStar ≤ 7`); the lower bound is the d ≤ 6
  flatness, no frozen statement.
* `reading_cor_smooth`, `reading_cor_empty`, `reading_cor_locally_finite`, `reading_cor_dim`,
  `reading_cor_sharp`: OPEN, no frozen statement (the corollary on singular sets is not frozen).
Reader B
* `readingFlat`: OPEN, no frozen statement.
* `readingNonflat7`: CLOSED, `closure_B_readingNonflat7` (`nonflat_in_seven` + `toB`;
  flatness `⟪e,x⟫` vs frozen `⟪x,e⟫` by `real_inner_comm`).
* `readingDStar`: OPEN; existence half closed (`closure_B_seven_mem`); lower bound not frozen.
* `readingSmoothOutsideSing`, `readingNoSingular`, `readingSing7`, `readingSingDim`,
  `readingSingSharp`: OPEN, no frozen statement.
Reader C
* `reading_bern_thm11_first_sentence`: OPEN, no frozen statement.
* `reading_bern_thm11_second_sentence`: CLOSED,
  `closure_C_reading_bern_thm11_second_sentence` (witness `max u 0`; `gm_congr` + `toC`).
* `reading_bern_dstar_eq_seven`: OPEN; existence half closed (`closure_C_seven_mem`).
* `reading_bern_cor_empty_low_dim`: GAP PROVED (reading false),
  `gap_C_reading_bern_cor_empty_low_dim`: `u = 1_{0}` in `ℝ²`.
* `reading_bern_cor_locally_finite_seven`: GAP PROVED (reading false),
  `gap_C_reading_bern_cor_locally_finite_seven`: `u = 1_S`, `S = {e₀/(m+1)}` in `ℝ⁷`.
* `reading_bern_cor_dimension_bound`: GAP PROVED (reading false),
  `gap_C_reading_bern_cor_dimension_bound`: `u = 1_L`, `L` a line in `ℝ⁷`.
* `reading_bern_cor_sharp`: proved outright, `closure_C_reading_bern_cor_sharp`, but only via the
  same degeneracy (`u = 1_K`, `K` a subspace of dimension `n - 7`), not from a frozen statement.
  Reason for the three gaps: reader C evaluates `u` pointwise (free boundary, blowups) without
  assuming continuity, while its minimizer notion sees `u` only up to null sets; the indicator of
  any null set is a reader-C global minimizer (`nullC`) whose every point is singular
  (`sing_of_mem`: the rescalings equal `1/r_k → ∞` at `0`). Readers A and B assume `ContinuousOn
  u D`, which removes this.

## Findings
* The frozen statement covers only the existence half of Theorem 1.1 (a nonzero nonflat
  one-homogeneous global minimizer in `ℝ⁷`). It is not weaker than any reader's version: it
  implies all three readers' second-sentence readings. Neither "flat for `d ≤ 6`" (hence
  `d_* = 7`) nor the corollary on `Sing(u)` is frozen.
* Frozen definitions checked: energy is a Bochner integral, but on balls with `H¹` data the
  integrand is integrable, so no junk value enters the comparison; `H10` is the `ε`-closure of
  `C_c^∞`; nonnegativity is a.e.; flatness and nonzero are a.e.
-/

namespace ClosureBernoulli

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

/-- `ℝ^d`, the same type as `OAI.Bernoulli.Space d`, `ReaderA.E d`, `ReaderB.E d`, `ReaderC.Rn d`. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Bridges

variable {d : ℕ}

theorem finBall (c : Sp d) (r : ℝ) : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

theorem test_dir {φ : Sp d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h : Sp d) :
    Continuous (fun x => fderiv ℝ φ x h) ∧ HasCompactSupport (fun x => fderiv ℝ φ x h) :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const, hc.fderiv_apply ℝ h⟩

theorem int_mul {μ : Measure (Sp d)} [IsFiniteMeasure μ] {w ψ : Sp d → ℝ} (hw : MemLp w 2 μ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) : Integrable (fun x => w x * ψ x) μ := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  exact (hw.integrable (by norm_num)).mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hC)

theorem int_inner_mul {μ : Measure (Sp d)} [IsFiniteMeasure μ] {G : Sp d → Sp d}
    {ψ : Sp d → ℝ} (hG : MemLp G 2 μ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (e : Sp d) : Integrable (fun x => inner ℝ (G x) e * ψ x) μ :=
  int_mul (hG.inner_const e) hψ hψc

theorem inner_gradient (φ : Sp d → ℝ) (x h : Sp d) :
    inner ℝ h (gradient φ x) = fderiv ℝ φ x h := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

theorem gradient_cont {φ : Sp d → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Sp d)).symm.continuous.comp (hφ.continuous_fderiv (by simp))

/-- Reader B's vector-valued integration by parts is equivalent to the frozen directional one
(for `L²` functions on a finite-measure set: all integrands are integrable). -/
theorem vec_iff {U : Set (Sp d)} [IsFiniteMeasure (volume.restrict U)] {v : Sp d → ℝ}
    {G : Sp d → Sp d} (hv : MemLp v 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    {φ : Sp d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x in U, v x • gradient φ x = - ∫ x in U, φ x • G x) ↔
      ∀ h : Sp d, ∫ x in U, v x * fderiv ℝ φ x h = - ∫ x in U, inner ℝ (G x) h * φ x := by
  obtain ⟨C, hC⟩ :=
    (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  have hgb : ∀ x, ‖gradient φ x‖ ≤ C := fun x => by
    rw [gradient, LinearIsometryEquiv.norm_map]; exact hC x
  obtain ⟨C', hC'⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have i1 : Integrable (fun x => v x • gradient φ x) (volume.restrict U) :=
    (hv.integrable (by norm_num)).smul_bdd C (gradient_cont hφ).aestronglyMeasurable
      (Eventually.of_forall hgb)
  have i2 : Integrable (fun x => φ x • G x) (volume.restrict U) :=
    (hG.integrable (by norm_num)).bdd_smul C' hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall hC')
  have k1 : ∀ h, inner ℝ h (∫ x in U, v x • gradient φ x) = ∫ x in U, v x * fderiv ℝ φ x h := by
    intro h
    rw [← integral_inner i1]
    congr 1; funext x
    rw [inner_smul_right, inner_gradient]
  have k2 : ∀ h, inner ℝ h (∫ x in U, φ x • G x) = ∫ x in U, inner ℝ (G x) h * φ x := by
    intro h
    rw [← integral_inner i2]
    congr 1; funext x
    rw [inner_smul_right, real_inner_comm, mul_comm]
  constructor
  · intro H h
    rw [← k1, H, inner_neg_right, k2]
  · intro H
    apply ext_inner_left ℝ
    intro h
    rw [k1, inner_neg_right, k2, H]

theorem eLp_sq {μ : Measure (Sp d)} {F : Type*} [NormedAddCommGroup F] {f : Sp d → F}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (2 : NNReal)) two_ne_zero hf
  simpa [ENNReal.rpow_two] using h

/-- The readers' sequential `H¹₀` approximation (lower integrals tending to `0`) gives the frozen
`ε`-approximation in `eLpNorm`. -/
theorem seq_to_eps {μ : Measure (Sp d)} {w : Sp d → ℝ} {G : Sp d → Sp d}
    (hw : AEStronglyMeasurable w μ) (hG : AEStronglyMeasurable G μ)
    (φ : ℕ → Sp d → ℝ) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hT : Tendsto (fun k => ∫⁻ x, (ENNReal.ofReal ((φ k x - w x) ^ 2) +
        ENNReal.ofReal (‖gradient (φ k) x - G x‖ ^ 2)) ∂μ) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ k, eLpNorm (fun x => w x - φ k x) 2 μ < ENNReal.ofReal ε ∧
        eLpNorm (fun x => G x - gradient (φ k) x) 2 μ < ENNReal.ofReal ε := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε ^ 2 := ENNReal.pow_pos (ENNReal.ofReal_pos.2 hε) 2
  obtain ⟨k, hk⟩ := (hT.eventually (gt_mem_nhds hpos)).exists
  have lt_of : ∀ a : ℝ≥0∞, a ^ 2 < ENNReal.ofReal ε ^ 2 → a < ENNReal.ofReal ε := by
    intro a ha
    by_contra H
    exact absurd (pow_le_pow_left₀ (by simp) (not_lt.1 H) 2) (not_le.2 ha)
  refine ⟨k, lt_of _ ?_, lt_of _ ?_⟩
  · rw [eLp_sq (f := fun x => w x - φ k x) (hw.sub (hφ k).continuous.aestronglyMeasurable)]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hk
    refine le_trans (le_of_eq ?_) le_self_add
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1; ring
  · rw [eLp_sq (f := fun x => G x - gradient (φ k) x)
      (hG.sub (gradient_cont (hφ k)).aestronglyMeasurable)]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hk
    refine le_trans (le_of_eq ?_) le_add_self
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]

theorem energy_int {μ : Measure (Sp d)} [IsFiniteMeasure μ] {u : Sp d → ℝ} {G : Sp d → Sp d}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G 2 μ) :
    Integrable (fun x => ‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0) μ := by
  have i1 : Integrable (fun x => ‖G x‖ ^ 2) μ := hG.norm.integrable_sq
  have hm : Measurable (fun t : ℝ => if 0 < t then (1 : ℝ) else 0) :=
    Measurable.ite (p := fun t : ℝ => 0 < t) measurableSet_Ioi measurable_const measurable_const
  have i2 : Integrable (fun x => if 0 < u x then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (hm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by split_ifs <;> simp)
  exact i1.add i2

theorem energy_nonneg (u : Sp d → ℝ) (G : Sp d → Sp d) (x : Sp d) :
    0 ≤ ‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0 :=
  add_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)

theorem lint_energy {μ : Measure (Sp d)} [IsFiniteMeasure μ] {u : Sp d → ℝ} {G : Sp d → Sp d}
    (hu : AEStronglyMeasurable u μ) (hG : MemLp G 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0) ∂μ =
      ENNReal.ofReal (∫ x, ‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (energy_int hu hG)
    (Eventually.of_forall (energy_nonneg u G))).symm

theorem integrand_eq (u : Sp d → ℝ) (G : Sp d → Sp d) (x : Sp d) :
    ENNReal.ofReal (‖G x‖ ^ 2) + {y | 0 < u y}.indicator (fun _ => (1 : ℝ≥0∞)) x =
      ENNReal.ofReal (‖G x‖ ^ 2 + if 0 < u x then (1 : ℝ) else 0) := by
  by_cases h : 0 < u x
  · simp [h, ENNReal.ofReal_add (sq_nonneg ‖G x‖) zero_le_one]
  · simp [h]

theorem energyA_eq {B : Set (Sp d)} [IsFiniteMeasure (volume.restrict B)] {u : Sp d → ℝ}
    {G : Sp d → Sp d} (hu : AEStronglyMeasurable u (volume.restrict B))
    (hG : MemLp G 2 (volume.restrict B)) :
    ReaderA.energy B u G = ENNReal.ofReal (OAI.Bernoulli.energy B u G) := by
  unfold OAI.Bernoulli.energy ReaderA.energy
  rw [← lint_energy hu hG]
  refine lintegral_congr fun x => ?_
  by_cases h : 0 < u x <;> simp [h]

theorem energyB_eq {B : Set (Sp d)} [IsFiniteMeasure (volume.restrict B)] {u : Sp d → ℝ}
    {G : Sp d → Sp d} (hu : AEStronglyMeasurable u (volume.restrict B))
    (hG : MemLp G 2 (volume.restrict B)) :
    ReaderB.J u G B = ENNReal.ofReal (OAI.Bernoulli.energy B u G) := by
  unfold OAI.Bernoulli.energy ReaderB.J
  rw [← lint_energy hu hG]
  congr 1; funext x
  exact integrand_eq u G x

theorem energyC_eq {B : Set (Sp d)} [IsFiniteMeasure (volume.restrict B)] {u : Sp d → ℝ}
    {G : Sp d → Sp d} (hu : AEStronglyMeasurable u (volume.restrict B))
    (hG : MemLp G 2 (volume.restrict B)) :
    ReaderC.bernEnergy u G B = ENNReal.ofReal (OAI.Bernoulli.energy B u G) := by
  unfold OAI.Bernoulli.energy ReaderC.bernEnergy
  rw [← lint_energy hu hG]
  congr 1; funext x
  exact integrand_eq u G x

/-- Weak gradients (frozen sense) in `L²` of an open finite-measure set are unique a.e. -/
theorem wg_unique {U : Set (Sp d)} (hU : IsOpen U) [IsFiniteMeasure (volume.restrict U)]
    {u : Sp d → ℝ} {G₁ G₂ : Sp d → Sp d}
    (h₁ : MemLp G₁ 2 (volume.restrict U)) (h₂ : MemLp G₂ 2 (volume.restrict U))
    (e₁ : OAI.Bernoulli.WeakGradient U u G₁) (e₂ : OAI.Bernoulli.WeakGradient U u G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  let b := stdOrthonormalBasis ℝ (Sp d)
  have key : ∀ i, ∀ᵐ x ∂(volume.restrict U), x ∈ U → inner ℝ (G₁ x - G₂ x) (b i) = 0 := by
    intro i
    have hint : Integrable (fun x => inner ℝ (G₁ x - G₂ x) (b i)) (volume.restrict U) :=
      ((h₁.sub h₂).inner_const (b i)).integrable (by norm_num)
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hint.locallyIntegrable.locallyIntegrableOn U) ?_
    intro g hg hgc hgs
    have a1 := e₁ g ⟨hg, hgc, hgs⟩ (b i)
    have a2 := e₂ g ⟨hg, hgc, hgs⟩ (b i)
    have i1 := int_inner_mul h₁ hg.continuous hgc (b i)
    have i2 := int_inner_mul h₂ hg.continuous hgc (b i)
    have : (fun x => g x • inner ℝ (G₁ x - G₂ x) (b i)) =
        fun x => inner ℝ (G₁ x) (b i) * g x - inner ℝ (G₂ x) (b i) * g x := by
      funext x; rw [inner_sub_left, smul_eq_mul]; ring
    rw [this, integral_sub i1 i2]
    linarith
  have hall := ae_all_iff.2 key
  filter_upwards [hall, ae_restrict_mem hU.measurableSet] with x hx hxU
  rw [← sub_eq_zero, ← b.sum_repr' (G₁ x - G₂ x)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_comm, hx i hxU, zero_smul]

open OAI.Bernoulli in
theorem H1_congr {U : Set (Sp d)} {u u' : Sp d → ℝ} {G : Sp d → Sp d}
    (h : u =ᵐ[volume.restrict U] u') (hu : H1 U u G) : H1 U u' G := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨h1.ae_eq h, h2, fun φ hφ e => ?_⟩
  rw [← h3 φ hφ e]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

open OAI.Bernoulli in
theorem H10_congr {U : Set (Sp d)} {w w' : Sp d → ℝ} {G : Sp d → Sp d}
    (h : w =ᵐ[volume.restrict U] w') (hw : H10 U w G) : H10 U w' G := by
  refine ⟨H1_congr h hw.1, fun ε hε => ?_⟩
  obtain ⟨φ, hφ, h1, h2⟩ := hw.2 ε hε
  refine ⟨φ, hφ, ?_, h2⟩
  have : eLpNorm (fun x => w' x - φ x) 2 (volume.restrict U) =
      eLpNorm (fun x => w x - φ x) 2 (volume.restrict U) :=
    eLpNorm_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  rw [this]; exact h1

open OAI.Bernoulli in
theorem energy_congr {U : Set (Sp d)} {u u' : Sp d → ℝ} {G : Sp d → Sp d}
    (h : u =ᵐ[volume.restrict U] u') : energy U u' G = energy U u G := by
  unfold OAI.Bernoulli.energy
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

open OAI.Bernoulli in
/-- The frozen `GlobalMinimizer` is invariant under a.e. modification. -/
theorem gm_congr {u u' : Sp d → ℝ} (hu : GlobalMinimizer u) (h : u =ᵐ[volume] u') :
    GlobalMinimizer u' := by
  obtain ⟨-, G, hloc, hnn, hmin⟩ := hu
  refine ⟨isOpen_univ, G, fun c r hr hs => H1_congr (ae_restrict_of_ae h) (hloc c r hr hs), ?_, ?_⟩
  · filter_upwards [hnn, ae_restrict_of_ae h] with x hx hx'
    rw [← hx']; exact hx
  · intro c r hr hs v V hv hvnn hw
    have hw' : H10 (Metric.ball c r) (fun x => v x - u x) (fun x => V x - G x) :=
      H10_congr (by filter_upwards [ae_restrict_of_ae h] with x hx; rw [hx]) hw
    rw [energy_congr (ae_restrict_of_ae h)]
    exact hmin c r hr hs v V hv hvnn hw'

end Bridges

section Translations

variable {d : ℕ}

open OAI.Bernoulli in
/-- Frozen global minimizer ⇒ reader A's global minimizer. -/
theorem toA {u : Sp d → ℝ} (hu : GlobalMinimizer u) : ReaderA.IsGlobalMinimizer u := by
  obtain ⟨-, G, hloc, hnn, hmin⟩ := hu
  have hball : ∀ c r, 0 < r → H1 (Metric.ball c r) u G := fun c r hr =>
    hloc c r hr (subset_univ _)
  refine ⟨by simpa using hnn, G, ⟨?_, ?_⟩, ?_⟩
  · intro K hK _
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
    have hle : volume.restrict K ≤ volume.restrict (Metric.ball 0 R) :=
      Measure.restrict_mono hKR le_rfl
    exact ⟨(hball 0 R hR).1.mono_measure hle, (hball 0 R hR).2.1.mono_measure hle⟩
  · intro φ hφ e
    obtain ⟨hφs, hφc, -⟩ := hφ
    obtain ⟨R, hR, hKR⟩ := hφc.isCompact.isBounded.subset_ball_lt 0 0
    have := finBall (0 : Sp d) R
    obtain ⟨h1, h2, h3⟩ := hball 0 R hR
    obtain ⟨hdc, hdcc⟩ := test_dir hφs hφc e
    have z1 : ∀ x, x ∉ Metric.ball (0 : Sp d) R → u x * fderiv ℝ φ x e = 0 := by
      intro x hx
      have : fderiv ℝ φ x = 0 :=
        Function.notMem_support.1 (fun h => hx (hKR (support_fderiv_subset ℝ h)))
      simp [this]
    have z2 : ∀ x, x ∉ Metric.ball (0 : Sp d) R → inner ℝ (G x) e * φ x = 0 := by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hKR h))]
    have i1 := int_mul h1 hdc hdcc
    have i2 := int_inner_mul h2 hφs.continuous hφc e
    rw [Measure.restrict_univ]
    refine ⟨(integrableOn_iff_integrable_of_support_subset ?_).1 i1,
      (integrableOn_iff_integrable_of_support_subset ?_).1 i2, ?_⟩
    · intro x hx; by_contra h; exact hx (z1 x h)
    · intro x hx; by_contra h; exact hx (z2 x h)
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero z2]
      exact h3 φ ⟨hφs, hφc, hKR⟩ e
  · intro c r hr v Gv hvnn hv hw
    have := finBall c r
    obtain ⟨hv1, hv2, hv3⟩ := hv
    obtain ⟨⟨hw1, hw2, hw3⟩, φ, hφ, hT⟩ := hw
    have hH10 : H10 (Metric.ball c r) (fun x => v x - u x) (fun x => Gv x - G x) := by
      refine ⟨⟨hw1, hw2, fun ψ hψ e => (hw3 ψ hψ e).2.2⟩, fun ε hε => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := seq_to_eps hw1.aestronglyMeasurable hw2.aestronglyMeasurable φ
        (fun k => (hφ k).1) hT ε hε
      exact ⟨φ k, hφ k, hk1, hk2⟩
    have hF := hmin c r hr (subset_univ _) v Gv ⟨hv1, hv2, fun ψ hψ e => (hv3 ψ hψ e).2.2⟩
      hvnn hH10
    rw [energyA_eq (hball c r hr).1.aestronglyMeasurable (hball c r hr).2.1,
      energyA_eq hv1.aestronglyMeasurable hv2]
    exact ENNReal.ofReal_le_ofReal hF

open OAI.Bernoulli in
/-- Frozen global minimizer ⇒ reader B's global minimizer (with the frozen gradient). -/
theorem toB {u : Sp d → ℝ} (hu : GlobalMinimizer u) : ∃ G, ReaderB.IsGlobalMin u G := by
  obtain ⟨-, G, hloc, hnn, hmin⟩ := hu
  have hball : ∀ c r, 0 < r → H1 (Metric.ball c r) u G := fun c r hr =>
    hloc c r hr (subset_univ _)
  refine ⟨G, isOpen_univ, hnn, fun c r hr _ => ?_, fun c r hr _ v Gv hvnn hv hw => ?_⟩
  · have := finBall c r
    obtain ⟨h1, h2, h3⟩ := hball c r hr
    exact ⟨Metric.isOpen_ball, h1, h2, fun φ hφ hφc hsub =>
      (vec_iff h1 h2 hφ hφc).2 (h3 φ ⟨hφ, hφc, hsub⟩)⟩
  · have := finBall c r
    obtain ⟨-, hv1, hv2, hv3⟩ := hv
    obtain ⟨⟨-, hw1, hw2, hw3⟩, φ, hφ, hT⟩ := hw
    have hH1v : H1 (Metric.ball c r) v Gv :=
      ⟨hv1, hv2, fun ψ hψ e => (vec_iff hv1 hv2 hψ.1 hψ.2.1).1 (hv3 ψ hψ.1 hψ.2.1 hψ.2.2) e⟩
    have hT' : Tendsto (fun k => ∫⁻ x in Metric.ball c r,
        (ENNReal.ofReal ((φ k x - (v - u) x) ^ 2) +
          ENNReal.ofReal (‖gradient (φ k) x - (Gv - G) x‖ ^ 2))) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hT
    have hH10 : H10 (Metric.ball c r) (fun x => v x - u x) (fun x => Gv x - G x) := by
      refine ⟨⟨hw1, hw2, fun ψ hψ e =>
        (vec_iff hw1 hw2 hψ.1 hψ.2.1).1 (hw3 ψ hψ.1 hψ.2.1 hψ.2.2) e⟩, fun ε hε => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := seq_to_eps hw1.aestronglyMeasurable hw2.aestronglyMeasurable φ
        (fun k => (hφ k).1) hT' ε hε
      exact ⟨φ k, hφ k, hk1, hk2⟩
    have hF := hmin c r hr (subset_univ _) v Gv hH1v hvnn hH10
    rw [energyB_eq (hball c r hr).1.aestronglyMeasurable (hball c r hr).2.1,
      energyB_eq hv1.aestronglyMeasurable hv2]
    exact ENNReal.ofReal_le_ofReal hF

open OAI.Bernoulli in
/-- Frozen global minimizer that is pointwise nonnegative ⇒ reader C's global minimizer. -/
theorem toC {u : Sp d → ℝ} (hu : GlobalMinimizer u) (hpos : ∀ x, 0 ≤ u x) :
    ReaderC.IsGlobalMinimizer u := by
  obtain ⟨-, G, hloc, -, hmin⟩ := hu
  have hball : ∀ c r, 0 < r → H1 (Metric.ball c r) u G := fun c r hr =>
    hloc c r hr (subset_univ _)
  refine ⟨hpos, fun c r hr _ => ?_, fun c r hr _ v hv hw Gu Gv hGu hGv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hball c r hr
    exact ⟨h1, G, h2, fun φ a b c' e => h3 φ ⟨a, b, c'⟩ e⟩
  · have := finBall c r
    obtain ⟨h1, h2, h3⟩ := hball c r hr
    obtain ⟨⟨hw1, -⟩, φ, hφ, G', hG', hT⟩ := hw
    have hv1 : MemLp v 2 (volume.restrict (Metric.ball c r)) := by
      have hvv : v = (fun x => v x - u x) + u := by funext x; simp
      rw [hvv]; exact hw1.add h1
    have hwg : WeakGradient (Metric.ball c r) (fun x => v x - u x) (fun x => Gv x - G x) := by
      rintro ψ ⟨hψs, hψc, hψB⟩ e
      obtain ⟨hdc, hdcc⟩ := test_dir hψs hψc e
      have a1 := hGv.2 ψ hψs hψc hψB e
      have a2 := h3 ψ ⟨hψs, hψc, hψB⟩ e
      show ∫ x in Metric.ball c r, (v x - u x) * fderiv ℝ ψ x e =
        -∫ x in Metric.ball c r, inner ℝ (Gv x - G x) e * ψ x
      have e1 : (fun x => (v x - u x) * fderiv ℝ ψ x e) =
          fun x => v x * fderiv ℝ ψ x e - u x * fderiv ℝ ψ x e := by funext x; ring
      have e2 : (fun x => inner ℝ (Gv x - G x) e * ψ x) =
          fun x => inner ℝ (Gv x) e * ψ x - inner ℝ (G x) e * ψ x := by
        funext x; rw [inner_sub_left]; ring
      rw [e1, e2, integral_sub (int_mul hv1 hdc hdcc) (int_mul h1 hdc hdcc),
        integral_sub (int_inner_mul hGv.1 hψs.continuous hψc e)
          (int_inner_mul h2 hψs.continuous hψc e)]
      linarith
    have hGG' : G' =ᵐ[volume.restrict (Metric.ball c r)] fun x => Gv x - G x :=
      wg_unique Metric.isOpen_ball hG'.1 (hGv.1.sub h2)
        (fun ψ hψ e => hG'.2 ψ hψ.1 hψ.2.1 hψ.2.2 e) hwg
    have hT' : Tendsto (fun k => ∫⁻ x in Metric.ball c r,
        (ENNReal.ofReal ((φ k x - (v x - u x)) ^ 2) +
          ENNReal.ofReal (‖gradient (φ k) x - (Gv x - G x)‖ ^ 2))) atTop (𝓝 0) := by
      refine hT.congr fun k => ?_
      refine lintegral_congr_ae ?_
      filter_upwards [hGG'] with x hx
      rw [hx]
    have hH10 : H10 (Metric.ball c r) (fun x => v x - u x) (fun x => Gv x - G x) := by
      refine ⟨⟨hw1, hGv.1.sub h2, hwg⟩, fun ε hε => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := seq_to_eps (w := fun x => v x - u x) (G := fun x => Gv x - G x)
        hw1.aestronglyMeasurable (hGv.1.sub h2).aestronglyMeasurable φ (fun k => (hφ k).1)
        hT' ε hε
      exact ⟨φ k, hφ k, hk1, hk2⟩
    have hF := hmin c r hr (subset_univ _) v Gv
      ⟨hv1, hGv.1, fun ψ hψ e => hGv.2 ψ hψ.1 hψ.2.1 hψ.2.2 e⟩ (Eventually.of_forall hv) hH10
    have hGuG : Gu =ᵐ[volume.restrict (Metric.ball c r)] G :=
      wg_unique Metric.isOpen_ball hGu.1 h2 (fun ψ hψ e => hGu.2 ψ hψ.1 hψ.2.1 hψ.2.2 e) h3
    have hE : ReaderC.bernEnergy u Gu (Metric.ball c r) =
        ReaderC.bernEnergy u G (Metric.ball c r) := by
      unfold ReaderC.bernEnergy
      refine lintegral_congr_ae ?_
      filter_upwards [hGuG] with x hx
      rw [hx]
    rw [hE, energyC_eq h1.aestronglyMeasurable h2, energyC_eq hv1.aestronglyMeasurable hGv.1]
    exact ENNReal.ofReal_le_ofReal hF

end Translations

/-! ### Closures of the second sentence of Theorem 1.1 (all three readers) -/

theorem closure_A_reading_thm_1_1_nonflat_seven :
    type_of% @ReaderA.reading_thm_1_1_nonflat_seven := by
  obtain ⟨u, hmin, hnz, hhom, hnf⟩ := OAI.Bernoulli.nonflat_in_seven
  exact ⟨u, toA hmin, hhom, hnz, fun ⟨e, he, hae⟩ => hnf ⟨e, he, hae⟩⟩

theorem closure_B_readingNonflat7 : type_of% @ReaderB.readingNonflat7 := by
  obtain ⟨u, hmin, hnz, hhom, hnf⟩ := OAI.Bernoulli.nonflat_in_seven
  obtain ⟨G, hG⟩ := toB hmin
  refine ⟨u, G, hG, hhom, hnz, ?_⟩
  rintro ⟨e, he, hae⟩
  refine hnf ⟨e, he, ?_⟩
  filter_upwards [hae] with x hx
  rw [hx, real_inner_comm]

theorem closure_C_reading_bern_thm11_second_sentence :
    type_of% @ReaderC.reading_bern_thm11_second_sentence := by
  obtain ⟨u, hmin, hnz, hhom, hnf⟩ := OAI.Bernoulli.nonflat_in_seven
  have hnn : ∀ᵐ x ∂(volume : Measure (Sp 7)), 0 ≤ u x := by
    obtain ⟨-, G, -, h, -⟩ := hmin; simpa using h
  have heq : u =ᵐ[volume] fun x => max (u x) 0 := by
    filter_upwards [hnn] with x hx; exact (max_eq_left hx).symm
  refine ⟨fun x => max (u x) 0, toC (gm_congr hmin heq) (fun x => le_max_right _ _), ?_, ?_, ?_⟩
  · intro r hr
    filter_upwards [hhom r hr] with x hx
    show max (u (r • x)) 0 = r * max (u x) 0
    rw [hx, mul_max_of_nonneg _ _ hr.le, mul_zero]
  · intro h; exact hnz (heq.trans h)
  · rintro ⟨e, he, hae⟩; exact hnf ⟨e, he, heq.trans hae⟩

/-! ### Partial results on `d_* = 7`: the existence half (membership of `7`) -/

theorem closure_A_seven_mem : 7 ∈ {d : ℕ | 1 ≤ d ∧ ReaderA.HasNonflatCone d} :=
  ⟨by norm_num, closure_A_reading_thm_1_1_nonflat_seven⟩

theorem closure_A_dStar_le : ReaderA.dStar ≤ 7 := Nat.sInf_le closure_A_seven_mem

theorem closure_B_seven_mem : 7 ∈ {d : ℕ | 1 ≤ d ∧ ReaderB.HasNonflatCone d} :=
  ⟨by norm_num, closure_B_readingNonflat7⟩

theorem closure_C_seven_mem : 7 ∈ {n : ℕ | 1 ≤ n ∧ ReaderC.HasNonflatGlobalMinimizer n} :=
  ⟨by norm_num, closure_C_reading_bern_thm11_second_sentence⟩

/-! ### Reader C's corollary readings are false or degenerate (no continuity hypothesis)

Reader C evaluates `u` pointwise in the free boundary and the blowups but, unlike readers A and B,
does not assume `u` continuous, while its minimizer notion only sees `u` up to null sets.
So the indicator of any null set is a (reader C) global minimizer, and each point of a null set
`S` is a singular free-boundary point of it (the rescalings blow up at `0`). -/

section GapC

theorem nullC {n : ℕ} {S : Set (Sp n)} (hS : volume S = 0) :
    ReaderC.IsGlobalMinimizer (S.indicator fun _ => (1 : ℝ)) := by
  have hae : ∀ᵐ x ∂(volume : Measure (Sp n)), x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS
  have hu0 : (S.indicator fun _ => (1 : ℝ)) =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx; simp [hx]
  have wg0 : ∀ c r, OAI.Bernoulli.WeakGradient (Metric.ball c r)
      (S.indicator fun _ => (1 : ℝ)) 0 := by
    intro c r φ _ e
    have : ∫ x in Metric.ball c r, (S.indicator fun _ => (1 : ℝ)) x * fderiv ℝ φ x e = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hu0] with x hx; simp [hx]
    simp [this]
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x, fun c r _ _ => ?_,
    fun c r _ _ v _ _ Gu Gv hGu _ => ?_⟩
  · have hu0' : (S.indicator fun _ => (1 : ℝ)) =ᵐ[volume.restrict (Metric.ball c r)] 0 :=
      ae_restrict_of_ae hu0
    exact ⟨MemLp.zero.ae_eq hu0'.symm, 0, MemLp.zero,
      fun φ a b c' e => wg0 c r φ ⟨a, b, c'⟩ e⟩
  · have := finBall c r
    have hG : Gu =ᵐ[volume.restrict (Metric.ball c r)] 0 :=
      wg_unique Metric.isOpen_ball hGu.1 MemLp.zero
        (fun ψ hψ e => hGu.2 ψ hψ.1 hψ.2.1 hψ.2.2 e) (wg0 c r)
    have hE : ReaderC.bernEnergy (S.indicator fun _ => (1 : ℝ)) Gu (Metric.ball c r) = 0 := by
      unfold ReaderC.bernEnergy
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hG, ae_restrict_of_ae hae] with x hx hxS
      simp [hx, hxS]
    rw [hE]; exact bot_le

theorem sing_of_mem {n : ℕ} {S : Set (Sp n)} (hS : volume S = 0) {x₀ : Sp n}
    (hx₀ : x₀ ∈ S) : x₀ ∈ ReaderC.singularSet univ (S.indicator fun _ => (1 : ℝ)) := by
  refine ⟨⟨mem_univ _, subset_closure (by simp [hx₀]), ?_⟩, ?_⟩
  · have hint : interior S = ∅ :=
      (isOpen_interior.measure_eq_zero_iff volume).1 (measure_mono_null interior_subset hS)
    have hd : Dense Sᶜ := interior_eq_empty_iff_dense_compl.1 hint
    have hsub : Sᶜ ⊆ {x | ¬ 0 < S.indicator (fun _ => (1 : ℝ)) x} := fun x hx => by simp [show x ∉ S from hx]
    exact closure_mono hsub (hd.closure_eq ▸ mem_univ x₀)
  · rintro ⟨w, ⟨r, hr0, hr, hloc⟩, -⟩
    have h1 := (tendstoLocallyUniformlyOn_univ.2 hloc).tendsto_at (mem_univ (0 : Sp n))
    have hinv : Tendsto (fun k => (r k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hr0⟩)
    have h2 : Tendsto (fun k => (S.indicator fun _ => (1 : ℝ)) (x₀ + r k • (0 : Sp n)) / r k)
        atTop atTop := by
      refine hinv.congr fun k => ?_
      simp [hx₀]
    exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

/-- Reader C's "`Sing(u) = ∅` for `2 ≤ n ≤ 6`" is false: `u = 1_{0}` in `ℝ²`. -/
theorem gap_C_reading_bern_cor_empty_low_dim :
    ¬ type_of% @ReaderC.reading_bern_cor_empty_low_dim := by
  intro H
  have hS : volume ({0} : Set (Sp 2)) = 0 := (countable_singleton 0).measure_zero volume
  have h := H 2 le_rfl (by norm_num) univ isOpen_univ _ (nullC hS)
  have := sing_of_mem hS (mem_singleton (0 : Sp 2))
  rw [h] at this; exact this

/-- Reader C's "`Sing(u)` locally finite for `n = 7`" is false: `u = 1_S`,
`S = {(1/(m+1)) e₀ : m ∈ ℕ}` in `ℝ⁷`, whose singular set contains `S`, which accumulates at `0`. -/
theorem gap_C_reading_bern_cor_locally_finite_seven :
    ¬ type_of% @ReaderC.reading_bern_cor_locally_finite_seven := by
  intro H
  let e : Sp 7 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by simp [e]
  let x : ℕ → Sp 7 := fun m => (1 / ((m : ℝ) + 1)) • e
  have hx : Tendsto x atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e
    simpa [x] using this
  have hinj : Function.Injective x := by
    intro a b hab
    have := smul_left_injective ℝ he hab
    simpa using this
  have hS : volume (range x) = 0 := (countable_range x).measure_zero volume
  obtain ⟨U, hU, hfin⟩ := H univ isOpen_univ _ (nullC hS) 0 (mem_univ _)
  have hfin' := hfin.preimage hinj.injOn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx hU)
  exact Set.Ici_infinite N (hfin'.subset fun m hm => ⟨sing_of_mem hS (mem_range_self m), hN m hm⟩)

/-- Reader C's "`dim_H Sing(u) ≤ n - 7`" is false: `u = 1_L`, `L` a line in `ℝ⁷`
(`dim_H L = 1 > 0`). -/
theorem gap_C_reading_bern_cor_dimension_bound :
    ¬ type_of% @ReaderC.reading_bern_cor_dimension_bound := by
  intro H
  let e : Sp 7 := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by simp [e]
  let K : Submodule ℝ (Sp 7) := ℝ ∙ e
  have hK1 : Module.finrank ℝ K = 1 := finrank_span_singleton he
  have hKtop : K ≠ ⊤ := by
    intro h
    have : Module.finrank ℝ K = 7 := by rw [h, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hS : volume (K : Set (Sp 7)) = 0 := Measure.addHaar_submodule volume K hKtop
  have hdim : dimH (K : Set (Sp 7)) = 1 := by
    have h1 := (K.subtypeₗᵢ).isometry.dimH_image (univ : Set K)
    rw [Real.dimH_univ_eq_finrank, hK1] at h1
    simpa using h1
  have hsub : (K : Set (Sp 7)) ⊆
      ReaderC.singularSet univ ((K : Set (Sp 7)).indicator fun _ => (1 : ℝ)) :=
    fun x hx => sing_of_mem hS hx
  have h2 := (dimH_mono hsub).trans (H 7 le_rfl univ isOpen_univ _ (nullC hS))
  rw [hdim] at h2
  norm_num at h2

/-- Reader C's sharpness reading holds, but only through the same degeneracy: `u = 1_K`, `K` a
linear subspace of dimension `n - 7`, has `Sing(u) = K` under reader C's definitions. -/
theorem closure_C_reading_bern_cor_sharp : type_of% @ReaderC.reading_bern_cor_sharp := by
  intro n hn
  let b : Fin (n - 7) → Sp n := fun i =>
    EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE (Nat.sub_le n 7) i)
  have hli : LinearIndependent ℝ b :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp _
      (Fin.castLE_injective _)
  let K : Submodule ℝ (Sp n) := Submodule.span ℝ (range b)
  have hK : Module.finrank ℝ K = n - 7 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hKtop : K ≠ ⊤ := by
    intro h
    have : Module.finrank ℝ K = n := by rw [h, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hS : volume (K : Set (Sp n)) = 0 := Measure.addHaar_submodule volume K hKtop
  refine ⟨_, nullC hS, ?_⟩
  have hset : ReaderC.singularSet univ ((K : Set (Sp n)).indicator fun _ => (1 : ℝ)) = K := by
    apply Subset.antisymm
    · rintro x ⟨⟨-, hx, -⟩, -⟩
      have hsub : {y | 0 < (K : Set (Sp n)).indicator (fun _ => (1 : ℝ)) y} ⊆ K := by
        intro y hy; by_contra h; simp [h] at hy
      exact K.closed_of_finiteDimensional.closure_subset_iff.2 hsub hx
    · intro x hx; exact sing_of_mem hS hx
  rw [hset]
  have h1 := (K.subtypeₗᵢ).isometry.dimH_image (univ : Set K)
  rw [Real.dimH_univ_eq_finrank, hK] at h1
  simp at h1
  rw [h1, ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 7)]
  simp

end GapC

end ClosureBernoulli

#print axioms ClosureBernoulli.closure_A_reading_thm_1_1_nonflat_seven
#print axioms ClosureBernoulli.closure_A_seven_mem
#print axioms ClosureBernoulli.closure_A_dStar_le
#print axioms ClosureBernoulli.closure_B_readingNonflat7
#print axioms ClosureBernoulli.closure_B_seven_mem
#print axioms ClosureBernoulli.closure_C_reading_bern_thm11_second_sentence
#print axioms ClosureBernoulli.closure_C_seven_mem
#print axioms ClosureBernoulli.gap_C_reading_bern_cor_empty_low_dim
#print axioms ClosureBernoulli.gap_C_reading_bern_cor_locally_finite_seven
#print axioms ClosureBernoulli.gap_C_reading_bern_cor_dimension_bound
#print axioms ClosureBernoulli.closure_C_reading_bern_cor_sharp
