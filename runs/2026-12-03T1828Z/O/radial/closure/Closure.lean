import Readings.radial
import ComparatorChallenges.ContinuumTransition
import ComparatorChallenges.RadialDensityInterval

/-!
# Closure of family `radial` (O147), run 2026-12-03T1828Z

Frozen statements used: `OAI.ContinuumTemperature.main_theorem` (ContinuumTransition.lean) and
`OAI.RadialTransition.densityInterval` (RadialDensityInterval.lean). `RadialTransition.lean`
declares the same names as `RadialDensityInterval.lean` and is not imported; its statement is
re-derived from `densityInterval` in `audit_densityInterval_implies_fixed_density`.

All 16 reading theorems are closed (status (a)); no bridge Prop is left open.

Links (reading → frozen theorem, bridges):
* `ReaderA.Singularity.reading_singularity_main` → `main_theorem`
  (`closure_A_reading_singularity_main`; bridges `meas_norm`, `locbdd`, `zpow3`, `interval_inside`,
  `energyCT_inj`, `ZsA`/`Zsing`, `feSA`).
* `ReaderA.Algebraic.reading_packing` → `densityInterval` + `pack_bdd`/`pack_isGreatest`
  (the frozen `sSup` is a maximum: 1-separated points of `[0,L]³` inject into the grid
  `⌊2x⌋ ∈ {0..⌊2L⌋}³`).
* `ReaderA.Algebraic.reading_algebraic_main`, `…_not_differentiable`, `…_fixed_density` →
  `densityInterval` (potential `r ↦ φ r.toNNReal`; the packing constant is unique, `uniqA`;
  `ZA`/`Zalg`, `feA`; non-differentiability transported along agreement on `(0,∞)`).
* `ReaderB.P1.readingMain` → `main_theorem` (`UB`, `boltzB`: `EReal.exp (-β·⊤) = 0` for `β > 0`;
  every `f` satisfying the reader's free-energy predicate equals the frozen `f(·,ρ)` on `β > 0`).
* `ReaderB.P2.readingPacking`, `readingMain`, `readingNotDifferentiable`, `readingFixedDensity`
  → `densityInterval` (`coreB`, `uniqB`, `ZB`, `feB`).
* `ReaderC.Singularity.thm_main`, `nondiff_at_beta_c` → `main_theorem` (`coreCs`; the
  non-differentiability follows from the strict jump, `not_differentiableAt_of_jump`).
* `ReaderC.Algebraic.lemma_packing`, `thm_main`, `nondiff_at_beta_c`, `fixed_density` →
  `densityInterval` (`coreC`, `isPackingLimit_C`, `left_nonneg`, `ZC`, `feC`).

Partition-function bridge (all readers): the readers' `ℝ≥0∞` lintegrals equal `ENNReal.ofReal`
of the frozen Bochner partition functions for `N ≥ 1`, `L > 0`, `β > 0` (`bridge`: the integrand
is measurable, bounded by `exp (β B N)` via stability, and a.e. positive because coincident
configurations are a finite union of proper subspaces, `ae_injective`; the box has positive finite
volume, `volume_configBox`), and these are strictly positive, so `toReal`/`Real.log` are faithful.

Audit of the frozen statements (`audit_*`, standard axioms only, no frozen theorem used except in
the last): the frozen partition functions are never the junk `0` of a non-integrable integrand
(`audit_CT_partition_pos`, `audit_RT_partition_pos`), `packingNumber`'s `sSup` is attained
(`audit_RT_packingNumber_isGreatest`), and `densityInterval` implies the fixed-density statement
(`audit_densityInterval_implies_fixed_density`).
-/

open MeasureTheory Filter Topology Set

namespace ClosureRadial

abbrev E3 := EuclideanSpace ℝ (Fin 3)
lemma volume_box (a b : ℝ) :
    volume {x : E3 | ∀ k, x k ∈ Icc a b} = ENNReal.ofReal (b - a) ^ 3 := by
  have hset : {x : E3 | ∀ k, x k ∈ Icc a b} =
      (WithLp.ofLp) ⁻¹' (Set.pi univ fun _ : Fin 3 => Icc a b) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi]; exact Iff.rfl
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc, Finset.prod_const]

lemma volume_configBox (a b : ℝ) (N : ℕ) :
    volume (Set.pi univ fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc a b}) =
      (ENNReal.ofReal (b - a) ^ 3) ^ N := by
  rw [volume_pi_pi, Finset.prod_const, volume_box, Finset.card_univ, Fintype.card_fin]

lemma volume_configBox_lt_top (a b : ℝ) (N : ℕ) :
    volume (Set.pi univ fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc a b}) < ⊤ := by
  rw [volume_configBox]; exact ENNReal.pow_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

lemma volume_configBox_pos {a b : ℝ} (hab : a < b) (N : ℕ) :
    0 < volume (Set.pi univ fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc a b}) := by
  rw [volume_configBox]
  exact ENNReal.pow_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) _) _

lemma ae_injective (N : ℕ) : ∀ᵐ x : Fin N → E3, Function.Injective x := by
  have h1 : ∀ i j : Fin N, i ≠ j → volume {x : Fin N → E3 | x i = x j} = 0 := by
    intro i j hij
    let f : (Fin N → E3) →ₗ[ℝ] E3 := (LinearMap.proj i : (Fin N → E3) →ₗ[ℝ] E3) - (LinearMap.proj j : (Fin N → E3) →ₗ[ℝ] E3)
    have hs : ((LinearMap.ker f : Submodule ℝ (Fin N → E3)) : Set (Fin N → E3)) =
        {x | x i = x j} := by
      ext x; simp [f, sub_eq_zero]
    rw [← hs]
    apply Measure.addHaar_submodule
    intro htop
    obtain ⟨v, hv⟩ := exists_ne (0 : E3)
    have hmem : Pi.single i v ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    simp [f, hij, Pi.single_apply, Ne.symm hij] at hmem
    exact hv hmem
  have hsub : {x : Fin N → E3 | ¬ Function.Injective x} ⊆
      ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x : Fin N → E3 | x i = x j} := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, h, hne⟩ := hx
    simp only [mem_iUnion]
    exact ⟨i, j, hne, h⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null fun i =>
    measure_iUnion_null fun j => measure_iUnion_null fun h => h1 i j h))

/-- positivity of a set lintegral of an a.e.-positive function on a set of positive measure -/
lemma setLIntegral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {g : α → ENNReal} (hg : AEMeasurable g (μ.restrict s)) (hpos : ∀ᵐ x ∂μ, 0 < g x)
    (hs : 0 < μ s) : 0 < ∫⁻ x in s, g x ∂μ := by
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff' hg] at h0
  have h2 : ∀ᵐ x ∂(μ.restrict s), False := by
    filter_upwards [h0, ae_restrict_of_ae hpos] with x hx hx'
    simp [hx] at hx'
  rw [ae_iff] at h2
  simp at h2
  exact hs.ne' h2

/-- strict jump implies non-differentiability -/
lemma not_differentiableAt_of_jump {f : ℝ → ℝ} {c a b : ℝ}
    (ha : HasDerivWithinAt f a (Iic c) c) (hb : HasDerivWithinAt f b (Ici c) c) (hab : b < a) :
    ¬ DifferentiableAt ℝ f c := by
  intro hd
  have h1 := (uniqueDiffWithinAt_Iic c).eq_deriv _ ha hd.hasDerivAt.hasDerivWithinAt
  have h2 := (uniqueDiffWithinAt_Ici c).eq_deriv _ hb hd.hasDerivAt.hasDerivWithinAt
  linarith

/-- transfer of a one-sided derivative along agreement on `(0,∞)` -/
lemma hasDerivWithinAt_congr_pos {f g : ℝ → ℝ} {c d : ℝ} {s : Set ℝ} (hc : 0 < c)
    (hfg : ∀ β, 0 < β → g β = f β) (h : HasDerivWithinAt f d s c) : HasDerivWithinAt g d s c := by
  apply h.congr_of_eventuallyEq _ (hfg c hc)
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioi_mem_nhds hc] with β hβ using hfg β hβ

lemma not_differentiableAt_congr_pos {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hfg : ∀ β, 0 < β → g β = f β) (h : ¬ DifferentiableAt ℝ f c) : ¬ DifferentiableAt ℝ g c := by
  intro hg
  apply h
  apply hg.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hc] with β hβ using (hfg β hβ).symm

/-- a sum of non-`⊥` `EReal`s is non-`⊥` -/
lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal) (hg : ∀ i ∈ s, g i ≠ ⊥) :
    ∑ i ∈ s, g i ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.mpr ⟨hg a (Finset.mem_cons_self a s),
      ih fun i hi => hg i (Finset.mem_cons_of_mem hi)⟩

lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, (g i : EReal) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_add]

lemma ereal_sum_eq_top {ι : Type*} (s : Finset ι) (g : ι → EReal) (hg : ∀ i ∈ s, g i ≠ ⊥)
    {a : ι} (ha : a ∈ s) (hga : g a = ⊤) : ∑ i ∈ s, g i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s g ha, hga]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot _ _ fun i hi => hg i (Finset.mem_of_mem_erase hi))

/-! ### Packing (frozen `RadialTransition.packingNumber`) -/

lemma pack_bdd (L : ℝ) : BddAbove {n : ℕ | ∃ X : Finset E3, X.card = n ∧
    (∀ x ∈ X, x ∈ OAI.RadialTransition.cube L) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)} := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0 : ℤ) ⌊2 * L⌋).card, ?_⟩
  rintro n ⟨X, rfl, hX, hsep⟩
  apply Finset.card_le_card_of_injOn (fun x : E3 => fun k : Fin 3 => ⌊2 * x k⌋)
  · intro x hx
    have hxL := hX x hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    exact ⟨Int.floor_nonneg.mpr (by linarith [(hxL k).1]), Int.floor_mono (by linarith [(hxL k).2])⟩
  · intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have hk : ∀ k, |x k - y k| < 1 / 2 := fun k => by
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy k)
      rw [← mul_sub, abs_mul] at h
      norm_num at h
      linarith
    have hd : dist x y < 1 := by
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
      simp only [Real.dist_eq]
      have h0 := hk 0; have h1' := hk 1; have h2 := hk 2
      nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1), abs_nonneg (x 2 - y 2)]
    linarith

lemma pack_isGreatest (L : ℝ) : IsGreatest {n : ℕ | ∃ X : Finset E3, X.card = n ∧
    (∀ x ∈ X, x ∈ OAI.RadialTransition.cube L) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)} (OAI.RadialTransition.packingNumber L) :=
  ⟨Nat.sSup_mem ⟨0, ∅, rfl, by simp, by simp⟩ (pack_bdd L),
    fun _ hn => le_csSup (pack_bdd L) hn⟩


/-! ### Generic bridges -/

lemma pairSum {M : Type*} [AddCommMonoid M] {N : ℕ} (g : Fin N → Fin N → M) :
    ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), g p.1 p.2 =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j := by
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

lemma ifSum {M : Type*} [AddCommMonoid M] {N : ℕ} (g : Fin N → Fin N → M) :
    ∑ i, ∑ j, (if i < j then g i j else 0) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j :=
  Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm

lemma eventually_floor (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ⌊ρ * L ^ 3⌋₊ ≠ 0 := by
  have h : Tendsto (fun L : ℝ => ρ * L ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop hρ
  filter_upwards [eventually_gt_atTop 0, h.eventually_ge_atTop 1] with L hL h1
  refine ⟨hL, ?_⟩
  have : 1 ≤ ⌊ρ * L ^ 3⌋₊ := Nat.le_floor (by simpa using h1)
  omega

lemma bridge {N : ℕ} {S : Set (Fin N → E3)} (hS : volume S < ⊤) (hSpos : 0 < volume S)
    {g : (Fin N → E3) → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {K : ℝ}
    (hgK : ∀ x, g x ≤ K) (hpos : ∀ᵐ x, 0 < g x) :
    (N.factorial : ENNReal)⁻¹ * ∫⁻ x in S, ENNReal.ofReal (g x) =
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * ∫ x in S, g x) ∧
      0 < (N.factorial : ℝ)⁻¹ * ∫ x in S, g x := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  have hint : Integrable g (volume.restrict S) :=
    Integrable.of_bound hg.aestronglyMeasurable K (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgK x)
  have h1 : ENNReal.ofReal (∫ x in S, g x) = ∫⁻ x in S, ENNReal.ofReal (g x) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg0)
  have hlpos : 0 < ∫⁻ x in S, ENNReal.ofReal (g x) :=
    setLIntegral_pos (ENNReal.measurable_ofReal.comp hg).aemeasurable
      (hpos.mono fun x hx => ENNReal.ofReal_pos.mpr hx) hSpos
  have hIpos : 0 < ∫ x in S, g x := by
    rw [← h1] at hlpos; exact ENNReal.ofReal_pos.mp hlpos
  have hf : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  refine ⟨?_, mul_pos (inv_pos.mpr hf) hIpos⟩
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), h1, ENNReal.ofReal_inv_of_pos hf,
    ENNReal.ofReal_natCast]

/-! ### The algebraic family (frozen `RadialDensityInterval`) -/

lemma toNNReal_norm_sub (a b : E3) : (‖a - b‖).toNNReal = nndist a b := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (norm_nonneg _), coe_nndist, dist_eq_norm]

lemma configCubeRT (L : ℝ) (N : ℕ) : OAI.RadialTransition.configurationCube L N =
    Set.pi univ (fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc 0 L}) :=
  Set.ext fun x => by simp only [Set.mem_univ_pi]; exact Iff.rfl

lemma Zalg {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {L : ℝ} (hL : 0 < L) (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    (N.factorial : ENNReal)⁻¹ * ∫⁻ x in Set.pi univ (fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc 0 L}),
        ENNReal.ofReal (Real.exp (-β * OAI.RadialTransition.energy φ x)) =
      ENNReal.ofReal (OAI.RadialTransition.partition φ L N β) ∧
    0 < OAI.RadialTransition.partition φ L N β := by
  have hE : Continuous (fun x : Fin N → E3 => OAI.RadialTransition.energy φ x) := by
    unfold OAI.RadialTransition.energy
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      hφ.comp ((continuous_apply i).nndist (continuous_apply j))
  have h := bridge (volume_configBox_lt_top 0 L N) (volume_configBox_pos hL N)
    (g := fun x => Real.exp (-β * OAI.RadialTransition.energy φ x))
    (Real.continuous_exp.comp (continuous_const.mul hE)).measurable (fun x => (Real.exp_pos _).le)
    (K := Real.exp (β * B * N)) (fun x => Real.exp_le_exp.mpr (by nlinarith [hB N x]))
    (Eventually.of_forall fun x => Real.exp_pos _)
  rw [OAI.RadialTransition.partition, configCubeRT]
  exact h

lemma energyA (φ : NNReal → ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderA.Algebraic.energy (fun r => φ r.toNNReal) x = OAI.RadialTransition.energy φ x := by
  unfold ReaderA.Algebraic.energy OAI.RadialTransition.energy
  rw [ifSum]
  simp only [toNNReal_norm_sub]

lemma energyB (φ : NNReal → ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderB.P2.U (fun r => φ r.toNNReal) x = OAI.RadialTransition.energy φ x := by
  unfold ReaderB.P2.U OAI.RadialTransition.energy
  rw [pairSum (fun i j => φ (‖x i - x j‖).toNNReal)]
  simp only [toNNReal_norm_sub]

lemma energyC (φ : NNReal → ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderC.Algebraic.pairEnergy (fun r => φ r.toNNReal) N x = OAI.RadialTransition.energy φ x := by
  unfold ReaderC.Algebraic.pairEnergy OAI.RadialTransition.energy
  rw [ifSum]
  simp only [toNNReal_norm_sub]

lemma ZA {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderA.Algebraic.Z (fun r => φ r.toNNReal) L β N =
      ENNReal.ofReal (OAI.RadialTransition.partition φ L N β) := by
  rw [ReaderA.Algebraic.Z, if_neg hN]
  simp only [energyA]
  exact (Zalg hφ hB hL N hβ).1

lemma ZB {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderB.P2.Z (fun r => φ r.toNNReal) L N β =
      ENNReal.ofReal (OAI.RadialTransition.partition φ L N β) := by
  rw [ReaderB.P2.Z, if_neg hN]
  simp only [energyB]
  exact (Zalg hφ hB hL N hβ).1

lemma ZC {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderC.Algebraic.Z (fun r => φ r.toNNReal) L N β =
      ENNReal.ofReal (OAI.RadialTransition.partition φ L N β) := by
  rw [ReaderC.Algebraic.Z, if_neg hN]
  simp only [energyC]
  exact (Zalg hφ hB hL N hβ).1

def packRT (L : ℝ) : Set ℕ := {n : ℕ | ∃ X : Finset E3, X.card = n ∧
    (∀ x ∈ X, x ∈ OAI.RadialTransition.cube L) ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)}

lemma packA (L : ℝ) : ReaderA.Algebraic.packingCards L = packRT L :=
  Set.ext fun _ => ⟨fun ⟨X, h1, h2, h3⟩ => ⟨X, h3, fun _ hx => h1 hx, h2⟩,
    fun ⟨X, h3, h1, h2⟩ => ⟨X, fun x hx => h1 x hx, h2, h3⟩⟩

lemma packB (L : ℝ) : {k : ℕ | ∃ X : Finset E3, (↑X : Set E3) ⊆ ReaderB.P2.cube L ∧ X.card = k ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y} = packRT L :=
  Set.ext fun _ => ⟨fun ⟨X, h1, h3, h2⟩ => ⟨X, h3, fun _ hx => h1 hx, h2⟩,
    fun ⟨X, h3, h1, h2⟩ => ⟨X, fun x hx => h1 x hx, h3, h2⟩⟩

lemma packC (L : ℝ) : ReaderC.Algebraic.packSet L = packRT L :=
  Set.ext fun _ => ⟨fun ⟨X, h1, h3, h2⟩ => ⟨X, h3, fun x hx => h1 x hx, h2⟩,
    fun ⟨X, h3, h1, h2⟩ => ⟨X, fun x hx => h1 x hx, h3, h2⟩⟩

lemma packing_unique {p q : ℝ} (hp : OAI.RadialTransition.IsPackingDensity p) (M : ℝ → ℕ)
    (hM : ∀ L, 0 < L → M L = OAI.RadialTransition.packingNumber L)
    (hq : Tendsto (fun L : ℝ => (M L : ℝ) / L ^ 3) atTop (𝓝 q)) : q = p :=
  tendsto_nhds_unique (hq.congr' (by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [hM L hL])) hp

lemma decay_psi {φ : NNReal → ℝ} {C : ℝ} (h : OAI.RadialTransition.AlgebraicDecayWith φ C)
    {r : ℝ} (hr : 1 ≤ r) : |φ r.toNNReal| ≤ C * r ^ (-(3 : ℝ) - 1 / 32) := by
  have h1 : (1 : NNReal) ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; simpa using hr
  have := h _ h1
  rwa [Real.coe_toNNReal _ (by linarith)] at this

lemma left_nonneg {c η : ℝ} (hc : 0 < c) (h : Ioo (c - η) (c + η) ⊆ Ioi 0) : 0 ≤ c - η := by
  by_contra hneg'
  have hneg := not_le.mp hneg'
  have hm : (c - η) / 2 ∈ Ioo (c - η) (c + η) := ⟨by linarith, by linarith⟩
  have := h hm
  simp only [mem_Ioi] at this
  linarith

lemma feA {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ} (hg : OAI.RadialTransition.IsCanonicalFreeEnergy φ ρ g)
    {β : ℝ} (hβ : 0 < β) :
    ReaderA.Algebraic.FreeEnergyLimit (fun r => φ r.toNNReal) β ρ (-g β) := by
  refine ⟨?_, (hg β hβ).neg.congr' ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZA hφ hB hL hN hβ]
    exact ⟨(ENNReal.ofReal_pos.mpr (Zalg hφ hB hL _ hβ).2).ne', ENNReal.ofReal_ne_top⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZA hφ hB hL hN hβ, ENNReal.toReal_ofReal (Zalg hφ hB hL _ hβ).2.le]
    ring

lemma feB {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ} (hg : OAI.RadialTransition.IsCanonicalFreeEnergy φ ρ g)
    {β : ℝ} (hβ : 0 < β) :
    ReaderB.FreeEnergyLim (fun L N β => ReaderB.P2.Z (fun r => φ r.toNNReal) L N β) ρ β (g β) := by
  refine ⟨?_, (hg β hβ).congr' ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    try dsimp only
    rw [ZB hφ hB hL hN hβ]
    exact ⟨ENNReal.ofReal_pos.mpr (Zalg hφ hB hL _ hβ).2, ENNReal.ofReal_lt_top⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    try dsimp only
    rw [ZB hφ hB hL hN hβ, ENNReal.toReal_ofReal (Zalg hφ hB hL _ hβ).2.le]
    ring

lemma feC {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : OAI.RadialTransition.StableWith φ B)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ} (hg : OAI.RadialTransition.IsCanonicalFreeEnergy φ ρ g)
    {β : ℝ} (hβ : 0 < β) :
    ReaderC.Algebraic.FreeEnergyHas (fun r => φ r.toNNReal) β ρ (g β) := by
  refine ⟨?_, (hg β hβ).congr' ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZC hφ hB hL hN hβ]
    exact ⟨ENNReal.ofReal_pos.mpr (Zalg hφ hB hL _ hβ).2, ENNReal.ofReal_lt_top⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZC hφ hB hL hN hβ, ENNReal.toReal_ofReal (Zalg hφ hB hL _ hβ).2.le]
    ring

/-! ### Reader theorems, algebraic family -/

lemma isGreatest_A (L : ℝ) :
    IsGreatest (ReaderA.Algebraic.packingCards L) (OAI.RadialTransition.packingNumber L) := by
  rw [packA]; exact pack_isGreatest L

lemma uniqA {p q : ℝ} (hp : OAI.RadialTransition.IsPackingDensity p)
    (hq : ReaderA.Algebraic.IsPackingConstant q) : q = p := by
  obtain ⟨M, hM, ht⟩ := hq
  exact packing_unique hp M (fun L _ => (hM L).unique (isGreatest_A L)) ht

lemma uniqB {p q : ℝ} (hp : OAI.RadialTransition.IsPackingDensity p)
    (hq : ReaderB.P2.PackingLimit q) : q = p := by
  obtain ⟨M, hM, ht⟩ := hq
  refine packing_unique hp M (fun L hL => (hM L hL.le).unique ?_) ht
  rw [packB]; exact pack_isGreatest L

lemma goodA {φ : NNReal → ℝ} {B C : ℝ} (hbd : OAI.RadialTransition.IsBoundedPotential φ)
    (hcont : Continuous φ) (hB : 0 < B) (hC : 0 < C) (hstab : OAI.RadialTransition.StableWith φ B)
    (hdecay : OAI.RadialTransition.AlgebraicDecayWith φ C) :
    ReaderA.Algebraic.GoodPotential (fun r => φ r.toNNReal) B C := by
  obtain ⟨M, -, hM⟩ := hbd
  refine ⟨(hcont.comp continuous_real_toNNReal).continuousOn, ⟨M, fun r _ => hM _⟩, hB, hC,
    fun N x => ?_, fun r hr => decay_psi hdecay hr⟩
  rw [energyA]; have := hstab N x; linarith

lemma goodB {φ : NNReal → ℝ} {B C : ℝ} (hbd : OAI.RadialTransition.IsBoundedPotential φ)
    (hcont : Continuous φ) (hB : 0 < B) (hC : 0 < C) (hstab : OAI.RadialTransition.StableWith φ B)
    (hdecay : OAI.RadialTransition.AlgebraicDecayWith φ C) :
    ReaderB.P2.Good (fun r => φ r.toNNReal) B C := by
  obtain ⟨M, -, hM⟩ := hbd
  refine ⟨(hcont.comp continuous_real_toNNReal).continuousOn, ⟨M, fun r _ => hM _⟩, hB, hC,
    fun N x => ?_, fun r hr => ?_⟩
  · rw [energyB]; exact hstab N x
  · have e : (-(3 + 1 / 32) : ℝ) = -(3 : ℝ) - 1 / 32 := by ring
    rw [e]; exact decay_psi hdecay hr

lemma goodC {φ : NNReal → ℝ} {B C : ℝ} (hbd : OAI.RadialTransition.IsBoundedPotential φ)
    (hcont : Continuous φ) (hB : 0 < B) (hC : 0 < C) (hstab : OAI.RadialTransition.StableWith φ B)
    (hdecay : OAI.RadialTransition.AlgebraicDecayWith φ C) :
    ReaderC.Algebraic.BddContPot (fun r => φ r.toNNReal) ∧
      ReaderC.Algebraic.PrintedBounds (fun r => φ r.toNNReal) := by
  obtain ⟨M, -, hM⟩ := hbd
  refine ⟨⟨(hcont.comp continuous_real_toNNReal).continuousOn, ⟨M, fun r _ => hM _⟩⟩,
    B, C, hB, hC, fun N x => ?_, fun r hr => ?_⟩
  · rw [energyC]; exact hstab N x
  · have e : (-(3 + 1 / 32) : ℝ) = -(3 : ℝ) - 1 / 32 := by ring
    rw [e]; exact decay_psi hdecay hr

theorem closure_A_reading_packing : type_of% @ReaderA.Algebraic.reading_packing := by
  obtain ⟨p, -, -, -, -, -, -, hp, hpack, -⟩ := OAI.RadialTransition.densityInterval
  exact ⟨fun L => ⟨_, isGreatest_A L⟩, p,
    ⟨fun L => OAI.RadialTransition.packingNumber L, isGreatest_A, hpack⟩, hp⟩

theorem closure_A_reading_algebraic_main : type_of% @ReaderA.Algebraic.reading_algebraic_main := by
  obtain ⟨p, φ, B, C, η, βc, f, -, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, hsub, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  refine ⟨fun r => φ r.toNNReal, B, C, goodA hbd hcont hB hC hstab hdecay, fun p' hp' => ?_⟩
  obtain rfl : p' = p := uniqA hpack hp'
  refine ⟨η, hη, hsub, βc, hβc, fun ρ hρ => ?_⟩
  obtain ⟨hfe, dL, dR, h1, h2, h3, -⟩ := hall ρ hρ
  exact ⟨fun β => f β ρ, fun β hβ => feA hcont hstab (hsub hρ) hfe hβ, dL, dR, h1, h2, h3⟩

theorem closure_A_reading_algebraic_not_differentiable :
    type_of% @ReaderA.Algebraic.reading_algebraic_not_differentiable := by
  obtain ⟨p, φ, B, C, η, βc, f, -, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, hsub, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  refine ⟨fun r => φ r.toNNReal, B, C, goodA hbd hcont hB hC hstab hdecay, fun p' hp' => ?_⟩
  obtain rfl : p' = p := uniqA hpack hp'
  refine ⟨η, hη, hsub, βc, hβc, fun ρ hρ => ?_⟩
  obtain ⟨hfe, -, -, -, -, -, hnd⟩ := hall ρ hρ
  refine ⟨⟨fun β => f β ρ, fun β hβ => feA hcont hstab (hsub hρ) hfe hβ⟩, fun f' hf' => ?_⟩
  have heq : ∀ β, 0 < β → f' β = f β ρ := fun β hβ => by
    have := tendsto_nhds_unique (hf' β hβ).2 (feA hcont hstab (hsub hρ) hfe hβ).2
    linarith
  exact not_differentiableAt_congr_pos (by linarith [hβc.1]) heq hnd

theorem closure_A_reading_algebraic_fixed_density :
    type_of% @ReaderA.Algebraic.reading_algebraic_fixed_density := by
  obtain ⟨p, φ, B, C, η, βc, f, -, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, hsub, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  refine ⟨fun r => φ r.toNNReal, B, C, goodA hbd hcont hB hC hstab hdecay, fun p' hp' => ?_⟩
  obtain rfl : p' = p := uniqA hpack hp'
  have hρ : 5 * p' / 3 ∈ Ioo (5 * p' / 3 - η) (5 * p' / 3 + η) := ⟨by linarith, by linarith⟩
  obtain ⟨hfe, dL, dR, h1, h2, h3, -⟩ := hall _ hρ
  exact ⟨βc, hβc, fun β => f β (5 * p' / 3),
    fun β hβ => feA hcont hstab (hsub hρ) hfe hβ, dL, dR, h1, h2, h3⟩

theorem closure_B_readingPacking : type_of% @ReaderB.P2.readingPacking := by
  obtain ⟨p, -, -, -, -, -, -, hp, hpack, -⟩ := OAI.RadialTransition.densityInterval
  refine ⟨p, hp, fun L => OAI.RadialTransition.packingNumber L, fun L _ => ?_, hpack⟩
  unfold ReaderB.P2.IsMaxPacking; rw [packB]; exact pack_isGreatest L

/-- shared core of reader B's three algebraic theorems -/
lemma coreB (p' : ℝ) (hp' : ReaderB.P2.PackingLimit p') :
    ∃ (ph : ℝ → ℝ) (B C : ℝ), ReaderB.P2.Good ph B C ∧
      ∃ ε : ℝ, 0 < ε ∧ Ioo (5 * p' / 3 - ε) (5 * p' / 3 + ε) ⊆ Ioi 0 ∧
        ∃ βc : ℝ, βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
          ∀ ρ ∈ Ioo (5 * p' / 3 - ε) (5 * p' / 3 + ε),
            (∃ f : ℝ → ℝ, ReaderB.P2.IsFE ph ρ f) ∧
            ∀ f : ℝ → ℝ, ReaderB.P2.IsFE ph ρ f →
              ReaderB.StrictJump f βc ∧ ¬ DifferentiableAt ℝ f βc := by
  obtain ⟨p, φ, B, C, η, βc, f, -, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, hsub, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  obtain rfl : p' = p := uniqB hpack hp'
  refine ⟨fun r => φ r.toNNReal, B, C, goodB hbd hcont hB hC hstab hdecay, η, hη, hsub, βc, hβc,
    fun ρ hρ => ⟨⟨fun β => f β ρ, fun β hβ => feB hcont hstab (hsub hρ) (hall ρ hρ).1 hβ⟩,
      fun f' hf' => ?_⟩⟩
  obtain ⟨hfe, dL, dR, h1, h2, h3, hnd⟩ := hall ρ hρ
  have heq : ∀ β, 0 < β → f' β = f β ρ := fun β hβ =>
    tendsto_nhds_unique (hf' β hβ).2 (feB hcont hstab (hsub hρ) hfe hβ).2
  have hc : 0 < βc := by linarith [hβc.1]
  exact ⟨⟨dL, dR, hasDerivWithinAt_congr_pos hc heq h1, hasDerivWithinAt_congr_pos hc heq h2, h3⟩,
    not_differentiableAt_congr_pos hc heq hnd⟩

theorem closure_B_readingMain_P2 : type_of% @ReaderB.P2.readingMain := by
  intro p hp
  obtain ⟨ph, B, C, hg, ε, hε, hsub, βc, hβc, h⟩ := coreB p hp
  exact ⟨ph, B, C, hg, ε, hε, hsub, βc, hβc, fun ρ hρ =>
    ⟨(h ρ hρ).1, fun f hf => ((h ρ hρ).2 f hf).1⟩⟩

theorem closure_B_readingNotDifferentiable : type_of% @ReaderB.P2.readingNotDifferentiable := by
  intro p hp
  obtain ⟨ph, B, C, hg, ε, hε, hsub, βc, hβc, h⟩ := coreB p hp
  exact ⟨ph, B, C, hg, ε, hε, hsub, βc, hβc, fun ρ hρ =>
    ⟨(h ρ hρ).1, fun f hf => ((h ρ hρ).2 f hf).2⟩⟩

theorem closure_B_readingFixedDensity : type_of% @ReaderB.P2.readingFixedDensity := by
  intro p hp
  obtain ⟨ph, B, C, hg, ε, hε, -, βc, hβc, h⟩ := coreB p hp
  have hρ : 5 * p / 3 ∈ Ioo (5 * p / 3 - ε) (5 * p / 3 + ε) := ⟨by linarith, by linarith⟩
  exact ⟨ph, B, C, hg, βc, hβc, (h _ hρ).1, fun f hf => ((h _ hρ).2 f hf).1⟩

lemma isPackingLimit_C {p : ℝ} (hp : OAI.RadialTransition.IsPackingDensity p) :
    ReaderC.Algebraic.IsPackingLimit p :=
  ⟨fun L => OAI.RadialTransition.packingNumber L,
    fun L _ => by rw [packC]; exact pack_isGreatest L, hp⟩

theorem closure_C_lemma_packing : type_of% @ReaderC.Algebraic.lemma_packing := by
  obtain ⟨p, -, -, -, -, -, -, hp, hpack, -⟩ := OAI.RadialTransition.densityInterval
  exact ⟨p, hp, isPackingLimit_C hpack⟩

/-- shared core of reader C's algebraic theorems -/
lemma coreC : ∃ p : ℝ, 0 < p ∧ ReaderC.Algebraic.IsPackingLimit p ∧
    ∃ (φ : ℝ → ℝ) (η βc : ℝ) (f : ℝ → ℝ → ℝ),
      ReaderC.Algebraic.MainWitness φ (Ioo (5 * p / 3 - η) (5 * p / 3 + η)) βc f ∧
      0 < η ∧ ∀ ρ ∈ Ioo (5 * p / 3 - η) (5 * p / 3 + η),
        ¬ DifferentiableAt ℝ (fun β => f β ρ) βc := by
  obtain ⟨p, φ, B, C, η, βc, f, hp, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, hsub, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  obtain ⟨h1, h2⟩ := goodC hbd hcont hB hC hstab hdecay
  refine ⟨p, hp, isPackingLimit_C hpack, fun r => φ r.toNNReal, η, βc, f,
    ⟨h1, h2, ⟨_, _, left_nonneg (by linarith) hsub, by linarith, rfl⟩, hβc,
      fun ρ hρ β hβ => feC hcont hstab (hsub hρ) (hall ρ hρ).1 hβ, fun ρ hρ => ?_⟩,
    hη, fun ρ hρ => ?_⟩
  · obtain ⟨-, dL, dR, h1, h2, h3, -⟩ := hall ρ hρ
    exact ⟨dL, dR, h3, h1, h2⟩
  · obtain ⟨-, dL, dR, -, -, -, hnd⟩ := hall ρ hρ
    exact hnd

theorem closure_C_Algebraic_thm_main : type_of% @ReaderC.Algebraic.thm_main := by
  obtain ⟨p, -, hpl, φ, η, βc, f, hw, -, -⟩ := coreC
  exact ⟨p, hpl, φ, _, βc, f, hw, _, _, rfl, by ring⟩

theorem closure_C_Algebraic_nondiff_at_beta_c :
    type_of% @ReaderC.Algebraic.nondiff_at_beta_c := by
  obtain ⟨p, -, -, φ, η, βc, f, hw, -, hnd⟩ := coreC
  exact ⟨φ, _, βc, f, hw, hnd⟩

theorem closure_C_Algebraic_fixed_density : type_of% @ReaderC.Algebraic.fixed_density := by
  obtain ⟨p, -, hpl, φ, η, βc, f, ⟨h1, h2, -, hβc, hfe, hj⟩, hη, -⟩ := coreC
  have hρ : 5 * p / 3 ∈ Ioo (5 * p / 3 - η) (5 * p / 3 + η) := ⟨by linarith, by linarith⟩
  exact ⟨p, hpl, φ, h1, h2, βc, hβc, f, hfe _ hρ, hj _ hρ⟩

/-! ### The singularity family (frozen `ContinuumTransition`) -/

lemma rp_ne_bot (φ : ℝ → ℝ) (v : E3) : OAI.ContinuumTemperature.radialPotential φ v ≠ ⊥ := by
  unfold OAI.ContinuumTemperature.radialPotential; split_ifs <;> simp

lemma energyCT_ne_bot (φ : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) :
    OAI.ContinuumTemperature.energy φ x ≠ ⊥ :=
  ereal_sum_ne_bot _ _ fun _ _ => ereal_sum_ne_bot _ _ fun _ _ => rp_ne_bot _ _

/-- the real pair energy of a configuration without coincidences -/
noncomputable def realE (φ : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), φ ‖x i - x j‖

lemma energyCT_inj (φ : ℝ → ℝ) {N : ℕ} {x : Fin N → E3} (hx : Function.Injective x) :
    OAI.ContinuumTemperature.energy φ x = (realE φ x : EReal) := by
  unfold OAI.ContinuumTemperature.energy realE
  rw [← ereal_sum_coe]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ereal_sum_coe]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
  rw [OAI.ContinuumTemperature.radialPotential, if_neg (sub_ne_zero.mpr (hx.ne hij))]

lemma energyCT_noninj (φ : ℝ → ℝ) {N : ℕ} {x : Fin N → E3} (hx : ¬ Function.Injective x) :
    OAI.ContinuumTemperature.energy φ x = ⊤ := by
  have key : ∀ i j : Fin N, i < j → x i = x j → OAI.ContinuumTemperature.energy φ x = ⊤ := by
    intro i j hij hxij
    unfold OAI.ContinuumTemperature.energy
    refine ereal_sum_eq_top _ _ (fun k _ => ereal_sum_ne_bot _ _ fun l _ => rp_ne_bot _ _)
      (Finset.mem_univ i) ?_
    refine ereal_sum_eq_top _ _ (fun l _ => rp_ne_bot _ _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
    rw [OAI.ContinuumTemperature.radialPotential, if_pos (sub_eq_zero.mpr hxij)]
  simp only [Function.Injective, not_forall] at hx
  obtain ⟨i, j, h, hne⟩ := hx
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt h
  · exact key j i hlt h.symm

lemma boltz_inj (φ : ℝ → ℝ) (β : ℝ) {N : ℕ} {x : Fin N → E3} (hx : Function.Injective x) :
    OAI.ContinuumTemperature.boltzmann φ β x = Real.exp (-β * realE φ x) := by
  unfold OAI.ContinuumTemperature.boltzmann
  rw [energyCT_inj φ hx, if_neg (EReal.coe_ne_top _), EReal.toReal_coe]

lemma boltz_noninj (φ : ℝ → ℝ) (β : ℝ) {N : ℕ} {x : Fin N → E3} (hx : ¬ Function.Injective x) :
    OAI.ContinuumTemperature.boltzmann φ β x = 0 := by
  unfold OAI.ContinuumTemperature.boltzmann
  rw [if_pos (energyCT_noninj φ hx)]

lemma boltz_nonneg (φ : ℝ → ℝ) (β : ℝ) {N : ℕ} (x : Fin N → E3) :
    0 ≤ OAI.ContinuumTemperature.boltzmann φ β x := by
  unfold OAI.ContinuumTemperature.boltzmann
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma boltz_le {φ : ℝ → ℝ} {B : ℝ} (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {β : ℝ} (hβ : 0 < β) {N : ℕ} (x : Fin N → E3) :
    OAI.ContinuumTemperature.boltzmann φ β x ≤ Real.exp (β * B * N) := by
  by_cases hx : Function.Injective x
  · rw [boltz_inj φ β hx]
    have h := hB N x
    rw [energyCT_inj φ hx, EReal.coe_le_coe_iff] at h
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [boltz_noninj φ β hx]; exact (Real.exp_pos _).le

lemma boltz_meas {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ))
    (β : ℝ) (N : ℕ) :
    Measurable (fun x : Fin N → E3 => OAI.ContinuumTemperature.boltzmann φ β x) := by
  have hE : Measurable (fun x : Fin N → E3 => OAI.ContinuumTemperature.energy φ x) := by
    unfold OAI.ContinuumTemperature.energy
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  unfold OAI.ContinuumTemperature.boltzmann
  exact Measurable.ite (hE (measurableSet_singleton ⊤)) measurable_const
    (Real.measurable_exp.comp (measurable_const.mul (measurable_ereal_toReal.comp hE)))

lemma cubeSet (L : ℝ) (N : ℕ) :
    {x : Fin N → E3 | ∀ i, x i ∈ OAI.ContinuumTemperature.cube L} =
      Set.pi univ (fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc (-L / 2) (L / 2)}) :=
  Set.ext fun x => by simp only [Set.mem_univ_pi]; exact Iff.rfl

lemma Zsing {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    (N.factorial : ENNReal)⁻¹ * ∫⁻ x in Set.pi univ (fun _ : Fin N => {x : E3 | ∀ k, x k ∈ Icc (-L / 2) (L / 2)}),
        ENNReal.ofReal (OAI.ContinuumTemperature.boltzmann φ β x) =
      ENNReal.ofReal (OAI.ContinuumTemperature.partition φ β L N) ∧
    0 < OAI.ContinuumTemperature.partition φ β L N := by
  have h := bridge (volume_configBox_lt_top _ _ N) (volume_configBox_pos (by linarith : -L / 2 < L / 2) N)
    (boltz_meas hm β N) (boltz_nonneg φ β) (boltz_le hB hβ)
    (by filter_upwards [ae_injective N] with x hx; rw [boltz_inj φ β hx]; exact Real.exp_pos _)
  rw [OAI.ContinuumTemperature.partition, if_neg hN, one_div, cubeSet]
  exact h

lemma boltzA (φ : ℝ → ℝ) (β : ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderA.Singularity.boltzmann φ β x = ENNReal.ofReal (OAI.ContinuumTemperature.boltzmann φ β x) := by
  unfold ReaderA.Singularity.boltzmann
  split_ifs with hx
  · rw [boltz_inj φ β hx, ReaderA.Singularity.energy, ifSum]; rfl
  · rw [boltz_noninj φ β hx, ENNReal.ofReal_zero]

lemma UB (ph : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderB.P1.U ph x = OAI.ContinuumTemperature.energy ph x := by
  unfold ReaderB.P1.U OAI.ContinuumTemperature.energy
  exact pairSum (fun i j => ReaderB.P1.Phi ph (x i - x j))

lemma boltzB (ph : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {N : ℕ} (x : Fin N → E3) :
    ReaderB.P1.boltz ph β x = ENNReal.ofReal (OAI.ContinuumTemperature.boltzmann ph β x) := by
  unfold ReaderB.P1.boltz
  rw [UB]
  by_cases hx : Function.Injective x
  · rw [energyCT_inj ph hx, boltz_inj ph β hx, ← EReal.coe_neg, ← EReal.coe_mul, EReal.exp_coe]
  · have hneg : -(β : EReal) < 0 := by
      rw [← EReal.coe_neg]; exact EReal.coe_neg'.mpr (by linarith)
    rw [energyCT_noninj ph hx, boltz_noninj ph β hx, EReal.mul_top_of_neg hneg, EReal.exp_bot,
      ENNReal.ofReal_zero]

lemma pairC (φ : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) :
    ReaderC.Singularity.pairEnergy φ N x = OAI.ContinuumTemperature.energy φ x := by
  unfold ReaderC.Singularity.pairEnergy OAI.ContinuumTemperature.energy
  exact ifSum (fun i j => ReaderC.Singularity.Phi φ (x i - x j))

lemma cubeC (L : ℝ) : ReaderC.Singularity.cube L = {x : E3 | ∀ k, x k ∈ Icc (-L / 2) (L / 2)} := by
  rw [neg_div]; rfl

lemma ZsA {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderA.Singularity.Z φ L β N = ENNReal.ofReal (OAI.ContinuumTemperature.partition φ β L N) := by
  rw [ReaderA.Singularity.Z, if_neg hN]
  simp only [boltzA]
  exact (Zsing hm hB hL hN hβ).1

lemma ZsB {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderB.P1.Z φ L N β = ENNReal.ofReal (OAI.ContinuumTemperature.partition φ β L N) := by
  rw [ReaderB.P1.Z, if_neg hN]
  simp only [boltzB φ hβ]
  exact (Zsing hm hB hL hN hβ).1

lemma ZsC {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ReaderC.Singularity.Z φ L N β = ENNReal.ofReal (OAI.ContinuumTemperature.partition φ β L N) := by
  rw [ReaderC.Singularity.Z, if_neg hN, cubeC]
  simp only [pairC]
  exact (Zsing hm hB hL hN hβ).1

lemma locbdd {φ : ℝ → ℝ}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (φ '' Icc a b) ∧ BddBelow (φ '' Icc a b))
    {a b : ℝ} (ha : 0 < a) : ∃ K : ℝ, ∀ r ∈ Icc a b, |φ r| ≤ K := by
  by_cases hab : a ≤ b
  · obtain ⟨⟨U, hU⟩, ⟨D, hD⟩⟩ := h a b ha hab
    refine ⟨max |U| |D|, fun r hr => abs_le.mpr ⟨?_, ?_⟩⟩
    · have h1 := hD (mem_image_of_mem φ hr); have h2 := neg_abs_le D
      have h3 := le_max_right |U| |D|; linarith
    · have h1 := hU (mem_image_of_mem φ hr); have h2 := le_abs_self U
      have h3 := le_max_left |U| |D|; linarith
  · exact ⟨0, fun r hr => absurd (hr.1.trans hr.2) hab⟩

lemma meas_norm {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) :
    Measurable (fun x : E3 => φ ‖x‖) := by
  classical
  have : (fun x : E3 => φ ‖x‖) =
      fun x => if x = 0 then φ 0 else (OAI.ContinuumTemperature.radialPotential φ x).toReal := by
    funext x
    split_ifs with hx
    · rw [hx, norm_zero]
    · rw [OAI.ContinuumTemperature.radialPotential, if_neg hx, EReal.toReal_coe]
  rw [this]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_ereal_toReal.comp hm)

lemma zpow3 : (fun r : ℝ => r ^ (-3 : ℤ)) = fun r => (r ^ 3)⁻¹ :=
  funext fun r => by rw [zpow_neg]; norm_cast

lemma interval_inside {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) (hpos : I ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ Ioo a b ⊆ I := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x hx
  have hx0 : 0 < x := hpos hx
  have hδ0 : 0 < min ε x / 2 := div_pos (lt_min hε hx0) two_pos
  have hδε : min ε x / 2 < ε := by have := min_le_left ε x; linarith
  have hδx : min ε x / 2 < x := by have := min_le_right ε x; linarith
  refine ⟨x - min ε x / 2, x + min ε x / 2, by linarith, by linarith, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

lemma feSA {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {β ρ v : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (h : Tendsto (fun L : ℝ => L⁻¹ ^ 3 *
      Real.log (OAI.ContinuumTemperature.partition φ β L ⌊ρ * L ^ 3⌋₊)) atTop (𝓝 v)) :
    ReaderA.Singularity.FreeEnergyLimit φ β ρ v := by
  refine ⟨?_, h.congr' ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZsA hm hB hL hN hβ]
    exact ⟨(ENNReal.ofReal_pos.mpr (Zsing hm hB hL hN hβ).2).ne', ENNReal.ofReal_ne_top⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZsA hm hB hL hN hβ, ENNReal.toReal_ofReal (Zsing hm hB hL hN hβ).2.le, inv_pow]

lemma feSB {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {β ρ v : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (h : Tendsto (fun L : ℝ => L⁻¹ ^ 3 *
      Real.log (OAI.ContinuumTemperature.partition φ β L ⌊ρ * L ^ 3⌋₊)) atTop (𝓝 (-β * v))) :
    ReaderB.FreeEnergyLim (fun L N β => ReaderB.P1.Z φ L N β) ρ β v := by
  have hv : -(1 / β) * (-β * v) = v := by field_simp
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    try dsimp only
    rw [ZsB hm hB hL hN hβ]
    exact ⟨ENNReal.ofReal_pos.mpr (Zsing hm hB hL hN hβ).2, ENNReal.ofReal_lt_top⟩
  · rw [← hv]
    refine (h.const_mul (-(1 / β))).congr' ?_
    filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    try dsimp only
    rw [ZsB hm hB hL hN hβ, ENNReal.toReal_ofReal (Zsing hm hB hL hN hβ).2.le]
    field_simp

lemma feSC {φ : ℝ → ℝ} (hm : Measurable (OAI.ContinuumTemperature.radialPotential φ)) {B : ℝ}
    (hB : ∀ (N : ℕ) (x : Fin N → E3),
      ((-B * (N : ℝ) : ℝ) : EReal) ≤ OAI.ContinuumTemperature.energy φ x)
    {β ρ v : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (h : Tendsto (fun L : ℝ => L⁻¹ ^ 3 *
      Real.log (OAI.ContinuumTemperature.partition φ β L ⌊ρ * L ^ 3⌋₊)) atTop (𝓝 (-β * v))) :
    ReaderC.Singularity.FreeEnergyHas φ β ρ v := by
  have hv : -(1 / β) * (-β * v) = v := by field_simp
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZsC hm hB hL hN hβ]
    exact ⟨ENNReal.ofReal_pos.mpr (Zsing hm hB hL hN hβ).2, ENNReal.ofReal_lt_top⟩
  · rw [← hv]
    refine (h.const_mul (-(1 / β))).congr' ?_
    filter_upwards [eventually_floor ρ hρ] with L ⟨hL, hN⟩
    rw [ZsC hm hB hL hN hβ, ENNReal.toReal_ofReal (Zsing hm hB hL hN hβ).2.le, inv_pow]

theorem closure_A_reading_singularity_main :
    type_of% @ReaderA.Singularity.reading_singularity_main := by
  obtain ⟨φ, f, I, βc, hadm, hlittle, hfree, hIo, -, hIne, hIpos, hβc, hjump⟩ :=
    OAI.ContinuumTemperature.main_theorem
  obtain ⟨hm, hbdd, hcore, hattr, ⟨R, -, htail⟩, ⟨B, hB⟩⟩ := hadm
  obtain ⟨a, b, ha, hab, hsub⟩ := interval_inside hIo hIne hIpos
  refine ⟨φ, ⟨meas_norm hm, fun a b ha => locbdd hbdd ha, hcore, hattr,
      ⟨R, Integrable.lintegral_lt_top htail⟩, ⟨B, fun N x hx => ?_⟩⟩,
    by rw [← zpow3]; exact hlittle, a, b, ha.le, hab, βc, hβc, f,
    fun β hβ ρ hρ => feSA hm hB hβ hρ (hfree β ρ hβ hρ), fun ρ hρ => hjump ρ (hsub hρ)⟩
  have h := hB N x
  rw [energyCT_inj φ hx, EReal.coe_le_coe_iff] at h
  rw [ReaderA.Singularity.energy, ifSum]
  exact h

theorem closure_B_readingMain_P1 : type_of% @ReaderB.P1.readingMain := by
  obtain ⟨φ, f, I, βc, hadm, hlittle, hfree, hIo, -, hIne, hIpos, hβc, hjump⟩ :=
    OAI.ContinuumTemperature.main_theorem
  obtain ⟨hm, hbdd, hcore, hattr, ⟨R, hR, htail⟩, ⟨B, hB⟩⟩ := hadm
  obtain ⟨a, b, ha, hab, hsub⟩ := interval_inside hIo hIne hIpos
  refine ⟨φ, ⟨hm, fun a b ha _ => locbdd hbdd ha, hcore, hattr, ⟨R, hR, htail⟩,
      ⟨B, fun N x => ?_⟩⟩, by rw [← zpow3]; exact hlittle, a, b, ha, hab, βc, hβc,
    fun ρ hρ => ⟨fun β => f β ρ, fun β hβ => feSB hm hB hβ hρ (hfree β ρ hβ hρ)⟩,
    fun ρ hρ f' hf' => ?_⟩
  · rw [UB, ← neg_mul]; exact hB N x
  · obtain ⟨dL, dR, h1, h2, h3⟩ := hjump ρ (hsub hρ)
    have hρ0 : 0 < ρ := lt_trans ha hρ.1
    have heq : ∀ β, 0 < β → f' β = f β ρ := fun β hβ =>
      tendsto_nhds_unique (hf' β hβ).2 (feSB hm hB hβ hρ0 (hfree β ρ hβ hρ0)).2
    have hc : 0 < βc := by linarith [hβc.1]
    exact ⟨dL, dR, hasDerivWithinAt_congr_pos hc heq h1, hasDerivWithinAt_congr_pos hc heq h2, h3⟩

/-- shared core of reader C's singularity theorems -/
lemma coreCs : ∃ (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ),
    ReaderC.Singularity.MainWitness φ I βc f ∧
      ∀ ρ ∈ I, ¬ DifferentiableAt ℝ (fun β => f β ρ) βc := by
  obtain ⟨φ, f, I, βc, hadm, hlittle, hfree, hIo, -, hIne, hIpos, hβc, hjump⟩ :=
    OAI.ContinuumTemperature.main_theorem
  obtain ⟨hm, hbdd, hcore, hattr, ⟨R, hR, htail⟩, ⟨B, hB⟩⟩ := hadm
  obtain ⟨a, b, ha, hab, hsub⟩ := interval_inside hIo hIne hIpos
  refine ⟨φ, Ioo a b, βc, f, ⟨⟨hm, fun x hx => ?_, hcore, hattr, ⟨R, htail⟩, ⟨B, fun N x => ?_⟩⟩,
    by rw [← zpow3]; exact hlittle, ⟨a, b, ha.le, hab, rfl⟩, hβc,
    fun β hβ ρ hρ => feSC hm hB hβ hρ (hfree β ρ hβ hρ), fun ρ hρ => ?_⟩, fun ρ hρ => ?_⟩
  · have hx0 : 0 < x := hx
    obtain ⟨K, hK⟩ := locbdd hbdd (a := x / 2) (b := 2 * x) (by linarith)
    exact ⟨Icc (x / 2) (2 * x), Icc_mem_nhds (by linarith) (by linarith), K,
      fun r hr => hK r hr.1⟩
  · rw [pairC, ← neg_mul]; exact hB N x
  · obtain ⟨dL, dR, h1, h2, h3⟩ := hjump ρ (hsub hρ)
    exact ⟨dL, dR, h3, h1, h2⟩
  · obtain ⟨dL, dR, h1, h2, h3⟩ := hjump ρ (hsub hρ)
    exact not_differentiableAt_of_jump h1 h2 h3

theorem closure_C_Singularity_thm_main : type_of% @ReaderC.Singularity.thm_main := by
  obtain ⟨φ, I, βc, f, hw, -⟩ := coreCs
  exact ⟨φ, I, βc, f, hw⟩

theorem closure_C_Singularity_nondiff_at_beta_c :
    type_of% @ReaderC.Singularity.nondiff_at_beta_c := coreCs

/-! ### Audit of the frozen definitions (no junk values) -/

/-- `ContinuumTransition`: for every admissible potential the Bochner-integral partition function
is strictly positive (hence its integrand is integrable and `Real.log` is not at its junk point `0`)
at every `β > 0`, `L > 0` and every `N`. -/
theorem audit_CT_partition_pos (φ : ℝ → ℝ) (hadm : OAI.ContinuumTemperature.Admissible φ)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ) :
    0 < OAI.ContinuumTemperature.partition φ β L N := by
  obtain ⟨hm, -, -, -, -, ⟨B, hB⟩⟩ := hadm
  by_cases hN : N = 0
  · rw [OAI.ContinuumTemperature.partition, if_pos hN]; exact one_pos
  · exact (Zsing hm hB hL hN hβ).2

/-- `RadialDensityInterval`: for every continuous stable potential the Bochner-integral partition
function is strictly positive at every `β > 0`, `L > 0` and every `N` (so it is not the junk `0`
of a non-integrable integrand, and `Real.log` is faithful). -/
theorem audit_RT_partition_pos {φ : NNReal → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : OAI.RadialTransition.StableWith φ B) {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ) :
    0 < OAI.RadialTransition.partition φ L N β :=
  (Zalg hφ hB hL N hβ).2

/-- `RadialDensityInterval`: the `sSup` in `packingNumber` is a maximum (the set is bounded),
so `packingNumber L` is the printed `M_L` for every real `L`. -/
theorem audit_RT_packingNumber_isGreatest (L : ℝ) :
    IsGreatest (packRT L) (OAI.RadialTransition.packingNumber L) :=
  pack_isGreatest L

/-- `RadialDensityInterval.densityInterval` implies the statement of `RadialTransition.main`
(written here with `RadialDensityInterval`'s definitions, which are character-for-character the
definitions of `RadialTransition.lean`; the two modules declare the same names and cannot be
imported together). -/
theorem audit_densityInterval_implies_fixed_density :
    ∃ (p : ℝ) (φ : OAI.RadialTransition.Potential) (B C : ℝ) (f : ℝ → ℝ) (βc : ℝ),
      0 < p ∧ OAI.RadialTransition.IsPackingDensity p ∧
      OAI.RadialTransition.IsBoundedPotential φ ∧ Continuous φ ∧
      0 < B ∧ 0 < C ∧ OAI.RadialTransition.StableWith φ B ∧
      OAI.RadialTransition.AlgebraicDecayWith φ C ∧
      OAI.RadialTransition.IsCanonicalFreeEnergy φ (5*p/3) f ∧
      βc ∈ Icc (7/8:ℝ) (9/8) ∧ OAI.RadialTransition.StrictTemperatureCorner f βc := by
  obtain ⟨p, φ, B, C, η, βc, f, hp, hpack, hbd, hcont, hB, hC, hstab, hdecay, hη, -, hβc, hall⟩ :=
    OAI.RadialTransition.densityInterval
  have hρ : 5 * p / 3 ∈ Ioo (5 * p / 3 - η) (5 * p / 3 + η) := ⟨by linarith, by linarith⟩
  exact ⟨p, φ, B, C, fun β => f β (5 * p / 3), βc, hp, hpack, hbd, hcont, hB, hC, hstab, hdecay,
    (hall _ hρ).1, hβc, (hall _ hρ).2⟩

end ClosureRadial

#print axioms ClosureRadial.closure_A_reading_packing
#print axioms ClosureRadial.closure_A_reading_algebraic_main
#print axioms ClosureRadial.closure_A_reading_algebraic_not_differentiable
#print axioms ClosureRadial.closure_A_reading_algebraic_fixed_density
#print axioms ClosureRadial.closure_B_readingPacking
#print axioms ClosureRadial.closure_B_readingMain_P2
#print axioms ClosureRadial.closure_B_readingNotDifferentiable
#print axioms ClosureRadial.closure_B_readingFixedDensity
#print axioms ClosureRadial.closure_C_lemma_packing
#print axioms ClosureRadial.closure_C_Algebraic_thm_main
#print axioms ClosureRadial.closure_C_Algebraic_nondiff_at_beta_c
#print axioms ClosureRadial.closure_C_Algebraic_fixed_density
#print axioms ClosureRadial.closure_A_reading_singularity_main
#print axioms ClosureRadial.closure_B_readingMain_P1
#print axioms ClosureRadial.closure_C_Singularity_thm_main
#print axioms ClosureRadial.closure_C_Singularity_nondiff_at_beta_c
#print axioms ClosureRadial.audit_CT_partition_pos
#print axioms ClosureRadial.audit_RT_partition_pos
#print axioms ClosureRadial.audit_RT_packingNumber_isGreatest
#print axioms ClosureRadial.audit_densityInterval_implies_fixed_density
