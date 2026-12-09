import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannA
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BColl
import Closure.ATorus

/-!
# W10 `AClauseIII` (run 2026-12-09T1828Z, wave 3): reader A's clause (iii)

From a frozen solution `AdmissibleGlobal f₀ F` with a good representative `Ft` (measurable,
nonnegative, `Ft t =ᵐ F t` for `t ≥ 0`) and a datum representative `g₀ =ᵐ f₀`, reader A's
solution `FA t x v = Ft t (torusProjection x, v)` with datum `F0A x v = g₀ (torusProjection x, v)`
satisfies `ReaderBzA.ClauseIII F0A FA`: local mass, total momentum (with its integrability),
the energy inequality and the entropy inequality.

Local mass: an admissible `ψ(t,x)` gives the frozen `MassTest` `t x̄ ↦ χ t * ψ (t, rep x̄)`
(`massTest`); its lift is `χ t * ψ (t, y)` by periodicity, so its transport derivative at
`t ≥ 0` is `Dψ (t, rep x̄) (1, v)`. The frozen bulk integral is moved to reader A's space-time
(`measurePreserving_liftAST`), reassociated, and integrated in `v` first (Fubini):
`∫ Ft(t,x,v) Dψ(t,x)(1,v) dv = ρ ∂_tψ + Dψ(0, j)` wherever the fibers of `Ft` and `Ft • v`
are integrable, which holds for every `t ≥ 0` and a.e. `x` (frozen moments), hence a.e. on
`(volume|Ici 0) × μT` (`ae_eq_of_ae_slices`).
-/

noncomputable section

namespace ClosureBz.AClauseIII

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.ATorus
open scoped ENNReal

/-! ## General tools -/

theorem ae_eq_of_ae_slices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f g : α × β → ℝ}
    (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) : f =ᵐ[μ.prod ν] g := by
  have h1 := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hf.measurable_mk hg.measurable_mk)).2 ?_
    filter_upwards [h, h1, h2] with a ha h1a h2a
    filter_upwards [ha, h1a, h2a] with b hb h1b h2b
    rw [← h1b, ← h2b, hb]
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

theorem restrict_nonneg_eq : (volume : Measure SpaceTimePhase).restrict nonnegativeTimes =
    ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod (volume : Measure Phase) := by
  rw [nonnegativeTimes, ← Measure.restrict_univ (μ := (volume : Measure Phase)),
    Measure.prod_restrict]
  rfl

/-! ## Periodicity and the mass test -/

theorem repr_proj_eq_add_lat (y : ReaderBzA.E) :
    torusRepresentative (torusProjection y) = y + ReaderBzA.lat (fun i => -⌊y i⌋) := by
  ext i
  have h1 : (torusRepresentative (torusProjection y)) i = Int.fract (y i) := by
    simp [torusRepresentative, torusProjection]
  rw [h1]
  simp [ReaderBzA.lat, Int.fract, sub_eq_add_neg]

theorem psi_periodic {ψ : ℝ × ReaderBzA.E → ℝ}
    (hper : ∀ t, ReaderBzA.IsPeriodic (fun x => ψ (t, x)))
    (t : ℝ) (y : ReaderBzA.E) : ψ (t, torusRepresentative (torusProjection y)) = ψ (t, y) := by
  rw [repr_proj_eq_add_lat]
  exact hper t _ y

/-- The frozen mass test built from reader A's `ψ`. -/
def massFun (ψ : ℝ × ReaderBzA.E → ℝ) (t : ℝ) (x : Position) : ℝ :=
  ClosureBz.Test.chi t * ψ (t, torusRepresentative x)

theorem massFun_lift {ψ : ℝ × ReaderBzA.E → ℝ}
    (hper : ∀ t, ReaderBzA.IsPeriodic (fun x => ψ (t, x))) :
    (fun p : ℝ × Velocity => massFun ψ p.1 (torusProjection p.2)) =
      fun p => ClosureBz.Test.chi p.1 * ψ p := by
  funext p
  rw [massFun, psi_periodic hper]

def massTest (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) : MassTest where
  toFun := massFun ψ
  regular := by
    rw [massFun_lift hψ.2.1]
    exact (ClosureBz.Test.contDiff_chi.comp contDiff_fst).mul hψ.1
  compact_time := by
    obtain ⟨T, hT⟩ := hψ.2.2
    refine ⟨max |T| 2, lt_max_of_lt_right two_pos, fun t x h => ?_⟩
    simp only [massFun]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      rw [hT t _ (le_trans (le_abs_self T) (le_trans (le_max_left _ _) h.le)), mul_zero]
    · rw [abs_of_neg ht] at h
      rw [ClosureBz.Test.chi_eq_zero (by linarith [le_max_right |T| 2]), zero_mul]

theorem massTest_toFun_zero (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ)
    (x : Position) : (massTest ψ hψ).toFun 0 x = ψ (0, torusRepresentative x) := by
  show ClosureBz.Test.chi 0 * _ = _
  rw [ClosureBz.Test.chi_eq_one (by norm_num), one_mul]

theorem massTest_transport (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ)
    (t : ℝ) (ht : 0 ≤ t) (z : Phase) :
    (massTest ψ hψ).transportDerivative t z =
      fderiv ℝ ψ (t, torusRepresentative z.1) (1, z.2) := by
  show fderiv ℝ (fun p : ℝ × Velocity => massFun ψ p.1 (torusProjection p.2))
    (t, torusRepresentative z.1) (1, z.2) = _
  rw [massFun_lift hψ.2.1]
  have hev : (fun p : ℝ × Velocity => ClosureBz.Test.chi p.1 * ψ p)
      =ᶠ[nhds (t, torusRepresentative z.1)] ψ := by
    have hm : {p : ℝ × Velocity | -1 < p.1} ∈ nhds (t, torusRepresentative z.1) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (-1 : ℝ) < t; linarith)
    filter_upwards [hm] with p hp
    simp only [ClosureBz.Test.chi_eq_one hp.le, one_mul]
  rw [hev.fderiv_eq]

/-- A continuous function is bounded along `torusRepresentative` (whose range lies in a compact
cube). -/
theorem bound_rep {g : ReaderBzA.E → ℝ} (hg : Continuous g) :
    ∃ B : ℝ, ∀ x : Position, ‖g (torusRepresentative x)‖ ≤ B := by
  set K : Set ReaderBzA.E :=
    (WithLp.toLp 2) '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) with hKdef
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, fun x => hB _ ⟨ClosureBz.Torus.repX x, fun i _ =>
    Ico_subset_Icc_self (ClosureBz.Torus.repX_mem_cube x i (mem_univ i)), rfl⟩⟩

/-! ## The integrands -/

/-- Frozen-side integrand with `Ft`. -/
def Kf (Ft : Evolution) (ψ : ℝ × ReaderBzA.E → ℝ) (p : SpaceTimePhase) : ℝ :=
  Ft p.1 p.2 * fderiv ℝ ψ (p.1, torusRepresentative p.2.1) (1, p.2.2)

/-- Reader-side integrand on `((t, x), v)`. -/
def fK (Ft : Evolution) (ψ : ℝ × ReaderBzA.E → ℝ) (w : (ℝ × ReaderBzA.E) × ReaderBzA.E) : ℝ :=
  Ft w.1.1 (torusProjection w.1.2, w.2) * fderiv ℝ ψ w.1 (1, w.2)

/-- Reader A's space-time measure for local mass. -/
abbrev νA : Measure (ℝ × ReaderBzA.E) := ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzA.μT

theorem continuous_dpsi {ψ : ℝ × ReaderBzA.E → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Continuous (fun q : (ℝ × ReaderBzA.E) × (ℝ × ReaderBzA.E) => fderiv ℝ ψ q.1 q.2) :=
  hs.continuous_fderiv_apply (by simp)

theorem measurable_Kf {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    {ψ : ℝ × ReaderBzA.E → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) : Measurable (Kf Ft ψ) := by
  have hm : Measurable (fun p : SpaceTimePhase =>
      (((p.1, torusRepresentative p.2.1) : ℝ × ReaderBzA.E), ((1 : ℝ), p.2.2))) :=
    (measurable_fst.prodMk (measurable_reprA.comp measurable_snd.fst)).prodMk
      (measurable_const.prodMk measurable_snd.snd)
  exact hFm.mul ((continuous_dpsi hs).measurable.comp hm)

theorem measurable_FtA {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun w : (ℝ × ReaderBzA.E) × ReaderBzA.E => Ft w.1.1 (torusProjection w.1.2, w.2)) :=
  hFm.comp (measurable_fst.fst.prodMk ((measurable_projA.comp measurable_fst.snd).prodMk
    measurable_snd))

theorem measurable_fK {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    {ψ : ℝ × ReaderBzA.E → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) : Measurable (fK Ft ψ) := by
  have hm : Measurable (fun w : (ℝ × ReaderBzA.E) × ReaderBzA.E =>
      (w.1, ((1 : ℝ), w.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact (measurable_FtA hFm).mul ((continuous_dpsi hs).measurable.comp hm)

/-! ## Step 1: frozen integrand `=ᵐ Kf` on nonnegative times -/

section Steps

variable {f₀ : Density} {F : Evolution} {Ft : Evolution} {g₀ : Density}

theorem frozen_ae_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) :
    (fun p : SpaceTimePhase => F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2)
      =ᵐ[(volume : Measure SpaceTimePhase).restrict nonnegativeTimes] Kf Ft ψ := by
  have hmF : AEMeasurable
      (fun p : SpaceTimePhase => F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hA.local_mass_integrable (massTest ψ hψ)).aestronglyMeasurable.aemeasurable
  rw [restrict_nonneg_eq] at hmF ⊢
  refine ae_eq_of_ae_slices hmF (measurable_Kf hFm hψ.1).aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  filter_upwards [hFe t ht] with z hz
  simp only [Kf, massTest_transport ψ hψ t ht, hz]

/-! ## Step 2: transport to reader A's space-time, reassociation -/

theorem Kf_lift_ae (ψ : ℝ × ReaderBzA.E → ℝ) :
    (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => Kf Ft ψ (q.1, liftA q.2))
      =ᵐ[ReaderBzA.μST (Ici 0)] fun q => fK Ft ψ ((q.1, q.2.1), q.2.2) := by
  have h2 : ∀ᵐ q ∂(ReaderBzA.μST (Ici 0)), q.2.1 ∈ ReaderBzA.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_mem_cubeA)
  filter_upwards [h2] with q hq
  simp only [Kf, fK, liftA, repr_proj hq]

theorem integral_assoc (h : (ℝ × ReaderBzA.E) × ReaderBzA.E → ℝ) :
    (∫ q, h ((q.1, q.2.1), q.2.2) ∂(ReaderBzA.μST (Ici 0))) = ∫ w, h w ∂(νA.prod volume) := by
  have := (measurePreserving_prodAssoc ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))
    ReaderBzA.μT (volume : Measure ReaderBzA.E)).integral_comp'
    (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => h ((q.1, q.2.1), q.2.2))
  exact this.symm

theorem integrable_assoc {h : (ℝ × ReaderBzA.E) × ReaderBzA.E → ℝ}
    (hh : Integrable (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => h ((q.1, q.2.1), q.2.2))
      (ReaderBzA.μST (Ici 0))) : Integrable h (νA.prod volume) := by
  have e := (measurePreserving_prodAssoc ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))
    ReaderBzA.μT (volume : Measure ReaderBzA.E)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)
    (g := fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => h ((q.1, q.2.1), q.2.2))
  exact e.2 hh

theorem frozen_bulk_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) :
    (∫ p in nonnegativeTimes, F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2) =
      ∫ w, fK Ft ψ w ∂(νA.prod volume) := by
  have hmp := measurePreserving_liftAST (Ici (0 : ℝ))
  calc _ = ∫ p in nonnegativeTimes, Kf Ft ψ p := integral_congr_ae (frozen_ae_eq hA hFm hFe ψ hψ)
    _ = ∫ p, Kf Ft ψ p ∂(Measure.map (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => (q.1, liftA q.2))
          (ReaderBzA.μST (Ici 0))) := by rw [restrict_nonneg_eq, hmp.map_eq]
    _ = ∫ q, Kf Ft ψ (q.1, liftA q.2) ∂(ReaderBzA.μST (Ici 0)) :=
        integral_map hmp.measurable.aemeasurable (measurable_Kf hFm hψ.1).aestronglyMeasurable
    _ = ∫ q, fK Ft ψ ((q.1, q.2.1), q.2.2) ∂(ReaderBzA.μST (Ici 0)) :=
        integral_congr_ae (Kf_lift_ae ψ)
    _ = _ := integral_assoc (fK Ft ψ)

theorem integrable_fK (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) :
    Integrable (fK Ft ψ) (νA.prod volume) := by
  have hmp := measurePreserving_liftAST (Ici (0 : ℝ))
  have h1 : Integrable (Kf Ft ψ) ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hA.local_mass_integrable (massTest ψ hψ)).congr (frozen_ae_eq hA hFm hFe ψ hψ)
  rw [restrict_nonneg_eq, ← hmp.map_eq] at h1
  have h2 : Integrable (fun q : ℝ × (ReaderBzA.E × ReaderBzA.E) => Kf Ft ψ (q.1, liftA q.2))
      (ReaderBzA.μST (Ici 0)) :=
    (integrable_map_measure (measurable_Kf hFm hψ.1).aestronglyMeasurable
      hmp.measurable.aemeasurable).1 h1
  exact integrable_assoc (h2.congr (Kf_lift_ae ψ))

/-! ## Step 3: the velocity integral -/

theorem fiber_split (L : ℝ × ReaderBzA.E →L[ℝ] ℝ) {g : ReaderBzA.E → ℝ}
    (hg : Integrable g) (hgv : Integrable (fun v => g v • v)) :
    ∫ v, g v * L (1, v) = (∫ v, g v) * L (1, 0) + L (0, ∫ v, g v • v) := by
  set L' : ReaderBzA.E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ ReaderBzA.E) with hL'
  have e : ∀ v, g v * L (1, v) = g v * L (1, 0) + L' (g v • v) := by
    intro v
    have h1 : ((1 : ℝ), v) = (1, 0) + (0, v) := by simp
    have h2 : ((0 : ℝ), g v • v) = g v • ((0 : ℝ), v) := by simp
    rw [h1, map_add, hL', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h2,
      map_smul, smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_add (hg.mul_const _) (L'.integrable_comp hgv), integral_mul_const,
    L'.integral_comp_comm hgv]
  rfl

theorem integrable_Ft_of (hA : AdmissibleGlobal f₀ F) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (Ft t) :=
  (ClosureBz.Pieces.integrable_of_datum (hA.finite_each_time t ht)).congr (hFe t ht).symm

theorem integrable_Ftv_of (hA : AdmissibleGlobal f₀ F) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun z : Phase => Ft t z • z.2) := by
  refine (ClosureBz.Pieces.integrable_momentum_of_datum (hA.finite_each_time t ht)).congr ?_
  filter_upwards [hFe t ht] with z hz
  rw [hz]

theorem integrable_momA (hA : AdmissibleGlobal f₀ F) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : ReaderBzA.E × ReaderBzA.E => Ft t (torusProjection p.1, p.2) • p.2)
      ReaderBzA.μΩ :=
  (integrable_liftA_iff (fun z : Phase => Ft t z • z.2)).2 (integrable_Ftv_of hA hFe t ht)

theorem integrable_massA (hA : AdmissibleGlobal f₀ F) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun p : ReaderBzA.E × ReaderBzA.E => Ft t (torusProjection p.1, p.2))
      ReaderBzA.μΩ :=
  (integrable_liftA_iff (Ft t)).2 (integrable_Ft_of hA hFe t ht)

/-- Reader A's local-mass bulk integrand with `F := FA`. -/
def bulkA (Ft : Evolution) (ψ : ℝ × ReaderBzA.E → ℝ) (p : ℝ × ReaderBzA.E) : ℝ :=
  ReaderBzA.rho (fun t x v => Ft t (torusProjection x, v)) p.1 p.2 * fderiv ℝ ψ p (1, 0) +
    fderiv ℝ ψ p (0, ReaderBzA.jflux (fun t x v => Ft t (torusProjection x, v)) p.1 p.2)

theorem measurable_bulkA (hFm : Measurable (Function.uncurry Ft))
    {ψ : ℝ × ReaderBzA.E → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) : Measurable (bulkA Ft ψ) := by
  have hrho : Measurable (fun a : ℝ × ReaderBzA.E => ∫ v, Ft a.1 (torusProjection a.2, v)) :=
    ((measurable_FtA hFm).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ReaderBzA.E))).measurable
  have hj : Measurable (fun a : ℝ × ReaderBzA.E => ∫ v, Ft a.1 (torusProjection a.2, v) • v) :=
    (((measurable_FtA hFm).smul measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ReaderBzA.E))).measurable
  have hc := (continuous_dpsi hs).measurable
  have h1 : Measurable (fun a : ℝ × ReaderBzA.E => fderiv ℝ ψ a (1, 0)) :=
    hc.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable (fun a : ℝ × ReaderBzA.E =>
      fderiv ℝ ψ a (0, ∫ v, Ft a.1 (torusProjection a.2, v) • v)) :=
    hc.comp (measurable_id.prodMk (measurable_const.prodMk hj))
  exact (hrho.mul h1).add h2

theorem bulkA_ae_eq (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) :
    bulkA Ft ψ =ᵐ[νA] fun a => ∫ v, fK Ft ψ (a, v) := by
  have hint := (integrable_fK hA hFm hFe ψ hψ).integral_prod_left
  refine ae_eq_of_ae_slices (measurable_bulkA hFm hψ.1).aemeasurable
    hint.aestronglyMeasurable.aemeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht => ?_
  have h1 : Integrable (fun p : ReaderBzA.E × ReaderBzA.E => Ft t (torusProjection p.1, p.2))
      (ReaderBzA.μT.prod volume) := integrable_massA hA hFe t ht
  have h2 : Integrable (fun p : ReaderBzA.E × ReaderBzA.E => Ft t (torusProjection p.1, p.2) • p.2)
      (ReaderBzA.μT.prod volume) := integrable_momA hA hFe t ht
  filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with x hx1 hx2
  exact (fiber_split (fderiv ℝ ψ (t, x)) hx1 hx2).symm

/-! ## Step 4: the initial term -/

theorem integrable_g₀ (hA : AdmissibleGlobal f₀ F) (hgf : g₀ =ᵐ[volume] f₀) : Integrable g₀ :=
  (ClosureBz.Pieces.integrable_of_datum hA.datum).congr hgf.symm

theorem init_facts (hA : AdmissibleGlobal f₀ F) (hgf : g₀ =ᵐ[volume] f₀)
    (ψ : ℝ × ReaderBzA.E → ℝ) (hψ : ReaderBzA.AdmissibleTestTX ψ) :
    Integrable (fun x : ReaderBzA.E => (∫ v, g₀ (torusProjection x, v)) * ψ (0, x)) ReaderBzA.μT ∧
      (∫ x, (∫ v, g₀ (torusProjection x, v)) * ψ (0, x) ∂(ReaderBzA.μT)) =
        ∫ z, f₀ z * (massTest ψ hψ).toFun 0 z.1 := by
  set h : Phase → ℝ := fun z => g₀ z * ψ (0, torusRepresentative z.1) with hhdef
  have hJ : (fun p : ReaderBzA.E × ReaderBzA.E => g₀ (torusProjection p.1, p.2) * ψ (0, p.1)) =
      fun p => h (liftA p) := by
    funext p
    simp only [hhdef, liftA, psi_periodic hψ.2.1]
  obtain ⟨B, hB⟩ := bound_rep (g := fun y => ψ (0, y))
    (hψ.1.continuous.comp (continuous_const.prodMk continuous_id))
  have hh : Integrable h := by
    refine (integrable_g₀ hA hgf).mul_bdd (c := B) ?_ (Eventually.of_forall fun z => hB z.1)
    exact (hψ.1.continuous.measurable.comp
      (measurable_const.prodMk (measurable_reprA.comp measurable_fst))).aestronglyMeasurable
  have hJi : Integrable (fun p : ReaderBzA.E × ReaderBzA.E =>
      g₀ (torusProjection p.1, p.2) * ψ (0, p.1)) (ReaderBzA.μT.prod volume) := by
    rw [hJ]
    exact (integrable_liftA_iff h).2 hh
  have einit : (fun x : ReaderBzA.E => (∫ v, g₀ (torusProjection x, v)) * ψ (0, x)) =
      fun x => ∫ v, g₀ (torusProjection x, v) * ψ (0, x) := by
    funext x
    rw [integral_mul_const]
  refine ⟨?_, ?_⟩
  · rw [einit]
    exact hJi.integral_prod_left
  · rw [einit, ← integral_prod _ hJi]
    change (∫ p, g₀ (torusProjection p.1, p.2) * ψ (0, p.1) ∂(ReaderBzA.μΩ)) = _
    rw [hJ, integral_liftA h]
    refine integral_congr_ae ?_
    filter_upwards [hgf] with z hz
    simp only [hhdef, massTest_toFun_zero, hz]

/-! ## Local mass -/

theorem local_mass (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzA.LocalMass (fun x v => g₀ (torusProjection x, v))
      (fun t x v => Ft t (torusProjection x, v)) := by
  intro ψ hψ
  have hb := bulkA_ae_eq hA hFm hFe ψ hψ
  have hfK := integrable_fK hA hFm hFe ψ hψ
  obtain ⟨hi1, hi2⟩ := init_facts hA hgf ψ hψ
  have hbulkI : Integrable (bulkA Ft ψ) νA := hfK.integral_prod_left.congr hb.symm
  have hbulkE : (∫ p, bulkA Ft ψ p ∂νA) =
      ∫ p in nonnegativeTimes, F p.1 p.2 * (massTest ψ hψ).transportDerivative p.1 p.2 := by
    rw [integral_congr_ae hb, ← integral_prod _ hfK, frozen_bulk_eq hA hFm hFe ψ hψ]
  refine ⟨hbulkI, hi1, ?_⟩
  change (∫ p, bulkA Ft ψ p ∂νA) +
    (∫ x, (∫ v, g₀ (torusProjection x, v)) * ψ (0, x) ∂(ReaderBzA.μT)) = 0
  rw [hbulkE, hi2]
  exact hA.local_mass (massTest ψ hψ)

/-! ## Momentum, energy, entropy -/

theorem M_eq (v : ReaderBzA.E) : ReaderBzA.M v = maxwellian v := by
  unfold ReaderBzA.M maxwellian
  rw [Real.rpow_neg (by positivity)]

theorem momentum_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t : ℝ, 0 ≤ t →
      Integrable (fun p : ReaderBzA.E × ReaderBzA.E =>
          (fun t x v => Ft t (torusProjection x, v)) t p.1 p.2 • p.2) ReaderBzA.μΩ ∧
        (∫ p : ReaderBzA.E × ReaderBzA.E,
            (fun t x v => Ft t (torusProjection x, v)) t p.1 p.2 • p.2 ∂(ReaderBzA.μΩ)) =
          ∫ p : ReaderBzA.E × ReaderBzA.E,
            (fun x v => g₀ (torusProjection x, v)) p.1 p.2 • p.2 ∂(ReaderBzA.μΩ) := by
  intro t ht
  refine ⟨integrable_momA hA hFe t ht, ?_⟩
  have e1 : (∫ p : ReaderBzA.E × ReaderBzA.E, Ft t (torusProjection p.1, p.2) • p.2
      ∂(ReaderBzA.μΩ)) = momentum (Ft t) :=
    integral_liftA (fun z : Phase => Ft t z • z.2)
  have e2 : (∫ p : ReaderBzA.E × ReaderBzA.E, g₀ (torusProjection p.1, p.2) • p.2
      ∂(ReaderBzA.μΩ)) = momentum g₀ :=
    integral_liftA (fun z : Phase => g₀ z • z.2)
  have e3 : momentum (Ft t) = momentum (F t) := by
    unfold momentum
    refine integral_congr_ae ?_
    filter_upwards [hFe t ht] with z hz
    rw [hz]
  have e4 : momentum g₀ = momentum f₀ := by
    unfold momentum
    refine integral_congr_ae ?_
    filter_upwards [hgf] with z hz
    rw [hz]
  change (∫ p : ReaderBzA.E × ReaderBzA.E, Ft t (torusProjection p.1, p.2) • p.2
      ∂(ReaderBzA.μΩ)) = ∫ p : ReaderBzA.E × ReaderBzA.E, g₀ (torusProjection p.1, p.2) • p.2
      ∂(ReaderBzA.μΩ)
  rw [e1, e2, e3, e4]
  exact hA.momentum_conservation t ht

theorem ofReal_energy' {f g : Density} (hf : FiniteEntropyDatum f) (h : g =ᵐ[volume] f) :
    (∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2 * g z)) = ENNReal.ofReal (energy f) := by
  rw [energy, ofReal_integral_eq_lintegral_ofReal (ClosureBz.Pieces.integrable_energy_of_datum hf)
    (by filter_upwards [hf.1] with z hz; exact mul_nonneg (by positivity) hz)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

theorem energy_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t : ℝ, 0 ≤ t →
      (∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun t x v => Ft t (torusProjection x, v)) t p.1 p.2) ∂(ReaderBzA.μΩ)) ≤
        ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
          (‖p.2‖ ^ 2 * (fun x v => g₀ (torusProjection x, v)) p.1 p.2) ∂(ReaderBzA.μΩ) := by
  intro t ht
  have e1 : (∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
      (‖p.2‖ ^ 2 * Ft t (torusProjection p.1, p.2)) ∂(ReaderBzA.μΩ)) =
      ENNReal.ofReal (energy (F t)) := by
    rw [← ofReal_energy' (hA.finite_each_time t ht) (hFe t ht)]
    exact lintegral_liftA (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2 * Ft t z))
  have e2 : (∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
      (‖p.2‖ ^ 2 * g₀ (torusProjection p.1, p.2)) ∂(ReaderBzA.μΩ)) =
      ENNReal.ofReal (energy f₀) := by
    rw [← ofReal_energy' hA.datum hgf]
    exact lintegral_liftA (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2 * g₀ z))
  change (∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
      (‖p.2‖ ^ 2 * Ft t (torusProjection p.1, p.2)) ∂(ReaderBzA.μΩ)) ≤
    ∫⁻ p : ReaderBzA.E × ReaderBzA.E, ENNReal.ofReal
      (‖p.2‖ ^ 2 * g₀ (torusProjection p.1, p.2)) ∂(ReaderBzA.μΩ)
  rw [e1, e2]
  exact ENNReal.ofReal_le_ofReal (hA.energy_inequality t ht)

theorem HM_lift (h : Density) :
    ReaderBzA.HM (fun x v => h (torusProjection x, v)) =
      ∫⁻ z, ENNReal.ofReal (h z * Real.log (h z / maxwellian z.2) - h z + maxwellian z.2) := by
  unfold ReaderBzA.HM
  simp_rw [M_eq]
  exact lintegral_liftA
    (fun z : Phase => ENNReal.ofReal (h z * Real.log (h z / maxwellian z.2) - h z + maxwellian z.2))

theorem ofReal_relEnt {f g : Density} (hf : FiniteEntropyDatum f) (h : g =ᵐ[volume] f) :
    (∫⁻ z, ENNReal.ofReal (g z * Real.log (g z / maxwellian z.2) - g z + maxwellian z.2)) =
      ENNReal.ofReal (relativeEntropy f) := by
  rw [relativeEntropy, ofReal_integral_eq_lintegral_ofReal
    (ClosureBz.Pieces.integrable_relEnt_of_datum hf)
    (by filter_upwards [hf.1] with z hz; exact ClosureBz.Pieces.relEnt_integrand_nonneg hz z.2)]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

theorem dissIntegrand_eq (A B : ℝ) :
    ReaderBzA.dissIntegrand A B = extendedEntropyProduction A B := by
  unfold ReaderBzA.dissIntegrand extendedEntropyProduction
  by_cases h1 : 0 < A ∧ 0 < B
  · have h2 : ¬ (A = 0 ∧ B = 0) := fun h => by linarith [h.1, h1.1]
    simp only [h1, h2, and_self, ↓reduceIte]
  · by_cases h2 : A = 0 ∧ B = 0
    · obtain ⟨rfl, rfl⟩ := h2
      simp
    · simp only [h1, h2, ↓reduceIte]

theorem D_lift (h : Density) :
    ReaderBzA.D (fun x v => h (torusProjection x, v)) = entropyDissipation h := by
  have : SFinite ReaderBzA.σ := by unfold ReaderBzA.σ; infer_instance
  unfold ReaderBzA.D entropyDissipation
  rw [one_div]
  congr 1
  have hmp : MeasurePreserving
      (Prod.map torusRepresentative (id : ReaderBzA.E × (ReaderBzA.E × ReaderBzA.S2) → _))
      ((volume : Measure Position).prod
        ((volume : Measure ReaderBzA.E).prod ((volume : Measure ReaderBzA.E).prod ReaderBzA.σ)))
      (ReaderBzA.μT.prod
        ((volume : Measure ReaderBzA.E).prod ((volume : Measure ReaderBzA.E).prod ReaderBzA.σ))) :=
    measurePreserving_reprA.prod (MeasurePreserving.id _)
  have hemb : MeasurableEmbedding
      (Prod.map torusRepresentative (id : ReaderBzA.E × (ReaderBzA.E × ReaderBzA.S2) → _)) :=
    measurableEmbedding_reprA.prodMap MeasurableEmbedding.id
  rw [← hmp.lintegral_comp_emb hemb]
  refine lintegral_congr fun c => ?_
  simp only [Prod.map_fst, Prod.map_snd, id_eq, proj_repr]
  rw [dissIntegrand_eq]
  rfl

theorem entropy_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t : ℝ, 0 ≤ t →
      ReaderBzA.HM ((fun t x v => Ft t (torusProjection x, v)) t) +
          (∫⁻ s in Icc 0 t, ReaderBzA.D ((fun t x v => Ft t (torusProjection x, v)) s)) ≤
        ReaderBzA.HM (fun x v => g₀ (torusProjection x, v)) := by
  intro t ht
  beta_reduce
  rw [HM_lift, HM_lift, ofReal_relEnt (hA.finite_each_time t ht) (hFe t ht),
    ofReal_relEnt hA.datum hgf]
  have e : (∫⁻ s in Icc 0 t, ReaderBzA.D (fun x v => Ft s (torusProjection x, v))) =
      ∫⁻ s in Icc 0 t, entropyDissipation (F s) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [D_lift (Ft s), ClosureBz.entropyDissipation_congr_ae (hFe s hs.1)]
  rw [e]
  exact hA.entropy_inequality t ht

/-! ## The target -/

/-- Reader A's clause (iii) for `FA t x v = Ft t (torusProjection x, v)` and
`F0A x v = g₀ (torusProjection x, v)`. -/
theorem clauseIII (hA : AdmissibleGlobal f₀ F) (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzA.ClauseIII (fun x v => g₀ (torusProjection x, v))
      (fun t x v => Ft t (torusProjection x, v)) :=
  ⟨local_mass hA hFm hFe hgf, momentum_clause hA hFe hgf, energy_clause hA hFe hgf,
    entropy_clause hA hFe hgf⟩

end Steps

end ClosureBz.AClauseIII

#print axioms ClosureBz.AClauseIII.massTest
#print axioms ClosureBz.AClauseIII.massTest_transport
#print axioms ClosureBz.AClauseIII.frozen_bulk_eq
#print axioms ClosureBz.AClauseIII.integrable_fK
#print axioms ClosureBz.AClauseIII.bulkA_ae_eq
#print axioms ClosureBz.AClauseIII.init_facts
#print axioms ClosureBz.AClauseIII.local_mass
#print axioms ClosureBz.AClauseIII.momentum_clause
#print axioms ClosureBz.AClauseIII.energy_clause
#print axioms ClosureBz.AClauseIII.entropy_clause
#print axioms ClosureBz.AClauseIII.clauseIII
