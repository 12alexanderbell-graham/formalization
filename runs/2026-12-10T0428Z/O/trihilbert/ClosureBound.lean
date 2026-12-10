import Readings.trihilbert

/-! # Target O, family O90: the Finite truncations lemma, displayed bound `eq:elementary-bilinear` (run 2026-12-10T0428Z).

Row O90 recorded the bound `‖∫_{ε<|t|<R} |F(x+t,y) G(x,y+t)| dt/|t|‖_{3/2} ≤ 2 log(R/ε) ‖F‖_3 ‖G‖_3` as not closed
(not in OpenAI's library). It needs only Mathlib, and holds with exactly the stated constant:
* `ν = dt/|t|` on the annulus has total mass `M = 2 log(R/ε)` (`weight_le`: the two half-lines, `integral_inv`);
* Hölder in `t` for `ν` with exponents `3/2, 3`: `(∫ h dν)^{3/2} ≤ M^{1/2} ∫ h^{3/2} dν`;
* Tonelli, then Cauchy–Schwarz in `z` on `|F|^{3/2}`, `|G|^{3/2}` and translation invariance of Lebesgue measure on `ℝ²`:
  `∫ |F(z+(t,0))|^{3/2} |G(z+(0,t))|^{3/2} dz ≤ ‖F‖_3^{3/2} ‖G‖_3^{3/2}` for every `t`;
* so `∫ Φ^{3/2} ≤ M^{3/2} ‖F‖_3^{3/2} ‖G‖_3^{3/2}` (`core`).
The readers' `F, G` are arbitrary representatives (only a.e. strongly measurable); the slice argument of
`Closure.TriHilbertRep` (copied here) replaces them by measurable versions off one null set of points. Reader C writes
the inner integral as a real Bochner integral (`ofReal ∫ ≤ ∫⁻ ofReal`, junk `0` only helps) and the outer norm as the
explicit lintegral `lpNorm32`; readers A and B use `eLpNorm` with exponent `3/2`. No frozen or library statement is
used. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace TargetO.TriHilbertBound

/-! ## Slices of a.e.-equal functions (copied from `Closure.TriHilbertRep`) -/

theorem slice_ae {N : Set (ℝ × ℝ)} (hNm : MeasurableSet N) (hN0 : volume N = 0) (v : ℝ → ℝ × ℝ)
    (hv : Measurable v) : ∀ᵐ z : ℝ × ℝ, ∀ᵐ t : ℝ, z + v t ∉ N := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1 + v p.2 ∈ N} :=
    hNm.preimage (measurable_fst.add (hv.comp measurable_snd))
  have h0 : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) {p | p.1 + v p.2 ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hm]
    have : ∀ t : ℝ, (volume : Measure (ℝ × ℝ)) ((fun z => (z, t)) ⁻¹' {p : (ℝ × ℝ) × ℝ | p.1 + v p.2 ∈ N}) = 0 := by
      intro t
      show volume ((fun z => z + v t) ⁻¹' N) = 0
      rw [measure_preimage_add_right]; exact hN0
    exact (lintegral_congr this).trans lintegral_zero
  have hae : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)), p.1 + v p.2 ∉ N :=
    measure_eq_zero_iff_ae_notMem.1 h0
  exact Measure.ae_ae_of_ae_prod hae

theorem slice_eq {F F' : ℝ × ℝ → ℂ} (h : F =ᵐ[volume] F') (v : ℝ → ℝ × ℝ) (hv : Measurable v) :
    ∀ᵐ z : ℝ × ℝ, ∀ᵐ t : ℝ, F (z + v t) = F' (z + v t) := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  filter_upwards [slice_ae hNm hN0 v hv] with z hz
  filter_upwards [hz] with t ht
  by_contra hne
  exact ht (hsub hne)

/-- The weighted absolute truncation `Φ(z) = ∫_{t ∈ s} |F(x+t,y)| |G(x,y+t)| |t|⁻¹ dt` in `[0, ∞]`. -/
noncomputable def Phi (F G : ℝ × ℝ → ℂ) (s : Set ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t in s, ‖F (z.1 + t, z.2)‖ₑ * ‖G (z.1, z.2 + t)‖ₑ * ‖t‖ₑ⁻¹

theorem phi_ae {F G F' G' : ℝ × ℝ → ℂ} (hF : F =ᵐ[volume] F') (hG : G =ᵐ[volume] G') (s : Set ℝ) :
    Phi F G s =ᵐ[volume] Phi F' G' s := by
  filter_upwards [slice_eq hF (fun t => (t, 0)) (by fun_prop),
    slice_eq hG (fun t => (0, t)) (by fun_prop)] with z h1 h2
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h1, h2] with t e1 e2
  have p1 : z + (t, (0 : ℝ)) = (z.1 + t, z.2) := Prod.ext rfl (add_zero _)
  have p2 : z + ((0 : ℝ), t) = (z.1, z.2 + t) := Prod.ext (add_zero _) rfl
  rw [p1] at e1; rw [p2] at e2
  rw [e1, e2]

/-! ## The weight `dt/|t|` on the annulus has mass `2 log(R/ε)` -/

theorem half_pos {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    ∫⁻ t in Ioo ε R, ‖t‖ₑ⁻¹ = ENNReal.ofReal (Real.log (R / ε)) := by
  have hc : ∀ t ∈ Ioo ε R, ‖t‖ₑ⁻¹ = ENNReal.ofReal (t⁻¹) := by
    intro t ht
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos (hε.trans ht.1), ENNReal.ofReal_inv_of_pos (hε.trans ht.1)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_inv_of_pos hε (hε.trans hR)]
  · exact ((continuousOn_inv₀.mono fun t (ht : t ∈ Icc ε R) => (hε.trans_le ht.1).ne').integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.2 (hε.trans ht.1).le

theorem half_neg {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    ∫⁻ t in Ioo (-R) (-ε), ‖t‖ₑ⁻¹ = ENNReal.ofReal (Real.log (R / ε)) := by
  have hc : ∀ t ∈ Ioo (-R) (-ε), ‖t‖ₑ⁻¹ = ENNReal.ofReal (-t⁻¹) := by
    intro t ht
    have : 0 < -t := by linarith [ht.2]
    rw [Real.enorm_eq_ofReal_abs, abs_of_neg (by linarith [ht.2]), ← ENNReal.ofReal_inv_of_pos this, neg_inv]
  rw [setLIntegral_congr_fun measurableSet_Ioo hc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_neg, integral_inv_of_neg (by linarith) (by linarith), neg_div_neg_eq,
      ← Real.log_inv, inv_div]
  · exact ((continuousOn_inv₀.neg.mono fun t (ht : t ∈ Icc (-R) (-ε)) =>
      (show t < 0 by linarith [ht.2]).ne).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have : t < 0 := by linarith [ht.2]
    exact neg_nonneg.2 (inv_nonpos.2 this.le)

theorem weight_le {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    ∫⁻ t in ReaderA.annulus ε R, ‖t‖ₑ⁻¹ ≤ 2 * ENNReal.ofReal (Real.log (R / ε)) := by
  have hsub : ReaderA.annulus ε R ⊆ Ioo (-R) (-ε) ∪ Ioo ε R := by
    rintro t ⟨h1, h2⟩
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at h1 h2; exact Or.inr ⟨h1, h2⟩
    · rw [abs_of_neg h] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
  calc ∫⁻ t in ReaderA.annulus ε R, ‖t‖ₑ⁻¹ ≤ ∫⁻ t in Ioo (-R) (-ε) ∪ Ioo ε R, ‖t‖ₑ⁻¹ := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioo (-R) (-ε), ‖t‖ₑ⁻¹) + ∫⁻ t in Ioo ε R, ‖t‖ₑ⁻¹ := lintegral_union_le _ _ _
    _ = 2 * ENNReal.ofReal (Real.log (R / ε)) := by rw [half_neg hε hR, half_pos hε hR, two_mul]

/-! ## The core inequality (measurable inputs) -/

theorem alg (A B M : ℝ≥0∞) :
    (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * M * M ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
      M * A ^ (1 / 3 : ℝ) * B ^ (1 / 3 : ℝ) := by
  have h : M ^ (3 / 2 : ℝ) = M * M ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      ENNReal.rpow_one]
  rw [mul_assoc (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) M, ← h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, ENNReal.rpow_one]
  ring

theorem core {f g : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) {s : Set ℝ} :
    (∫⁻ z : ℝ × ℝ, (∫⁻ t in s, f (z.1 + t, z.2) * g (z.1, z.2 + t) * w t) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      (∫⁻ t in s, w t) * (∫⁻ z, f z ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * (∫⁻ z, g z ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
  set ν : Measure ℝ := (volume.restrict s).withDensity w with hν
  set M := ∫⁻ t in s, w t with hM
  have hνM : ν Set.univ = M := by rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set H : ℝ × ℝ → ℝ → ℝ≥0∞ := fun z t => f (z.1 + t, z.2) * g (z.1, z.2 + t) with hH
  have hHm : Measurable (Function.uncurry H) :=
    (hf.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  have hHz : ∀ z, Measurable (H z) := fun z => hHm.comp measurable_prodMk_left
  have hrepr : ∀ z, ∫⁻ t in s, f (z.1 + t, z.2) * g (z.1, z.2 + t) * w t = ∫⁻ t, H z t ∂ν := by
    intro z
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hw (hHz z)]
    congr 1; funext t; simp only [Pi.mul_apply, hH]; ring
  have hpq : Real.HolderConjugate (3 / 2) 3 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have step1 : ∀ z, (∫⁻ t, H z t ∂ν) ^ (3 / 2 : ℝ) ≤ (∫⁻ t, H z t ^ (3 / 2 : ℝ) ∂ν) * M ^ (1 / 2 : ℝ) := by
    intro z
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (f := H z) (g := fun _ => 1) (hHz z).aemeasurable
      aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hνM] at h
    calc (∫⁻ t, H z t ∂ν) ^ (3 / 2 : ℝ)
        ≤ ((∫⁻ t, H z t ^ (3 / 2 : ℝ) ∂ν) ^ (1 / (3 / 2) : ℝ) * M ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show (1 / (3 / 2) : ℝ) * (3 / 2) = 1 by norm_num, show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
            ENNReal.rpow_one]
  set A := ∫⁻ z, f z ^ (3 : ℝ)
  set B := ∫⁻ z, g z ^ (3 : ℝ)
  have inner : ∀ t : ℝ, ∫⁻ z, H z t ^ (3 / 2 : ℝ) ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
    intro t
    have e : ∀ z, H z t ^ (3 / 2 : ℝ) =
        ((fun z : ℝ × ℝ => f (z.1 + t, z.2) ^ (3 / 2 : ℝ)) * fun z : ℝ × ℝ => g (z.1, z.2 + t) ^ (3 / 2 : ℝ)) z := by
      intro z; rw [Pi.mul_apply]; simp only [hH]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp_rw [e]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
      ((hf.comp (show Measurable fun z : ℝ × ℝ => (z.1 + t, z.2) by fun_prop)).pow_const _).aemeasurable
      ((hg.comp (show Measurable fun z : ℝ × ℝ => (z.1, z.2 + t) by fun_prop)).pow_const _).aemeasurable).trans
      (le_of_eq ?_)
    have sq : ∀ x : ℝ≥0∞, (x ^ (3 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (3 : ℝ) := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    simp only [sq, Function.comp_apply]
    have t1 : ∫⁻ z : ℝ × ℝ, f (z.1 + t, z.2) ^ (3 : ℝ) = A := by
      have := lintegral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun z => f z ^ (3 : ℝ)) (t, 0)
      refine Eq.trans ?_ this
      congr 1; funext z; congr 2; exact Prod.ext rfl (add_zero _).symm
    have t2 : ∫⁻ z : ℝ × ℝ, g (z.1, z.2 + t) ^ (3 : ℝ) = B := by
      have := lintegral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun z => g z ^ (3 : ℝ)) (0, t)
      refine Eq.trans ?_ this
      congr 1; funext z; congr 2; exact Prod.ext (add_zero _).symm rfl
    rw [t1, t2]
  have total : ∫⁻ z : ℝ × ℝ, (∫⁻ t in s, f (z.1 + t, z.2) * g (z.1, z.2 + t) * w t) ^ (3 / 2 : ℝ) ≤
      A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * M * M ^ (1 / 2 : ℝ) := by
    simp_rw [hrepr]
    calc ∫⁻ z, (∫⁻ t, H z t ∂ν) ^ (3 / 2 : ℝ)
        ≤ ∫⁻ z, (∫⁻ t, H z t ^ (3 / 2 : ℝ) ∂ν) * M ^ (1 / 2 : ℝ) := lintegral_mono step1
      _ = (∫⁻ z, ∫⁻ t, H z t ^ (3 / 2 : ℝ) ∂ν) * M ^ (1 / 2 : ℝ) :=
          lintegral_mul_const _ (Measurable.lintegral_prod_right (hHm.pow_const _))
      _ = (∫⁻ t, (∫⁻ z, H z t ^ (3 / 2 : ℝ)) ∂ν) * M ^ (1 / 2 : ℝ) := by
          rw [lintegral_lintegral_swap (hHm.pow_const _).aemeasurable]
      _ ≤ (∫⁻ _ : ℝ, A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ∂ν) * M ^ (1 / 2 : ℝ) := by
          gcongr with t; exact inner t
      _ = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * M * M ^ (1 / 2 : ℝ) := by rw [lintegral_const, hνM]
  exact (ENNReal.rpow_le_rpow total (by norm_num)).trans_eq (alg A B M)

/-! ## The bound for arbitrary representatives -/

theorem eLpNorm3 {F : ℝ × ℝ → ℂ} (hF : StronglyMeasurable F) :
    (∫⁻ z, ‖F z‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = eLpNorm F 3 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
  norm_num

theorem phi_meas {F G : ℝ × ℝ → ℂ} (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) (s : Set ℝ) :
    Measurable (Phi F G s) := by
  unfold Phi
  refine Measurable.lintegral_prod_right ?_
  exact ((hF.measurable.enorm.comp (by fun_prop)).mul (hG.measurable.enorm.comp (by fun_prop))).mul
    (measurable_enorm.inv.comp measurable_snd)

theorem main_bound {F G : ℝ × ℝ → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) {ε R : ℝ}
    (hε : 0 < ε) (hR : ε < R) :
    AEMeasurable (Phi F G (ReaderA.annulus ε R)) volume ∧
    (∫⁻ z, Phi F G (ReaderA.annulus ε R) z ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
      2 * ENNReal.ofReal (Real.log (R / ε)) * eLpNorm F 3 volume * eLpNorm G 3 volume := by
  set F' := hF.aestronglyMeasurable.mk F
  set G' := hG.aestronglyMeasurable.mk G
  have hF' : StronglyMeasurable F' := hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hG' : StronglyMeasurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hae := phi_ae hF.aestronglyMeasurable.ae_eq_mk hG.aestronglyMeasurable.ae_eq_mk (ReaderA.annulus ε R)
  refine ⟨(phi_meas hF' hG' _).aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae (hae.mono fun z hz => by rw [hz]), eLpNorm_congr_ae hF.aestronglyMeasurable.ae_eq_mk,
    eLpNorm_congr_ae hG.aestronglyMeasurable.ae_eq_mk, ← eLpNorm3 hF', ← eLpNorm3 hG']
  refine (core hF'.measurable.enorm hG'.measurable.enorm measurable_enorm.inv).trans ?_
  gcongr
  exact weight_le hε hR

theorem eLpNorm_32 (f : ℝ × ℝ → ℝ≥0∞) (hf : AEMeasurable f volume) (p : ℝ≥0∞) (hp : p.toReal = 3 / 2) :
    eLpNorm f p volume = (∫⁻ z, f z ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpt : p ≠ ⊤ := by intro h; rw [h] at hp; norm_num at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable, hp]
  simp only [enorm_eq_self]
  norm_num

/-! ## Closures -/

theorem closure_A_bound : type_of% @ReaderA.reading_finite_truncations_bound := by
  intro F G hF hG ε R hε hR
  have e : (fun q : ℝ × ℝ => ∫⁻ t in ReaderA.annulus ε R, ‖F (q.1 + t, q.2) * G (q.1, q.2 + t)‖ₑ / ‖t‖ₑ) =
      Phi F G (ReaderA.annulus ε R) := by
    funext q; unfold Phi; congr 1; funext t; rw [enorm_mul, div_eq_mul_inv]
  rw [e]
  obtain ⟨hm, hb⟩ := main_bound hF hG hε hR
  rw [eLpNorm_32 _ hm _ (by norm_num)]
  exact hb

theorem closure_B_bound : type_of% @ReaderB.readingElementaryBilinear := by
  intro F G hF hG ε R hε hR
  have e : ReaderB.Babs ε R F G = Phi F G (ReaderA.annulus ε R) := by
    funext q; unfold ReaderB.Babs Phi
    refine setLIntegral_congr_fun ((measurableSet_lt measurable_const measurable_abs).inter
      (measurableSet_lt measurable_abs measurable_const)) fun t ht => ?_
    have ht0 : 0 < |t| := hε.trans ht.1
    rw [one_div, ENNReal.ofReal_inv_of_pos ht0, ← Real.enorm_eq_ofReal_abs]
  rw [e]
  obtain ⟨hm, hb⟩ := main_bound hF hG hε hR
  unfold ReaderB.p32
  rw [eLpNorm_32 _ hm _ (by rw [ENNReal.toReal_ofReal (by norm_num)])]
  exact hb

theorem closure_C_bound : type_of% @ReaderC.reading_trihilbert_finite_trunc_c := by
  intro F G hF hG ε R hε hR
  have hs : MeasurableSet (ReaderC.truncSet ε R) :=
    (measurableSet_lt measurable_const measurable_abs).inter (measurableSet_lt measurable_abs measurable_const)
  have pt : ∀ z : ℝ × ℝ, ENNReal.ofReal
      (∫ t in ReaderC.truncSet ε R, ‖F (z.1 + t, z.2) * G (z.1, z.2 + t)‖ * |t|⁻¹) ≤
        Phi F G (ReaderA.annulus ε R) z := by
    intro z
    by_cases hi : Integrable (fun t => ‖F (z.1 + t, z.2) * G (z.1, z.2 + t)‖ * |t|⁻¹)
        (volume.restrict (ReaderC.truncSet ε R))
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => by positivity)]
      refine le_of_eq (setLIntegral_congr_fun hs fun t ht => ?_)
      have ht0 : 0 < |t| := hε.trans ht.1
      rw [ENNReal.ofReal_mul (by positivity), norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
        ofReal_norm, ofReal_norm, ENNReal.ofReal_inv_of_pos ht0, ← Real.enorm_eq_ofReal_abs]
    · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le
  obtain ⟨-, hb⟩ := main_bound hF hG hε hR
  unfold ReaderC.lpNorm32
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine le_trans ?_ hb
  gcongr with z
  exact pt z

end TargetO.TriHilbertBound

#print axioms TargetO.TriHilbertBound.closure_A_bound
#print axioms TargetO.TriHilbertBound.closure_B_bound
#print axioms TargetO.TriHilbertBound.closure_C_bound
