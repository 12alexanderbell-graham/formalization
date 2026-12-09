import Mathlib

/-!
# S4: the sphere average of `|⟪u, ω⟫|` on `S²`

For `u : EuclideanSpace ℝ (Fin 3)` and the surface measure `σ = volume.toSphere` on the unit
sphere (Mathlib's `Measure.toSphere`, normalised so that `σ s = 3 · vol(Ioo 0 1 • s)`):

* `toSphere_univ_fin_three`      : `σ univ = 4π`;
* `lintegral_abs_inner_sphere`   : `∫⁻ ω, ofReal |⟪u, ω⟫| ∂σ = ofReal (2π‖u‖)`;
* `integral_abs_inner_sphere`    : `∫ ω, |⟪u, ω⟫| ∂σ = 2π‖u‖`.

Route (Gaussian / polar coordinates). Put `G(x) = |⟪u, x⟫| e^{-‖x‖²}` on `ℝ³`.
* polar coordinates (`measurePreserving_homeomorphUnitSphereProd`) and Tonelli give
  `∫⁻ G = (∫⁻_{S²} |⟪u, ω⟫| dσ) · ∫₀^∞ r³ e^{-r²} dr = (∫⁻_{S²} |⟪u, ω⟫| dσ) · 1/2` (`polar`,
  `radial_moment`, via the Gamma-function integral);
* a reflection `R` with `R (‖u‖ e₂) = u` is a measure-preserving linear isometry, so
  `∫⁻ G = ‖u‖ ∫ |x₂| e^{-‖x‖²} dx` (`rot`), and on `Fin 3 → ℝ` the integrand is a product of
  one-variable factors: `√π · √π · ∫ |t| e^{-t²} dt = π · 1` (`cart`).
Hence `∫_{S²} |⟪u, ω⟫| dσ = 2π‖u‖`.
-/

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace ClosureBz

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Total mass of the sphere measure on `S²`. -/
theorem toSphere_univ_fin_three :
    (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The radial Gaussian moment `∫₀^∞ r³ e^{-r²} dr = 1/2`, in `volumeIoiPow 2` form. -/
theorem radial_moment :
    ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * exp (-r.1 ^ 2)) ∂(Measure.volumeIoiPow 2)
      = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun a : ℝ => ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (a * exp (-a ^ 2)))]
  have hcongr : ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (a * exp (-a ^ 2))
      = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (3 : ℝ) * exp (-1 * a ^ (2 : ℝ))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
    have ha' : (0 : ℝ) ≤ a := le_of_lt ha
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      rpow_natCast, rpow_natCast, neg_one_mul]
    ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
    congr 1
    rw [one_rpow, show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two]
    norm_num
  · exact integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : (0 : ℝ) ≤ a := le_of_lt ha
    positivity

/-- `∫ |t| e^{-t²} dt = 1`. -/
theorem integral_abs_mul_gaussian : ∫ t : ℝ, |t| * exp (-1 * t ^ 2) = 1 := by
  have h1 : ∫ t : ℝ, |t| * exp (-1 * t ^ 2) = ∫ t : ℝ, (fun s : ℝ => s * exp (-1 * s ^ 2)) |t| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp [sq_abs]
  rw [h1, integral_comp_abs (f := fun s : ℝ => s * exp (-1 * s ^ 2))]
  have h2 : ∫ s in Ioi (0 : ℝ), s * exp (-1 * s ^ 2)
      = ∫ s in Ioi (0 : ℝ), s ^ (1 : ℝ) * exp (-1 * s ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num), one_rpow,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]
  norm_num

/-- The one-dimensional factors of `|x₂| e^{-‖x‖²}` on `Fin 3 → ℝ`. -/
noncomputable def fac (i : Fin 3) (t : ℝ) : ℝ := (if i = 2 then |t| else 1) * exp (-1 * t ^ 2)

theorem fac_integrable (i : Fin 3) : Integrable (fac i) := by
  by_cases hi : i = 2
  · have : fac i = fun t => ‖t * exp (-1 * t ^ 2)‖ := by
      funext t; simp [fac, hi, norm_mul, abs_of_pos (exp_pos _)]
    rw [this]; exact (integrable_mul_exp_neg_mul_sq one_pos).norm
  · have : fac i = fun t => exp (-1 * t ^ 2) := by funext t; simp [fac, hi]
    rw [this]; exact integrable_exp_neg_mul_sq one_pos

theorem fac_integral (i : Fin 3) : ∫ t, fac i t = if i = 2 then 1 else √π := by
  by_cases hi : i = 2
  · simp only [fac, hi, ite_true]; exact integral_abs_mul_gaussian
  · simp only [fac, hi, ite_false, one_mul]; rw [integral_gaussian]; simp

/-- `∫_{ℝ³} |x₂| e^{-‖x‖²} dx = π`. -/
theorem cart : ∫⁻ y : E3, ENNReal.ofReal (|y 2| * exp (-‖y‖ ^ 2)) = ENNReal.ofReal π := by
  have hH : ∀ y : E3, |y 2| * exp (-‖y‖ ^ 2) = ∏ i, fac i (y i) := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq, Fin.prod_univ_three, Fin.sum_univ_three]
    simp only [fac]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true,
      one_mul]
    rw [show -(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = -1 * y 0 ^ 2 + -1 * y 1 ^ 2 + -1 * y 2 ^ 2 by ring,
      exp_add, exp_add]
    ring
  have hint : Integrable (fun x : Fin 3 → ℝ => ∏ i, fac i (x i)) :=
    Integrable.fintype_prod (fun i => fac_integrable i)
  have hval : ∫ x : Fin 3 → ℝ, ∏ i, fac i (x i) = π := by
    rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three, fac_integral, fac_integral,
      fac_integral]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true,
      mul_one]
    exact Real.mul_self_sqrt pi_pos.le
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have key := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x : Fin 3 → ℝ => ENNReal.ofReal (∏ i, fac i (x i)))
  calc ∫⁻ y : E3, ENNReal.ofReal (|y 2| * exp (-‖y‖ ^ 2))
      = ∫⁻ y : E3, ENNReal.ofReal (∏ i, fac i (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm y) i)) := by
        refine lintegral_congr (fun y => ?_)
        rw [hH]; rfl
    _ = ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (∏ i, fac i (x i)) := key
    _ = ENNReal.ofReal π := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint, hval]
        refine Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => ?_))
        simp only [fac]; split_ifs <;> positivity

/-- Rotation to `‖u‖ e₂`: `∫_{ℝ³} |⟪u,x⟫| e^{-‖x‖²} dx = π‖u‖`. -/
theorem rot (u : E3) :
    ∫⁻ x : E3, ENNReal.ofReal (|inner ℝ u x| * exp (-‖x‖ ^ 2)) = ENNReal.ofReal (‖u‖ * π) := by
  set v : E3 := ‖u‖ • EuclideanSpace.single 2 (1 : ℝ) with hvdef
  have hv : ‖v‖ = ‖u‖ := by simp [v, norm_smul]
  set R : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (v - u))ᗮ.reflection with hRdef
  have hR : R v = u := Submodule.reflection_sub hv
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  rw [← hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
    (fun x : E3 => ENNReal.ofReal (|inner ℝ u x| * exp (-‖x‖ ^ 2)))]
  have hpt : ∀ a : E3, ENNReal.ofReal (|inner ℝ u (R a)| * exp (-‖R a‖ ^ 2))
      = ENNReal.ofReal ‖u‖ * ENNReal.ofReal (|a 2| * exp (-‖a‖ ^ 2)) := by
    intro a
    rw [show inner ℝ u (R a) = inner ℝ v a by rw [← hR, R.inner_map_map], R.norm_map,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    simp [v, inner_smul_left, EuclideanSpace.inner_single_left, abs_mul]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cart, ← ENNReal.ofReal_mul (norm_nonneg _)]

/-- Polar coordinates + Tonelli: `∫⁻ |⟪u,x⟫| e^{-‖x‖²} dx = (∫⁻_{S²} |⟪u,ω⟫| dσ) · 1/2`. -/
theorem polar (u : E3) :
    ∫⁻ x : E3, ENNReal.ofReal (|inner ℝ u x| * exp (-‖x‖ ^ 2))
      = (∫⁻ ω : sphere (0 : E3) 1, ENNReal.ofReal |inner ℝ u (ω : E3)|
          ∂((volume : Measure E3).toSphere)) * ENNReal.ofReal (1 / 2) := by
  set F : E3 → ℝ≥0∞ := fun x => ENNReal.ofReal (|inner ℝ u x| * exp (-‖x‖ ^ 2)) with hF
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  calc ∫⁻ x : E3, F x
      = ∫⁻ x in ({0}ᶜ : Set E3), F x := by rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set E3), F x ∂((volume : Measure E3).comap (↑)) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl F).symm
    _ = ∫⁻ p, F ((homeomorphUnitSphereProd E3).symm p : E3)
          ∂(((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow (3 - 1))) := by
        rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        simp only [Homeomorph.symm_apply_apply]
    _ = ∫⁻ p : sphere (0 : E3) 1 × Ioi (0 : ℝ),
          ENNReal.ofReal |inner ℝ u (p.1 : E3)| * ENNReal.ofReal (p.2.1 * exp (-p.2.1 ^ 2))
          ∂(((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow 2)) := by
        refine lintegral_congr (fun p => ?_)
        have hr : (0 : ℝ) < p.2.1 := p.2.2
        have hω : ‖(p.1 : E3)‖ = 1 := by simp
        simp only [hF, homeomorphUnitSphereProd_symm_apply_coe, inner_smul_right, norm_smul,
          hω, mul_one, Real.norm_eq_abs, abs_of_pos hr, abs_mul]
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1; ring
    _ = _ := by
        rw [lintegral_prod_mul (f := fun ω : sphere (0 : E3) 1 => ENNReal.ofReal |inner ℝ u (ω : E3)|)
          (g := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 * exp (-r.1 ^ 2))) (by fun_prop)
          (by fun_prop), radial_moment]

/-- **S4 (lintegral form).** `∫⁻_{S²} |⟪u, ω⟫| dσ(ω) = 2π‖u‖`. -/
theorem lintegral_abs_inner_sphere (u : EuclideanSpace ℝ (Fin 3)) :
    ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal |inner ℝ u (ω : EuclideanSpace ℝ (Fin 3))|
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      = ENNReal.ofReal (2 * Real.pi * ‖u‖) := by
  have h := polar u
  rw [rot] at h
  set I := ∫⁻ ω : sphere (0 : E3) 1, ENNReal.ofReal |inner ℝ u (ω : E3)|
    ∂((volume : Measure E3).toSphere)
  calc I = I * ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ = ENNReal.ofReal (‖u‖ * π) * ENNReal.ofReal 2 := by rw [h]
    _ = ENNReal.ofReal (2 * π * ‖u‖) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **S4.** `∫_{S²} |⟪u, ω⟫| dσ(ω) = 2π‖u‖`, with `σ = volume.toSphere` on the unit sphere of
`EuclideanSpace ℝ (Fin 3)` (total mass `4π`, `toSphere_univ_fin_three`). -/
theorem integral_abs_inner_sphere (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        |inner ℝ u (ω : EuclideanSpace ℝ (Fin 3))|
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
      = 2 * Real.pi * ‖u‖ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (by fun_prop), lintegral_abs_inner_sphere, ENNReal.toReal_ofReal (by positivity)]

/-- Real-valued total mass: `σ.real univ = 4π`. -/
theorem toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  rw [measureReal_def, toSphere_univ_fin_three, ENNReal.toReal_ofReal (by positivity)]

end ClosureBz

#print axioms ClosureBz.toSphere_univ_fin_three
#print axioms ClosureBz.toSphere_real_univ_fin_three
#print axioms ClosureBz.lintegral_abs_inner_sphere
#print axioms ClosureBz.integral_abs_inner_sphere
