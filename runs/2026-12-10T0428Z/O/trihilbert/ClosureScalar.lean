import Readings.trihilbert
import Closure.TriHilbert
import Closure.TriHilbertBound

/-! # Target O, family O90: the scalar endpoint-uniform bound for `Λ_{ε,R}`, closed from Theorem 1.1
(run 2026-12-10T0428Z).

Readers A, B, C state `|Λ_{ε,R}(G₀,G₁,G₂)| ≤ C ‖G₀‖₃ ‖G₁‖₃ ‖G₂‖₃` for `0 < ε < R` (reader A adds absolute
integrability of the integrand on `ε < |a+b+c| < R`; reader B assumes it; reader C uses the Bochner integral).
They follow from Theorem 1.1 (closed in `Closure.TriHilbert` from the frozen `main_estimate`), with its constant:

* the change of variables `Ψ((x,y),t) = (a,b,c) = (-y, x+y+t, -x)` (determinant one, `a+b+c = t`) is measure
  preserving from `(ℝ×ℝ)×ℝ` to `ℝ×(ℝ×ℝ)` (`mp_Psi`: a swap and re-association, then a skew product over `y ↦ -y`
  whose fibre maps `(x,t) ↦ (x+y+t, -x)` are shears, swaps, translations and reflections) and bijective;
* it turns the integrand into `K((x,y),t) = H(x,y) F(x+t,y) G(x,y+t) / t` with `F(u,v) = G₀(-v, u+v)`,
  `G(u,v) = G₁(u+v, -u)`, `H(x,y) = G₂(-x,-y)`, and the region into `ℝ² × {ε < |t| < R}`; `F, G, H` have the
  `L^3` norms of `G₀, G₁, G₂` (measure-preserving linear maps of `ℝ²`);
* absolute integrability: Tonelli, then Hölder (`3`, `3/2`) against the elementary bound
  `‖∫_{ε<|t|<R} |F(x+t,y) G(x,y+t)| dt/|t|‖_{3/2} ≤ 2 log(R/ε) ‖F‖₃ ‖G‖₃` (`Closure.TriHilbertBound.main_bound`);
* Fubini: `Λ_{ε,R} = ∫ H · B_{ε,R}(F,G)`, so `|Λ| ≤ ∫ |H| B_*(F,G) ≤ ‖H‖₃ ‖B_*(F,G)‖_{3/2} ≤ C ‖F‖₃ ‖G‖₃ ‖H‖₃`.

Measurability: the readers' `G_i` are arbitrary representatives; the integrand is a.e. strongly measurable on
`(ℝ×ℝ)×ℝ` because `F(x+t,y)` and `G(x,y+t)` are compositions with measure-preserving shears.
The scalar principal values stay open. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace TargetO.TriHilbertScalar

/-! ## Measure-preserving maps -/

theorem mp_L : MeasurePreserving (fun q : ℝ × ℝ => (-q.2, q.1 + q.2))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp
    ((measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
  convert h using 1
  funext q
  simp [add_comm]

theorem mp_L' : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + q.2, -q.1))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
      (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)))
  convert h using 1
  funext q
  rfl

theorem mp_N : MeasurePreserving (fun q : ℝ × ℝ => (-q.1, -q.2))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- The fibre map `(x,t) ↦ (x+y+t, -x)`. -/
theorem mp_fib (y : ℝ) : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + y + q.2, -q.1))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) y).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp mp_L'
  convert h using 1
  funext q
  simp only [Function.comp_apply, Prod.map_apply, id]
  congr 1
  ring

/-- `Ψ((x,y),t) = (-y, (x+y+t, -x))`. -/
theorem mp_Psi : MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (-p.1.2, (p.1.1 + p.1.2 + p.2, -p.1.1)))
    (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 : MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (p.1.2, (p.1.1, p.2)))
      (((volume : Measure ℝ).prod volume).prod volume) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).comp
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod
        (MeasurePreserving.id (volume : Measure ℝ)))
  have h2 : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => (-p.1, (p.2.1 + p.1 + p.2.2, -p.2.1)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).skew_product
      (g := fun (y : ℝ) (q : ℝ × ℝ) => (q.1 + y + q.2, -q.1)) (by fun_prop) (ae_of_all _ fun y => (mp_fib y).map_eq)
  have h := h2.comp h1
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod]
  convert h using 1
  funext p
  simp only [Function.comp_apply]

/-- The shear `(z,t) ↦ (z + w t, t)` of `(ℝ×ℝ)×ℝ`. -/
theorem mp_shear (w : ℝ → ℝ × ℝ) (hw : Measurable w) :
    MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => (p.1 + w p.2, p.2))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
  have h1 : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2 + w p.1))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun t z => z + w t) (by fun_prop)
      (ae_of_all _ fun t => (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (w t)).map_eq)
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

/-- `Ψ` as a measurable equivalence. -/
def Psi : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ where
  toFun p := (-p.1.2, (p.1.1 + p.1.2 + p.2, -p.1.1))
  invFun v := ((-v.2.2, -v.1), v.1 + v.2.1 + v.2.2)
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [neg_neg] ; ring
  right_inv v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [neg_neg] ; ring
  measurable_toFun := (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (-p.1.2, (p.1.1 + p.1.2 + p.2, -p.1.1)))
  measurable_invFun := (by fun_prop : Measurable fun v : ℝ × ℝ × ℝ => ((-v.2.2, -v.1), v.1 + v.2.1 + v.2.2))

theorem mp_Psie : MeasurePreserving Psi (volume : Measure ((ℝ × ℝ) × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) :=
  mp_Psi

/-! ## Hölder with exponents `3` and `3/2` -/

theorem holder {f g : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    ∫⁻ z, f z * g z ≤ (∫⁻ z, f z ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * (∫⁻ z, g z ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate 3 (3 / 2) := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
  refine h.trans_eq ?_
  norm_num

theorem eLpNorm3 {H : ℝ × ℝ → ℂ} (hH : AEStronglyMeasurable H volume) :
    (∫⁻ z, ‖H z‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = eLpNorm H 3 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hH]
  norm_num

/-! ## The transported integrand -/

/-- `K((x,y),t) = H(x,y) · F(x+t,y) G(x,y+t) / t`. -/
noncomputable def K (F G H : ℝ × ℝ → ℂ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  H p.1 * (F (p.1.1 + p.2, p.1.2) * G (p.1.1, p.1.2 + p.2) / (p.2 : ℂ))

noncomputable def F0 (G₀ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun q => G₀ (-q.2, q.1 + q.2)
noncomputable def F1 (G₁ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun q => G₁ (q.1 + q.2, -q.1)
noncomputable def F2 (G₂ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ := fun q => G₂ (-q.1, -q.2)

theorem tri_Psi (G₀ G₁ G₂ : ℝ × ℝ → ℂ) (p : (ℝ × ℝ) × ℝ) :
    ReaderA.triIntegrand G₀ G₁ G₂ (Psi p) = K (F0 G₀) (F1 G₁) (F2 G₂) p := by
  obtain ⟨⟨x, y⟩, t⟩ := p
  have e1 : x + t + y = x + y + t := by ring
  have e2 : x + (y + t) = x + y + t := by ring
  have e3 : -y + (x + y + t) + -x = t := by ring
  show G₀ (-y, x + y + t) * G₁ (x + y + t, -x) * G₂ (-x, -y) / (((-y + (x + y + t) + -x : ℝ)) : ℂ) =
    G₂ (-x, -y) * (G₀ (-y, x + t + y) * G₁ (x + (y + t), -x) / (t : ℂ))
  rw [e1, e2, e3]
  ring

theorem pre_Psi (ε R : ℝ) : Psi ⁻¹' ReaderA.triRegion ε R = univ ×ˢ ReaderA.annulus ε R := by
  ext ⟨⟨x, y⟩, t⟩
  have e3 : -y + (x + y + t) + -x = t := by ring
  show (ε < |-y + (x + y + t) + -x| ∧ |-y + (x + y + t) + -x| < R) ↔ (True ∧ (ε < |t| ∧ |t| < R))
  rw [e3, true_and]

theorem vol_restrict (A : Set ℝ) :
    (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (univ ×ˢ A) =
      (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem aesm_shift {F : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) (w : ℝ → ℝ × ℝ) (hw : Measurable w) :
    AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => F (p.1 + w p.2))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) :=
  (hF.comp_fst (ν := (volume : Measure ℝ))).comp_measurePreserving (mp_shear w hw)

theorem aesm_K {F G H : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume)
    (hH : AEStronglyMeasurable H volume) :
    AEStronglyMeasurable (K F G H) ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
  have h1 := aesm_shift hF (fun t => (t, 0)) (by fun_prop)
  have h2 := aesm_shift hG (fun t => (0, t)) (by fun_prop)
  have h3 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => H p.1)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := hH.comp_fst
  have h4 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => ((p.2 : ℂ))⁻¹)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) :=
    (Measurable.aestronglyMeasurable (by fun_prop))
  have e : K F G H = fun p => H p.1 * (F (p.1 + (p.2, 0)) * G (p.1 + (0, p.2)) * ((p.2 : ℂ))⁻¹) := by
    funext p
    unfold K
    have p1 : p.1 + (p.2, (0 : ℝ)) = (p.1.1 + p.2, p.1.2) := Prod.ext rfl (add_zero _)
    have p2 : p.1 + ((0 : ℝ), p.2) = (p.1.1, p.1.2 + p.2) := Prod.ext (add_zero _) rfl
    rw [p1, p2, div_eq_mul_inv]
  rw [e]
  exact h3.mul ((h1.mul h2).mul h4)

theorem enorm_ofReal (t : ℝ) : ‖(t : ℂ)‖ₑ = ‖t‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-! ## The core estimate -/

theorem core {G₀ G₁ G₂ : ℝ × ℝ → ℂ} (h₀ : MemLp G₀ 3 volume) (h₁ : MemLp G₁ 3 volume) (h₂ : MemLp G₂ 3 volume)
    (C : ℝ≥0) (hC : ReaderB.MaximalBound C) (hBm : ∀ F G : ℝ × ℝ → ℂ, MemLp F 3 volume → MemLp G 3 volume →
      AEMeasurable (ReaderB.Bstar F G) volume)
    {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    IntegrableOn (ReaderA.triIntegrand G₀ G₁ G₂) (ReaderA.triRegion ε R) ∧
      ‖ReaderA.Lambda ε R G₀ G₁ G₂‖ₑ ≤
        (C : ℝ≥0∞) * eLpNorm G₀ 3 volume * eLpNorm G₁ 3 volume * eLpNorm G₂ 3 volume := by
  set A := ReaderA.annulus ε R
  set F := F0 G₀
  set G := F1 G₁
  set H := F2 G₂
  have hF : MemLp F 3 volume := h₀.comp_measurePreserving mp_L
  have hG : MemLp G 3 volume := h₁.comp_measurePreserving mp_L'
  have hH : MemLp H 3 volume := h₂.comp_measurePreserving mp_N
  have nF : eLpNorm F 3 volume = eLpNorm G₀ 3 volume := eLpNorm_comp_measurePreserving h₀.aestronglyMeasurable mp_L
  have nG : eLpNorm G 3 volume = eLpNorm G₁ 3 volume := eLpNorm_comp_measurePreserving h₁.aestronglyMeasurable mp_L'
  have nH : eLpNorm H 3 volume = eLpNorm G₂ 3 volume := eLpNorm_comp_measurePreserving h₂.aestronglyMeasurable mp_N
  have hcomp : ReaderA.triIntegrand G₀ G₁ G₂ ∘ Psi = K F G H := funext (tri_Psi G₀ G₁ G₂)
  -- transport to `(ℝ×ℝ)×ℝ`
  have hint_iff : IntegrableOn (ReaderA.triIntegrand G₀ G₁ G₂) (ReaderA.triRegion ε R) ↔
      Integrable (K F G H) ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    rw [← mp_Psie.integrableOn_comp_preimage Psi.measurableEmbedding, hcomp, pre_Psi, IntegrableOn,
      vol_restrict]
  have hLam : ReaderA.Lambda ε R G₀ G₁ G₂ =
      ∫ p, K F G H p ∂((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    unfold ReaderA.Lambda
    rw [← mp_Psie.setIntegral_preimage_emb Psi.measurableEmbedding, pre_Psi, vol_restrict]
    exact integral_congr_ae (ae_of_all _ fun p => tri_Psi G₀ G₁ G₂ p)
  -- measurability
  have hKm : AEStronglyMeasurable (K F G H)
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    have := (aesm_K hF.aestronglyMeasurable hG.aestronglyMeasurable hH.aestronglyMeasurable).restrict (s := univ ×ˢ A)
    rwa [← Measure.volume_eq_prod, vol_restrict] at this
  -- the slice integrals
  have slice_abs : ∀ z : ℝ × ℝ, ∫⁻ t, ‖K F G H (z, t)‖ₑ ∂((volume : Measure ℝ).restrict A) ≤
      ‖H z‖ₑ * TargetO.TriHilbertBound.Phi F G A z := by
    intro z
    unfold TargetO.TriHilbertBound.Phi K
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_mono fun t => ?_
    show ‖H z * (F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ))‖ₑ ≤ _
    rw [enorm_mul]
    gcongr
    by_cases ht : t = 0
    · simp [ht]
    · rw [div_eq_mul_inv, enorm_mul, enorm_mul, enorm_inv (Complex.ofReal_ne_zero.2 ht), enorm_ofReal]
  obtain ⟨hPm, hPb⟩ := TargetO.TriHilbertBound.main_bound hF hG hε hR
  have hHm : AEMeasurable (fun z => ‖H z‖ₑ) volume := hH.aestronglyMeasurable.enorm
  have fin : ∫⁻ z, ‖H z‖ₑ * TargetO.TriHilbertBound.Phi F G A z < ⊤ := by
    refine (holder hHm hPm).trans_lt ?_
    rw [eLpNorm3 hH.aestronglyMeasurable]
    refine ENNReal.mul_lt_top hH.eLpNorm_lt_top (hPb.trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      hF.eLpNorm_lt_top) hG.eLpNorm_lt_top
  have hK : Integrable (K F G H) ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    refine ⟨hKm, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hKm.enorm]
    exact (lintegral_mono slice_abs).trans_lt fin
  refine ⟨hint_iff.2 hK, ?_⟩
  -- Fubini and the maximal bound
  have hslice : ∀ z : ℝ × ℝ, ∫ t, K F G H (z, t) ∂((volume : Measure ℝ).restrict A) =
      H z * ReaderB.Btrunc ε R F G z := by
    intro z
    show ∫ t in A, H z * (F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ)) = H z * ReaderB.Btrunc ε R F G z
    rw [integral_const_mul]
    rfl
  have hBstar : ∀ z, ‖ReaderB.Btrunc ε R F G z‖ₑ ≤ ReaderB.Bstar F G z := fun z =>
    le_iSup₂_of_le ε R (le_iSup_of_le ⟨hε, hR⟩ le_rfl)
  have hB := hC F G hF hG
  unfold ReaderB.p32 at hB
  rw [TargetO.TriHilbertBound.eLpNorm_32 _ (hBm F G hF hG) _ (by rw [ENNReal.toReal_ofReal (by norm_num)])] at hB
  rw [hLam, integral_prod _ hK]
  simp_rw [hslice]
  calc ‖∫ z, H z * ReaderB.Btrunc ε R F G z‖ₑ
      ≤ ∫⁻ z, ‖H z * ReaderB.Btrunc ε R F G z‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ‖H z‖ₑ * ReaderB.Bstar F G z := by
        gcongr with z
        rw [enorm_mul]
        gcongr
        exact hBstar z
    _ ≤ (∫⁻ z, ‖H z‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * (∫⁻ z, ReaderB.Bstar F G z ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
        holder hHm (hBm F G hF hG)
    _ ≤ eLpNorm H 3 volume * ((C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume) := by
        rw [eLpNorm3 hH.aestronglyMeasurable]
        gcongr
    _ = (C : ℝ≥0∞) * eLpNorm G₀ 3 volume * eLpNorm G₁ 3 volume * eLpNorm G₂ 3 volume := by
        rw [nF, nG, nH]; ring

/-! ## Closures -/

theorem closure_A_scalar (hF : type_of% @OAI.TriangularHilbert.main_estimate) :
    type_of% @ReaderA.reading_scalar_uniform_bound := by
  obtain ⟨hm, C, hC⟩ := TargetO.TriHilbert.closure_B hF
  exact ⟨C, fun G₀ G₁ G₂ h₀ h₁ h₂ ε R hε hR => core h₀ h₁ h₂ C hC hm hε hR⟩

theorem closure_B_scalar (hF : type_of% @OAI.TriangularHilbert.main_estimate) :
    type_of% @ReaderB.readingScalarBound := by
  obtain ⟨hm, C, hC⟩ := TargetO.TriHilbert.closure_B hF
  exact ⟨C, fun G₀ G₁ G₂ h₀ h₁ h₂ ε R hε hR _ => (core h₀ h₁ h₂ C hC hm hε hR).2⟩

theorem closure_C_scalar (hF : type_of% @OAI.TriangularHilbert.main_estimate) :
    type_of% @ReaderC.reading_trihilbert_scalar_bound := by
  obtain ⟨hm, C, hC⟩ := TargetO.TriHilbert.closure_B hF
  refine ⟨C, fun G₀ G₁ G₂ h₀ h₁ h₂ ε R hε hR => ?_⟩
  have e : ReaderC.Lam ε R G₀ G₁ G₂ = ReaderA.Lambda ε R G₀ G₁ G₂ := by
    unfold ReaderC.Lam ReaderA.Lambda
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    unfold ReaderA.triIntegrand
    push_cast
    rw [div_eq_mul_inv]
  rw [e, ofReal_norm]
  exact (core h₀ h₁ h₂ C hC hm hε hR).2

end TargetO.TriHilbertScalar

#print axioms TargetO.TriHilbertScalar.closure_A_scalar
#print axioms TargetO.TriHilbertScalar.closure_B_scalar
#print axioms TargetO.TriHilbertScalar.closure_C_scalar
