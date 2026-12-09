import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedA
import Closure.DGiry
import Closure.DMeas

/-!
# Closure.DHierA: lemma L7 and the power form for reader A

* `hierH r : Hierarchy r ≃ₜ (ReaderDA.Lev r).carrier` (identity of `ℝ` at `0`, push-forward
  `ProbabilityMeasure.map` along `hierH r` at `r+1`), and `hierA r : Hierarchy r ≃ᵐ (ReaderDA.Lev
  r).carrier`, the same function, measurable both ways since both sides carry the Borel σ-field of
  the weak topology (frozen local instance `borel X`; reader A's `Lev (j+1)` field `ms := borel _`).
* Transport: `law_hierA`, `pi_law_hierA`, `integral_pi_law_hierA`, `lintegral_pi_law_hierA`
  (no hypothesis on the integrand), the inverse direction, surjectivity, `setOf_exists_hierA`,
  `iInf_hierA`.
* **Power form** `nestT_hierA`: for `V` measurable with values in `[e^{-c}, e^{c}]` and positive
  exponents, `ReaderDA.nestT r m (ofReal ∘ V) (hierA r ∘ η) = ofReal (exp (logMean r (log ∘ V) m η))`.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

theorem Lev_zero_carrier : (ReaderDA.Lev 0).carrier = ℝ := rfl
theorem Lev_succ_carrier (r : ℕ) :
    (ReaderDA.Lev (r + 1)).carrier = ProbabilityMeasure (ReaderDA.Lev r).carrier := rfl

/-- The σ-field of `Lev (r+1)` is the Borel σ-field of the weak topology. -/
example (r : ℕ) : (inferInstance : MeasurableSpace (ReaderDA.Lev (r + 1)).carrier) =
    borel (ProbabilityMeasure (ReaderDA.Lev r).carrier) := rfl

noncomputable def hierAH : (r : ℕ) → (Hierarchy r ≃ₜ (ReaderDA.Lev r).carrier)
  | 0 => Homeomorph.refl ℝ
  | r + 1 =>
    let e := hierAH r
    { toFun := fun η => (ProbabilityMeasure.map (η : ProbabilityMeasure (Hierarchy r)) e :
            ProbabilityMeasure (ReaderDA.Lev r).carrier)
      invFun := fun η => ProbabilityMeasure.map (η : ProbabilityMeasure (ReaderDA.Lev r).carrier) e.symm
      left_inv := by
        intro η
        apply Subtype.ext
        change ((η.toMeasure.map e).map e.symm) = η.toMeasure
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp
      right_inv := by
        intro η
        apply Subtype.ext
        change (((η : ProbabilityMeasure (ReaderDA.Lev r).carrier).toMeasure.map e.symm).map e) =
          (η : ProbabilityMeasure (ReaderDA.Lev r).carrier).toMeasure
        rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
        simp
      continuous_toFun := ProbabilityMeasure.continuous_map e.continuous
      continuous_invFun := ProbabilityMeasure.continuous_map e.symm.continuous }

theorem measurable_hierAH (r : ℕ) : Measurable (hierAH r) := (hierAH r).continuous.measurable
theorem measurable_hierAH_symm (r : ℕ) : Measurable (hierAH r).symm :=
  (hierAH r).symm.continuous.measurable

/-- The measurable-equivalence version of `hierAH`, same underlying function. -/
noncomputable def hierA (r : ℕ) : Hierarchy r ≃ᵐ (ReaderDA.Lev r).carrier :=
  (hierAH r).toMeasurableEquiv

@[simp] theorem hierA_apply (r : ℕ) (x : Hierarchy r) : hierA r x = hierAH r x := rfl
@[simp] theorem hierA_symm_apply (r : ℕ) (y : (ReaderDA.Lev r).carrier) :
    (hierA r).symm y = (hierAH r).symm y := rfl
theorem coe_hierA (r : ℕ) : (hierA r : Hierarchy r → (ReaderDA.Lev r).carrier) = hierAH r := rfl

theorem hierA_zero (x : Hierarchy 0) : hierA 0 x = (x : ℝ) := rfl
theorem hierA_zero_symm (x : (ReaderDA.Lev 0).carrier) : (hierA 0).symm x = (x : ℝ) := rfl

theorem continuous_hierA (r : ℕ) : Continuous (hierA r) := (hierAH r).continuous
theorem continuous_hierA_symm (r : ℕ) : Continuous (hierA r).symm := (hierAH r).symm.continuous

/-- The measure carried by the image is the push-forward. -/
theorem law_hierA (r : ℕ) (η : Hierarchy (r + 1)) :
    ReaderDA.law (hierA (r + 1) η) = η.toMeasure.map (hierA r) := rfl

/-- Inverse direction. -/
theorem toMeasure_hierA_symm (r : ℕ) (η : (ReaderDA.Lev (r + 1)).carrier) :
    ((hierA (r + 1)).symm η).toMeasure = (ReaderDA.law η).map (hierA r).symm := rfl

/-- `law ζ'` pushed back by `(hierA r).symm` is the frozen measure of `(hierA (r+1)).symm ζ'`. -/
theorem law_map_hierA_symm (r : ℕ) (η : Hierarchy (r + 1)) :
    (ReaderDA.law (hierA (r + 1) η)).map (hierA r).symm = η.toMeasure := by
  rw [law_hierA, Measure.map_map (hierA r).symm.measurable (hierA r).measurable]
  simp

/-- The coordinatewise measurable equivalence of label families. -/
noncomputable def hierAPi (ι : Type) (r : ℕ) : (ι → Hierarchy r) ≃ᵐ (ι → (ReaderDA.Lev r).carrier) :=
  MeasurableEquiv.piCongrRight fun _ => hierA r

@[simp] theorem hierAPi_apply (ι : Type) (r : ℕ) (x : ι → Hierarchy r) :
    hierAPi ι r x = fun i => hierA r (x i) := rfl

/-- Products. -/
theorem pi_law_hierA {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1)) :
    Measure.pi (fun i => ReaderDA.law (hierA (r + 1) (η i))) =
      (Measure.pi fun i => (η i).toMeasure).map (fun x i => hierA r (x i)) := by
  have hη : ∀ i, IsProbabilityMeasure ((η i).toMeasure) := fun i => (η i).2
  rw [Measure.pi_map_pi (fun i => (hierA r).measurable.aemeasurable)]
  rfl

theorem pi_law_hierA' {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1)) :
    Measure.pi (fun i => ReaderDA.law (hierA (r + 1) (η i))) =
      (Measure.pi fun i => (η i).toMeasure).map (hierAPi ι r) :=
  pi_law_hierA r η

/-- Products, inverse direction. -/
theorem pi_toMeasure_hierA_symm {ι : Type} [Fintype ι] (r : ℕ)
    (η : ι → (ReaderDA.Lev (r + 1)).carrier) :
    Measure.pi (fun i => ((hierA (r + 1)).symm (η i)).toMeasure) =
      (Measure.pi fun i => ReaderDA.law (η i)).map (fun y i => (hierA r).symm (y i)) := by
  rw [Measure.pi_map_pi (fun i => (hierA r).symm.measurable.aemeasurable)]
  rfl

theorem pi_toMeasure_hierA_symm' {ι : Type} [Fintype ι] (r : ℕ)
    (η : ι → (ReaderDA.Lev (r + 1)).carrier) :
    Measure.pi (fun i => ((hierA (r + 1)).symm (η i)).toMeasure) =
      (Measure.pi fun i => ReaderDA.law (η i)).map (hierAPi ι r).symm :=
  pi_toMeasure_hierA_symm r η

/-- Transport of Bochner integrals, no hypothesis on `F`. -/
theorem integral_pi_law_hierA {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ι → (ReaderDA.Lev r).carrier) → E) :
    ∫ y, F y ∂Measure.pi (fun i => ReaderDA.law (hierA (r + 1) (η i))) =
      ∫ x, F (fun i => hierA r (x i)) ∂Measure.pi (fun i => (η i).toMeasure) := by
  rw [pi_law_hierA', integral_map_equiv]
  rfl

/-- Transport of lower Lebesgue integrals, no hypothesis on `F`. -/
theorem lintegral_pi_law_hierA {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1))
    (F : (ι → (ReaderDA.Lev r).carrier) → ℝ≥0∞) :
    ∫⁻ y, F y ∂Measure.pi (fun i => ReaderDA.law (hierA (r + 1) (η i))) =
      ∫⁻ x, F (fun i => hierA r (x i)) ∂Measure.pi (fun i => (η i).toMeasure) := by
  rw [pi_law_hierA', lintegral_map_equiv]
  rfl

/-- Inverse direction. -/
theorem integral_pi_toMeasure_hierA_symm {ι : Type} [Fintype ι] (r : ℕ)
    (η : ι → (ReaderDA.Lev (r + 1)).carrier)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → Hierarchy r) → E) :
    ∫ x, F x ∂Measure.pi (fun i => ((hierA (r + 1)).symm (η i)).toMeasure) =
      ∫ y, F (fun i => (hierA r).symm (y i)) ∂Measure.pi (fun i => ReaderDA.law (η i)) := by
  rw [pi_toMeasure_hierA_symm']
  exact integral_map_equiv (hierAPi ι r).symm F

/-- Surjectivity. -/
theorem hierA_surjective (r : ℕ) : Function.Surjective (hierA r) := (hierA r).surjective

theorem hierA_apply_symm_apply (r : ℕ) (y : (ReaderDA.Lev r).carrier) :
    hierA r ((hierA r).symm y) = y :=
  (hierA r).apply_symm_apply y

theorem hierA_symm_apply_apply (r : ℕ) (x : Hierarchy r) : (hierA r).symm (hierA r x) = x :=
  (hierA r).symm_apply_apply x

theorem range_comp_hierA {β : Type*} (r : ℕ) (G : (ReaderDA.Lev r).carrier → β) :
    Set.range (fun ζ : Hierarchy r => G (hierA r ζ)) = Set.range G :=
  (hierA_surjective r).range_comp G

theorem setOf_exists_hierA {β : Type*} (r : ℕ) (P : (ReaderDA.Lev r).carrier → β → Prop) :
    {v : β | ∃ ζ : Hierarchy r, P (hierA r ζ) v} =
      {v : β | ∃ ζ' : (ReaderDA.Lev r).carrier, P ζ' v} := by
  ext v
  exact ⟨fun ⟨ζ, h⟩ => ⟨_, h⟩, fun ⟨ζ', h⟩ => ⟨(hierA r).symm ζ', by rwa [hierA_apply_symm_apply]⟩⟩

/-- Infima over the top level may be taken on either side. -/
theorem iInf_hierA {β : Type*} [CompleteLattice β] (r : ℕ) (G : (ReaderDA.Lev r).carrier → β) :
    ⨅ ζ : Hierarchy r, G (hierA r ζ) = ⨅ ζ' : (ReaderDA.Lev r).carrier, G ζ' :=
  (hierA r).toEquiv.iInf_comp (g := G)

/-! ## The power form -/

section Power
variable {ι : Type} [Fintype ι]

theorem abs_log_le_of_mem_IccA {v c : ℝ} (hv : v ∈ Set.Icc (Real.exp (-c)) (Real.exp c)) :
    |Real.log v| ≤ c := by
  have hpos : 0 < v := (Real.exp_pos _).trans_le hv.1
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 hv.1, (Real.log_le_iff_le_exp hpos).2 hv.2⟩

/-- Core induction, with `g = log ∘ V` abstracted. -/
theorem nestT_hierA_exp (V g : (ι → ℝ) → ℝ) (hVg : ∀ x, V x = Real.exp (g x))
    (hg : Measurable g) {c : ℝ} (hgc : ∀ x, |g x| ≤ c) :
    ∀ (r : ℕ) (m : Fin r → ℝ), (∀ i, 0 < m i) → ∀ η : ι → Hierarchy r,
      ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) (fun i => hierA r (η i)) =
        ENNReal.ofReal (Real.exp (logMean r g m η))
  | 0, m, _, η => by
    exact congrArg ENNReal.ofReal (hVg η)
  | r + 1, m, hm, η => by
    have ih := nestT_hierA_exp V g hVg hg hgc r (fun i => m i.succ) (fun i => hm i.succ)
    have hη : ∀ i, IsProbabilityMeasure ((η i).toMeasure) := fun i => (η i).2
    have hm0 : 0 < m 0 := hm 0
    show (∫⁻ y, (ReaderDA.nestT r (Fin.tail m) (fun x => ENNReal.ofReal (V x)) y) ^ (m 0)
        ∂(Measure.pi fun i => ReaderDA.law (hierA (r + 1) (η i)))) ^ (1 / m 0) = _
    rw [lintegral_pi_law_hierA r η]
    have hinner : ∀ x : ι → Hierarchy r,
        (ReaderDA.nestT r (Fin.tail m) (fun x => ENNReal.ofReal (V x))
          (fun i => hierA r (x i))) ^ (m 0) =
          ENNReal.ofReal (Real.exp (m 0 * logMean r g (fun i => m i.succ) x)) := by
      intro x
      have e : (Fin.tail m : Fin r → ℝ) = fun i => m i.succ := rfl
      rw [e, ih x, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hm0.le, ← Real.exp_mul,
        mul_comm]
    simp only [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_logMean_integrand hg hgc m η)
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
    rw [← logMean_succ_exp hg hgc m hm η,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity), ← Real.exp_mul]
    congr 2
    field_simp

/-- **Power form.** Reader A's nested power mean on transported states is the exponential of the
frozen `logMean`, for `V` measurable with values in `[e^{-c}, e^{c}]` and positive exponents. -/
theorem nestT_hierA (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) {c : ℝ} (hVc : ∀ x, V x ∈ Set.Icc (Real.exp (-c)) (Real.exp c))
    (η : ι → Hierarchy r) :
    ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) (fun i => hierA r (η i)) =
      ENNReal.ofReal (Real.exp (logMean r (fun x => Real.log (V x)) m η)) :=
  nestT_hierA_exp V (fun x => Real.log (V x))
    (fun x => (Real.exp_log ((Real.exp_pos _).trans_le (hVc x).1)).symm) hV.log
    (fun x => abs_log_le_of_mem_IccA (hVc x)) r m hm η

/-- The same with the bound on `log V` instead (`V > 0`). -/
theorem nestT_hierA' (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (hVpos : ∀ x, 0 < V x) {c : ℝ} (hVc : ∀ x, |Real.log (V x)| ≤ c)
    (η : ι → Hierarchy r) :
    ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) (fun i => hierA r (η i)) =
      ENNReal.ofReal (Real.exp (logMean r (fun x => Real.log (V x)) m η)) :=
  nestT_hierA_exp V (fun x => Real.log (V x)) (fun x => (Real.exp_log (hVpos x)).symm) hV.log
    hVc r m hm η

/-- `log (T_0 V).toReal` on transported states is the frozen `logMean` of `log V`. -/
theorem log_toReal_nestT_hierA (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (hVpos : ∀ x, 0 < V x) {c : ℝ} (hVc : ∀ x, |Real.log (V x)| ≤ c)
    (η : ι → Hierarchy r) :
    Real.log (ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) (fun i => hierA r (η i))).toReal =
      logMean r (fun x => Real.log (V x)) m η := by
  rw [nestT_hierA' r m hm hV hVpos hVc η, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp]

/-- The same for arbitrary reader-A states `y` (written as `hierA ∘ hierA.symm ∘ y`). -/
theorem log_toReal_nestT (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (hVpos : ∀ x, 0 < V x) {c : ℝ} (hVc : ∀ x, |Real.log (V x)| ≤ c)
    (y : ι → (ReaderDA.Lev r).carrier) :
    Real.log (ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) y).toReal =
      logMean r (fun x => Real.log (V x)) m (fun i => (hierA r).symm (y i)) := by
  rw [← log_toReal_nestT_hierA r m hm hV hVpos hVc]
  simp only [hierA_apply_symm_apply]

/-- `E log T_0 V` at the top, transported: the frozen `trialLog`. -/
theorem integral_log_nestT_eq_trialLog (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (ζ : Hierarchy (r + 1)) {V : (ι → ℝ) → ℝ} (hV : Measurable V) (hVpos : ∀ x, 0 < V x) {c : ℝ}
    (hVc : ∀ x, |Real.log (V x)| ≤ c) :
    ∫ y, Real.log (ReaderDA.nestT r m (fun x => ENNReal.ofReal (V x)) y).toReal
        ∂Measure.pi (fun _ : ι => ReaderDA.law (hierA (r + 1) ζ)) =
      trialLog r ζ m (fun x => Real.log (V x)) := by
  rw [integral_pi_law_hierA r (fun _ => ζ)]
  unfold trialLog
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact log_toReal_nestT_hierA r m hm hV hVpos hVc x

end Power

end ClosureD

#print axioms ClosureD.hierAH
#print axioms ClosureD.hierA
#print axioms ClosureD.law_hierA
#print axioms ClosureD.law_map_hierA_symm
#print axioms ClosureD.pi_law_hierA
#print axioms ClosureD.integral_pi_law_hierA
#print axioms ClosureD.lintegral_pi_law_hierA
#print axioms ClosureD.integral_pi_toMeasure_hierA_symm
#print axioms ClosureD.setOf_exists_hierA
#print axioms ClosureD.iInf_hierA
#print axioms ClosureD.nestT_hierA
#print axioms ClosureD.nestT_hierA'
#print axioms ClosureD.log_toReal_nestT
#print axioms ClosureD.integral_log_nestT_eq_trialLog
