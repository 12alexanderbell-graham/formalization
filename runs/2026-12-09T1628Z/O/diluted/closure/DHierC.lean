import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedC
import Closure.DGiry
import Closure.DMeas

/-!
# Closure.DHierC: lemma L7 for reader C (the two hierarchies are the same object)

Reader C's hierarchy carries no topology: `ReaderDC.Hier 0 = ℝ`, `ReaderDC.Hier (n+1) =
ProbabilityMeasure (ReaderDC.Hier n)` with Mathlib's Giry σ-field (`ReaderDC.hierMS`). The frozen
`Hierarchy (r+1)` carries the Borel σ-field of the weak topology, which `Closure.DMeas`
(`hierarchy_measurableSpace_succ`, via `Closure.DGiry.borel_eq_giry`) identifies with the Giry one.

* C1. `hierC r : Hierarchy r ≃ᵐ ReaderDC.Hier r`, by induction: identity of `ℝ` at `0`,
  push-forward `ProbabilityMeasure.map` along `hierC r` at `r+1` (inverse along `(hierC r).symm`).
  Measurability: push-forward is Giry-measurable (`measurable_probabilityMeasure_map`), and the frozen
  σ-field on `Hierarchy (r+1)` is the Giry one (`hierarchy_measurableSpace_succ`).
* C2. `hierPM_hierC`, `pi_hierPM_hierC`, `integral_pi_hierPM_hierC` (no hypothesis on the integrand),
  inverse directions, the top-level iid version `integral_pi_const_hierPM_hierC`, surjectivity,
  `setOf_exists_hierC`, `iInf_hierC`.
* C3. `buildT_hierC`: for measurable `V` with values in `[e^{-c}, e^c]` and positive exponents,
  `ReaderDC.buildT r mC V (hierC ∘ η) = exp (logMean r (log ∘ V) m η)` when `mC (i+1) = m i`
  (reader C's outermost exponent `mC 1` is the frozen outermost `m 0`). At the top:
  `integral_log_buildT_hierC` (reader C's `Bfun` integrand average = frozen `trialLog`).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

theorem Hier_zero : ReaderDC.Hier 0 = ℝ := rfl
theorem Hier_succ (n : ℕ) : ReaderDC.Hier (n + 1) = ProbabilityMeasure (ReaderDC.Hier n) := rfl
theorem hierMS_zero : ReaderDC.hierMS 0 = (inferInstance : MeasurableSpace ℝ) := rfl
theorem hierMS_succ (n : ℕ) : ReaderDC.hierMS (n + 1) =
    (inferInstance : MeasurableSpace (ProbabilityMeasure (ReaderDC.Hier n))) := rfl

/-- Push-forward of probability measures along a measurable map is measurable (Giry σ-fields). -/
theorem measurable_probabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) :
    Measurable (fun μ : ProbabilityMeasure α => μ.map f) :=
  ((Measure.measurable_map f hf).comp measurable_subtype_coe).subtype_mk

noncomputable def hierC : (r : ℕ) → (Hierarchy r ≃ᵐ ReaderDC.Hier r)
  | 0 => MeasurableEquiv.refl ℝ
  | r + 1 =>
    let e := hierC r
    { toFun := fun η => (ProbabilityMeasure.map (Ω' := ReaderDC.Hier r)
          (η : ProbabilityMeasure (Hierarchy r)) e : ProbabilityMeasure (ReaderDC.Hier r))
      invFun := fun η => ProbabilityMeasure.map (Ω := ReaderDC.Hier r) (Ω' := Hierarchy r)
          (ReaderDC.hierPM η) e.symm
      left_inv := by
        intro η
        apply Subtype.ext
        change ((η.toMeasure.map e).map e.symm) = η.toMeasure
        rw [Measure.map_map e.symm.measurable e.measurable]
        simp
      right_inv := by
        intro η
        apply Subtype.ext
        change ((ReaderDC.hierPM η : Measure (ReaderDC.Hier r)).map e.symm).map e =
          (ReaderDC.hierPM η : Measure (ReaderDC.Hier r))
        rw [Measure.map_map e.measurable e.symm.measurable]
        simp
      measurable_toFun := by
        have h := measurable_probabilityMeasure_map e.measurable
        exact h.mono (hierarchy_measurableSpace_succ r).ge le_rfl
      measurable_invFun := by
        have h := measurable_probabilityMeasure_map e.symm.measurable
        exact h.mono le_rfl (hierarchy_measurableSpace_succ r).le }


theorem hierC_zero (x : Hierarchy 0) : hierC 0 x = (x : ℝ) := rfl
theorem hierC_zero_symm (x : ReaderDC.Hier 0) : (hierC 0).symm x = (x : ℝ) := rfl

theorem hierC_succ (r : ℕ) (η : Hierarchy (r + 1)) :
    hierC (r + 1) η = ProbabilityMeasure.map (Ω' := ReaderDC.Hier r)
      (η : ProbabilityMeasure (Hierarchy r)) (hierC r) := rfl

theorem hierC_succ_symm (r : ℕ) (η : ReaderDC.Hier (r + 1)) :
    (hierC (r + 1)).symm η = ProbabilityMeasure.map (Ω' := Hierarchy r)
      (ReaderDC.hierPM η) (hierC r).symm := rfl

/-- C2: the measure carried by the image is the push-forward. -/
theorem hierPM_hierC (r : ℕ) (η : Hierarchy (r + 1)) :
    (ReaderDC.hierPM (hierC (r + 1) η) : Measure (ReaderDC.Hier r)) =
      η.toMeasure.map (hierC r) := rfl

/-- C2, inverse direction. -/
theorem toMeasure_hierC_symm (r : ℕ) (η : ReaderDC.Hier (r + 1)) :
    ((hierC (r + 1)).symm η).toMeasure =
      (ReaderDC.hierPM η : Measure (ReaderDC.Hier r)).map (hierC r).symm := rfl

/-- The coordinatewise measurable equivalence of label families. -/
noncomputable def hierCPi (ι : Type) (r : ℕ) : (ι → Hierarchy r) ≃ᵐ (ι → ReaderDC.Hier r) :=
  MeasurableEquiv.piCongrRight fun _ => hierC r

@[simp] theorem hierCPi_apply (ι : Type) (r : ℕ) (x : ι → Hierarchy r) :
    hierCPi ι r x = fun i => hierC r (x i) := rfl

/-- C2 for products. -/
theorem pi_hierPM_hierC {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1)) :
    Measure.pi (fun i => (ReaderDC.hierPM (hierC (r + 1) (η i)) : Measure (ReaderDC.Hier r))) =
      (Measure.pi fun i => (η i).toMeasure).map (fun x i => hierC r (x i)) := by
  have hη : ∀ i, IsProbabilityMeasure ((η i).toMeasure) := fun i => (η i).2
  rw [Measure.pi_map_pi (fun i => (hierC r).measurable.aemeasurable)]
  rfl

/-- C2 for products, inverse direction. -/
theorem pi_toMeasure_hierC_symm {ι : Type} [Fintype ι] (r : ℕ) (η : ι → ReaderDC.Hier (r + 1)) :
    Measure.pi (fun i => ((hierC (r + 1)).symm (η i)).toMeasure) =
      (Measure.pi fun i => (ReaderDC.hierPM (η i) : Measure (ReaderDC.Hier r))).map
        (fun x i => (hierC r).symm (x i)) := by
  have : ∀ i, IsProbabilityMeasure (ReaderDC.hierPM (η i) : Measure (ReaderDC.Hier r)) :=
    fun i => (ReaderDC.hierPM (η i)).2
  rw [Measure.pi_map_pi (fun i => (hierC r).symm.measurable.aemeasurable)]
  rfl

/-- C2: transport of integrals, no hypothesis on `F`. -/
theorem integral_pi_hierPM_hierC {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → ReaderDC.Hier r) → E) :
    ∫ y, F y ∂Measure.pi (fun i => (ReaderDC.hierPM (hierC (r + 1) (η i)) : Measure _)) =
      ∫ x, F (fun i => hierC r (x i)) ∂Measure.pi (fun i => (η i).toMeasure) := by
  rw [pi_hierPM_hierC]
  exact integral_map_equiv (hierCPi ι r) F

/-- C2, inverse direction. -/
theorem integral_pi_toMeasure_hierC_symm {ι : Type} [Fintype ι] (r : ℕ)
    (η : ι → ReaderDC.Hier (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → Hierarchy r) → E) :
    ∫ x, F x ∂Measure.pi (fun i => ((hierC (r + 1)).symm (η i)).toMeasure) =
      ∫ y, F (fun i => (hierC r).symm (y i))
        ∂Measure.pi (fun i => (ReaderDC.hierPM (η i) : Measure (ReaderDC.Hier r))) := by
  rw [pi_toMeasure_hierC_symm]
  exact integral_map_equiv (hierCPi ι r).symm F

/-- C2 at the top: iid labels drawn from `ζ` and from its image `hierC (r+1) ζ`
(the form used in `ReaderDC.Bfun`). -/
theorem pi_const_hierPM_hierC {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1)) :
    Measure.pi (fun _ : ι => (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))) =
      (Measure.pi fun _ : ι => ζ.toMeasure).map (fun x i => hierC r (x i)) :=
  pi_hierPM_hierC r (fun _ => ζ)

theorem integral_pi_const_hierPM_hierC {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → ReaderDC.Hier r) → E) :
    ∫ y, F y ∂Measure.pi (fun _ : ι => (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure _)) =
      ∫ x, F (fun i => hierC r (x i)) ∂Measure.pi (fun _ : ι => ζ.toMeasure) :=
  integral_pi_hierPM_hierC r (fun _ => ζ) F

/-- Surjectivity. -/
theorem hierC_surjective (r : ℕ) : Function.Surjective (hierC r) := (hierC r).surjective

theorem hierC_apply_symm_apply (r : ℕ) (y : ReaderDC.Hier r) : hierC r ((hierC r).symm y) = y :=
  (hierC r).apply_symm_apply y

theorem range_comp_hierC {β : Type*} (r : ℕ) (G : ReaderDC.Hier r → β) :
    Set.range (fun ζ : Hierarchy r => G (hierC r ζ)) = Set.range G :=
  (hierC_surjective r).range_comp G

/-- Sets defined by an existential over the top level (the form of the frozen `phi`). -/
theorem setOf_exists_hierC {β : Type*} (r : ℕ) (P : ReaderDC.Hier r → β → Prop) :
    {v : β | ∃ ζ : Hierarchy r, P (hierC r ζ) v} = {v : β | ∃ ζ' : ReaderDC.Hier r, P ζ' v} := by
  ext v
  exact ⟨fun ⟨ζ, h⟩ => ⟨_, h⟩, fun ⟨ζ', h⟩ => ⟨(hierC r).symm ζ', by rwa [hierC_apply_symm_apply]⟩⟩

/-- Infima over the top level (the form of reader C's `Phi`). -/
theorem iInf_hierC {β : Type*} [InfSet β] (r : ℕ) (G : ReaderDC.Hier r → β) :
    ⨅ ζ : Hierarchy r, G (hierC r ζ) = ⨅ ζ' : ReaderDC.Hier r, G ζ' :=
  (hierC_surjective r).iInf_comp G

/-- Check against the frozen `logMean`: one level of conditional averaging transported. -/
theorem logMean_succ_eq_integral_hierC {ι : Type} [Fintype ι] (r : ℕ) (g : (ι → ℝ) → ℝ)
    (m : Fin (r + 1) → ℝ) (η : ι → Hierarchy (r + 1)) :
    logMean (r + 1) g m η = Real.log (∫ y, Real.exp (m 0 * logMean r g (fun i => m i.succ)
      ((hierCPi ι r).symm y))
        ∂Measure.pi (fun i => (ReaderDC.hierPM (hierC (r + 1) (η i)) : Measure _))) / m 0 := by
  rw [logMean, integral_pi_hierPM_hierC]
  congr 3
  funext x
  congr 3
  exact ((hierCPi ι r).symm_apply_apply x).symm

/-- C3: power form of reader C's `buildT`, with `mC (i+1) = m i` (reader C's outermost exponent
`mC 1` is the frozen outermost exponent `m 0`). -/
theorem buildT_hierC {L : Type} [Fintype L] {V : (L → ℝ) → ℝ} (hV : Measurable V) {c : ℝ}
    (hVc : ∀ x, V x ∈ Set.Icc (Real.exp (-c)) (Real.exp c)) :
    ∀ (r : ℕ) (m : Fin r → ℝ) (mC : ℕ → ℝ), (∀ i : Fin r, mC (i + 1) = m i) →
      (∀ i, 0 < m i) → ∀ η : L → Hierarchy r,
      ReaderDC.buildT r mC V (fun i => hierC r (η i)) =
        Real.exp (logMean r (fun x => Real.log (V x)) m η)
  | 0, m, mC, _, _, η => by
    have hpos : 0 < V η := (Real.exp_pos _).trans_le (hVc η).1
    show V η = Real.exp (Real.log (V η))
    rw [Real.exp_log hpos]
  | r + 1, m, mC, hmC, hm, η => by
    have hg : Measurable (fun x => Real.log (V x)) := hV.log
    have hgc : ∀ x, |Real.log (V x)| ≤ c := fun x => by
      have hpos : 0 < V x := (Real.exp_pos _).trans_le (hVc x).1
      rw [abs_le]
      constructor
      · rw [← Real.log_exp (-c)]
        exact Real.log_le_log (Real.exp_pos _) (hVc x).1
      · rw [← Real.log_exp c]
        exact Real.log_le_log hpos (hVc x).2
    have ih := buildT_hierC hV hVc r (fun i => m i.succ) (fun i => mC (i + 1))
      (fun i => by simpa using hmC i.succ) (fun i => hm _)
    have hm0 : mC 1 = m 0 := by simpa using hmC 0
    show (∫ y, (ReaderDC.buildT r (fun i => mC (i + 1)) V y) ^ (mC 1)
        ∂(Measure.pi fun ω : L => (ReaderDC.hierPM (hierC (r + 1) (η ω)) : Measure _))) ^
          (1 / mC 1) = _
    rw [integral_pi_hierPM_hierC, hm0]
    simp_rw [ih]
    have h1 : ∀ x : L → Hierarchy r,
        Real.exp (logMean r (fun x => Real.log (V x)) (fun i => m i.succ) x) ^ m 0 =
          Real.exp (m 0 * logMean r (fun x => Real.log (V x)) (fun i => m i.succ) x) := by
      intro x
      rw [← Real.exp_mul, mul_comm]
    simp_rw [h1]
    rw [← logMean_succ_exp hg hgc m hm η, ← Real.exp_mul]
    congr 1
    field_simp [(hm 0).ne']

/-- C3 at the top, in the form of the integrands of `ReaderDC.Bfun`: reader C's root average of
`log (buildT r mC V)` over iid labels from `hierC (r+1) ζ` is the frozen `trialLog r ζ m (log ∘ V)`. -/
theorem integral_log_buildT_hierC {L : Type} [Fintype L] {V : (L → ℝ) → ℝ} (hV : Measurable V)
    {c : ℝ} (hVc : ∀ x, V x ∈ Set.Icc (Real.exp (-c)) (Real.exp c)) (r : ℕ) (m : Fin r → ℝ)
    (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i) (hm : ∀ i, 0 < m i)
    (ζ : Hierarchy (r + 1)) :
    ∫ η, Real.log (ReaderDC.buildT r mC V η)
        ∂Measure.pi (fun _ : L => (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))) =
      trialLog r ζ m (fun x => Real.log (V x)) := by
  rw [integral_pi_const_hierPM_hierC]
  simp_rw [buildT_hierC hV hVc r m mC hmC hm, Real.log_exp]
  rfl

/-- A reader-C exponent sequence for `m : Fin r → ℝ`: `mCof m (i+1) = m i`, `0` elsewhere. -/
noncomputable def mCof {r : ℕ} (m : Fin r → ℝ) : ℕ → ℝ :=
  fun k => if h : 0 < k ∧ k ≤ r then m ⟨k - 1, by omega⟩ else 0

theorem mCof_succ {r : ℕ} (m : Fin r → ℝ) (i : Fin r) : mCof m (i + 1) = m i := by
  have h : 0 < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ r := ⟨Nat.succ_pos _, i.2⟩
  simp [mCof, h]

end ClosureD

#print axioms ClosureD.hierC
#print axioms ClosureD.hierPM_hierC
#print axioms ClosureD.pi_hierPM_hierC
#print axioms ClosureD.integral_pi_hierPM_hierC
#print axioms ClosureD.integral_pi_toMeasure_hierC_symm
#print axioms ClosureD.integral_pi_const_hierPM_hierC
#print axioms ClosureD.setOf_exists_hierC
#print axioms ClosureD.iInf_hierC
#print axioms ClosureD.logMean_succ_eq_integral_hierC
#print axioms ClosureD.buildT_hierC
#print axioms ClosureD.integral_log_buildT_hierC
#print axioms ClosureD.mCof_succ
