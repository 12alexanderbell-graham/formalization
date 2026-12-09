import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedB
import Closure.DGiry

/-!
# Closure.DHierB: lemma L7 for reader B (the two hierarchies are the same object)

* `hierH r : Hierarchy r ≃ₜ ReaderDB.Msg r` (H1), by induction: identity of `ℝ` at `0`,
  push-forward `ProbabilityMeasure.map` along `hierH r` at `r+1` (inverse: along `(hierH r).symm`).
* `hierB r : Hierarchy r ≃ᵐ ReaderDB.Msg r`, the same function (`coe_hierB`), measurable both ways
  because both sides carry the Borel σ-field of the weak topology (frozen local instance `borel X`,
  reader B's `borel (PM α)`).
* H2: `meas_hierB`, `toMeasure_hierB_symm`, products `pi_meas_hierB`, `pi_toMeasure_hierB_symm`.
* H3: `integral_pi_meas_hierB`, `integral_pi_toMeasure_hierB_symm`, `integral_pi_const_meas_hierB`
  (no hypothesis on the integrand), surjectivity `hierB_surjective`, `range_comp_hierB`,
  `setOf_exists_hierB`.
* Checks that the statements rewrite the frozen `trialLog`/`logMean` and reader B's `ElogT`
  (`trialLog_eq_integral_hierB`, `logMean_succ_eq_integral_hierB`, `ElogT_hierB`).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/- The frozen file's two local instances,
  `local instance instMeasurableSpaceCarrier_challenge (X : TopCat) : MeasurableSpace X := borel X`
  `local instance instBorelSpaceCarrier_challenge (X : TopCat) : BorelSpace X := ⟨rfl⟩`,
are activated here as the frozen constants themselves rather than redeclared: a redeclaration in
`namespace ClosureD` creates `ClosureD.instMeasurableSpaceCarrier_challenge`, which `Closure.DJunk`
already declares, so no module could import both (checked: "environment already contains"). -/
attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

noncomputable def hierH : (r : ℕ) → (Hierarchy r ≃ₜ ReaderDB.Msg r)
  | 0 => Homeomorph.refl ℝ
  | r + 1 =>
    let e := hierH r
    { toFun := fun η => ProbabilityMeasure.map (η : ProbabilityMeasure (Hierarchy r)) e
      invFun := fun η => ProbabilityMeasure.map (η : ProbabilityMeasure (ReaderDB.Msg r)) e.symm
      left_inv := by
        intro η
        apply Subtype.ext
        change ((η.toMeasure.map e).map e.symm) = η.toMeasure
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp
      right_inv := by
        intro η
        apply Subtype.ext
        change ((ReaderDB.PM.meas η |>.map e.symm).map e) = ReaderDB.PM.meas η
        rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
        simp
      continuous_toFun := ProbabilityMeasure.continuous_map e.continuous
      continuous_invFun := ProbabilityMeasure.continuous_map e.symm.continuous }

theorem Hierarchy_zero : (Hierarchy 0 : Type) = ℝ := rfl
theorem Hierarchy_succ (r : ℕ) :
    (Hierarchy (r + 1) : Type) = ProbabilityMeasure (Hierarchy r) := rfl
theorem Msg_zero : ReaderDB.Msg 0 = ℝ := rfl
theorem Msg_succ (r : ℕ) : ReaderDB.Msg (r + 1) = ReaderDB.PM (ReaderDB.Msg r) := rfl

theorem measurable_hierH (r : ℕ) : Measurable (hierH r) := (hierH r).continuous.measurable
theorem measurable_hierH_symm (r : ℕ) : Measurable (hierH r).symm :=
  (hierH r).symm.continuous.measurable

/-- The measurable-equivalence version of `hierH`, same underlying function. -/
noncomputable def hierB (r : ℕ) : Hierarchy r ≃ᵐ ReaderDB.Msg r := (hierH r).toMeasurableEquiv

@[simp] theorem hierB_apply (r : ℕ) (x : Hierarchy r) : hierB r x = hierH r x := rfl
@[simp] theorem hierB_symm_apply (r : ℕ) (y : ReaderDB.Msg r) :
    (hierB r).symm y = (hierH r).symm y := rfl
theorem coe_hierB (r : ℕ) : (hierB r : Hierarchy r → ReaderDB.Msg r) = hierH r := rfl

theorem hierH_zero (x : Hierarchy 0) : hierH 0 x = (x : ℝ) := rfl

theorem hierH_succ (r : ℕ) (η : Hierarchy (r + 1)) :
    hierH (r + 1) η = ProbabilityMeasure.map (η : ProbabilityMeasure (Hierarchy r)) (hierH r) := rfl

theorem hierH_succ_symm (r : ℕ) (η : ReaderDB.Msg (r + 1)) :
    (hierH (r + 1)).symm η =
      ProbabilityMeasure.map (η : ProbabilityMeasure (ReaderDB.Msg r)) (hierH r).symm := rfl

/-- H2: the measure carried by the image is the push-forward. -/
theorem meas_hierB (r : ℕ) (η : Hierarchy (r + 1)) :
    ReaderDB.Msg.meas (hierB (r + 1) η) = η.toMeasure.map (hierB r) := rfl

/-- H2, inverse direction. -/
theorem toMeasure_hierB_symm (r : ℕ) (η : ReaderDB.Msg (r + 1)) :
    ((hierB (r + 1)).symm η).toMeasure = (ReaderDB.Msg.meas η).map (hierB r).symm := rfl

/-- The coordinatewise measurable equivalence of label families. -/
noncomputable def hierBPi (ι : Type) (r : ℕ) : (ι → Hierarchy r) ≃ᵐ (ι → ReaderDB.Msg r) :=
  MeasurableEquiv.piCongrRight fun _ => hierB r

@[simp] theorem hierBPi_apply (ι : Type) (r : ℕ) (x : ι → Hierarchy r) :
    hierBPi ι r x = fun i => hierB r (x i) := rfl

/-- H2 for products. -/
theorem pi_meas_hierB {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1)) :
    Measure.pi (fun i => ReaderDB.Msg.meas (hierB (r + 1) (η i))) =
      (Measure.pi fun i => (η i).toMeasure).map (fun x i => hierB r (x i)) := by
  have hη : ∀ i, IsProbabilityMeasure ((η i).toMeasure) := fun i => (η i).2
  rw [Measure.pi_map_pi (fun i => (hierB r).measurable.aemeasurable)]
  rfl

theorem pi_meas_hierB' {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1)) :
    Measure.pi (fun i => ReaderDB.Msg.meas (hierB (r + 1) (η i))) =
      (Measure.pi fun i => (η i).toMeasure).map (hierBPi ι r) :=
  pi_meas_hierB r η

/-- H2 for products, inverse direction. -/
theorem pi_toMeasure_hierB_symm {ι : Type} [Fintype ι] (r : ℕ) (η : ι → ReaderDB.Msg (r + 1)) :
    Measure.pi (fun i => ((hierB (r + 1)).symm (η i)).toMeasure) =
      (Measure.pi fun i => ReaderDB.Msg.meas (η i)).map (fun x i => (hierB r).symm (x i)) := by
  rw [Measure.pi_map_pi (fun i => (hierB r).symm.measurable.aemeasurable)]
  rfl

/-- H3: transport of integrals, no hypothesis on `F`. -/
theorem integral_pi_meas_hierB {ι : Type} [Fintype ι] (r : ℕ) (η : ι → Hierarchy (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → ReaderDB.Msg r) → E) :
    ∫ y, F y ∂Measure.pi (fun i => ReaderDB.Msg.meas (hierB (r + 1) (η i))) =
      ∫ x, F (fun i => hierB r (x i)) ∂Measure.pi (fun i => (η i).toMeasure) := by
  rw [pi_meas_hierB', integral_map_equiv]
  rfl

/-- H3, inverse direction. -/
theorem integral_pi_toMeasure_hierB_symm {ι : Type} [Fintype ι] (r : ℕ)
    (η : ι → ReaderDB.Msg (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → Hierarchy r) → E) :
    ∫ x, F x ∂Measure.pi (fun i => ((hierB (r + 1)).symm (η i)).toMeasure) =
      ∫ y, F (fun i => (hierB r).symm (y i)) ∂Measure.pi (fun i => ReaderDB.Msg.meas (η i)) := by
  rw [pi_toMeasure_hierB_symm]
  exact integral_map_equiv (hierBPi ι r).symm F

/-- H3 at the top: iid labels drawn from `ζ` and from its image `ζ' = hierB (r+1) ζ`. -/
theorem pi_const_meas_hierB {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1)) :
    Measure.pi (fun _ : ι => ReaderDB.Msg.meas (hierB (r + 1) ζ)) =
      (Measure.pi fun _ : ι => ζ.toMeasure).map (fun x i => hierB r (x i)) :=
  pi_meas_hierB r (fun _ => ζ)

theorem integral_pi_const_meas_hierB {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → ReaderDB.Msg r) → E) :
    ∫ y, F y ∂Measure.pi (fun _ : ι => ReaderDB.Msg.meas (hierB (r + 1) ζ)) =
      ∫ x, F (fun i => hierB r (x i)) ∂Measure.pi (fun _ : ι => ζ.toMeasure) :=
  integral_pi_meas_hierB r (fun _ => ζ) F

/-- Surjectivity: every `ζ'` is the image of `(hierB _).symm ζ'`. -/
theorem hierB_surjective (r : ℕ) : Function.Surjective (hierB r) := (hierB r).surjective

theorem hierB_apply_symm_apply (r : ℕ) (y : ReaderDB.Msg r) : hierB r ((hierB r).symm y) = y :=
  (hierB r).apply_symm_apply y

/-- Ranges over `ζ` and over `ζ'` coincide. -/
theorem range_comp_hierB {β : Type*} (r : ℕ) (G : ReaderDB.Msg r → β) :
    Set.range (fun ζ : Hierarchy r => G (hierB r ζ)) = Set.range G :=
  (hierB_surjective r).range_comp G

/-- Same for sets defined by an existential over the top level (the form of `phi` / `Phi`). -/
theorem setOf_exists_hierB {β : Type*} (r : ℕ) (P : ReaderDB.Msg r → β → Prop) :
    {v : β | ∃ ζ : Hierarchy r, P (hierB r ζ) v} = {v : β | ∃ ζ' : ReaderDB.Msg r, P ζ' v} := by
  ext v
  exact ⟨fun ⟨ζ, h⟩ => ⟨_, h⟩, fun ⟨ζ', h⟩ => ⟨(hierB r).symm ζ', by rwa [hierB_apply_symm_apply]⟩⟩



/-- Check against the frozen `trialLog` (instances of the frozen file match ours):
the root average over `ζ` is the root average over `ζ' = hierB (r+1) ζ`. -/
theorem trialLog_eq_integral_hierB {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (g : (ι → ℝ) → ℝ) :
    trialLog r ζ m g = ∫ y, logMean r g m ((hierBPi ι r).symm y)
      ∂Measure.pi (fun _ : ι => ReaderDB.Msg.meas (hierB (r + 1) ζ)) := by
  rw [trialLog, integral_pi_const_meas_hierB]
  congr 1
  funext x
  congr 1
  exact ((hierBPi ι r).symm_apply_apply x).symm

/-- Check against the frozen `logMean`: one level of conditional averaging transported. -/
theorem logMean_succ_eq_integral_hierB {ι : Type} [Fintype ι] (r : ℕ) (g : (ι → ℝ) → ℝ)
    (m : Fin (r + 1) → ℝ) (η : ι → Hierarchy (r + 1)) :
    logMean (r + 1) g m η = Real.log (∫ y, Real.exp (m 0 * logMean r g (fun i => m i.succ)
      ((hierBPi ι r).symm y)) ∂Measure.pi (fun i => ReaderDB.Msg.meas (hierB (r + 1) (η i)))) /
      m 0 := by
  rw [logMean, integral_pi_meas_hierB]
  congr 3
  funext x
  congr 3
  exact ((hierBPi ι r).symm_apply_apply x).symm

/-- Check against reader B's `ElogT`: the root average over `ζ' = hierB (r+1) ζ`. -/
theorem ElogT_hierB {L : Type} [Fintype L] (m : ℕ → ℝ) (r : ℕ) (ζ : Hierarchy (r + 1))
    (V : (L → ℝ) → ℝ) :
    ReaderDB.ElogT m r (hierB (r + 1) ζ) V =
      ∫ x, Real.log (ReaderDB.Tpm m r V r (fun i => hierB r (x i)))
        ∂Measure.pi (fun _ : L => ζ.toMeasure) := by
  rw [ReaderDB.ElogT, integral_pi_const_meas_hierB]

end ClosureD

#print axioms ClosureD.hierH
#print axioms ClosureD.hierB
#print axioms ClosureD.meas_hierB
#print axioms ClosureD.pi_meas_hierB
#print axioms ClosureD.integral_pi_meas_hierB
#print axioms ClosureD.integral_pi_toMeasure_hierB_symm
#print axioms ClosureD.setOf_exists_hierB
#print axioms ClosureD.trialLog_eq_integral_hierB
#print axioms ClosureD.logMean_succ_eq_integral_hierB
#print axioms ClosureD.ElogT_hierB
