import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy

/-!
# Closure P-junk: the outer Bochner integral of `controlPayoff` is never junk

Referee finding (REFEREE.md, finding 3 of the frozen-statement list; "finding 1" of the closure brief): the only route
by which a junk value could make the frozen `controlValue` exceed the paper's `V_f(m)` is that, for some admissible
control `v`, the integrand `ω ↦ f (B_1 ω + ∫ m v)` fails to be `AEStronglyMeasurable` for `P`, so that the outer
Bochner integral in `controlPayoff` is the junk `0`. This module checks in Lean that this never happens:

1. `usualBrownianSigma_le_nullMeasurable`: every `usualBrownianSigma P t`-measurable set is `P`-null-measurable
   (`usualBrownianSigma P t` is contained in the `P`-completion of the Borel σ-algebra).
2. `payoff_integrand_aestronglyMeasurable`, `payoff_integrand_integrable`: for a progressive `v` the payoff integrand
   is `AEStronglyMeasurable` and integrable for `P`.
3. `controlValue_bounds`: `-‖f‖ ≤ controlValue P f m ≤ ‖f‖`, the admissible set is nonempty and bounded above, so the
   `sSup` is a true supremum; `controlPayoff_le`: each admissible payoff is `≤ ‖f‖`, proved through the genuine
   integral (via item 2), not through a junk value.
-/

namespace ClosureP

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction
open OAI.SphericalPerceptronFreeEnergy

noncomputable section

/-- `timeLaw` is Lebesgue measure on `unitInterval` (Mathlib's `volume` there), a probability measure. -/
instance timeLaw_isProbabilityMeasure : IsProbabilityMeasure timeLaw :=
  show IsProbabilityMeasure (volume : Measure unitInterval) from inferInstance

/-! ### Item 1 -/

/-- The σ-algebra `usualBrownianSigma P t` lies below the `P`-null-measurable σ-algebra (the `P`-completion of
Borel). -/
theorem usualBrownianSigma_le_nullMeasurableSpace (P : Measure BrownianPath) (t : Time) :
    @LE.le (MeasurableSpace BrownianPath) _ (usualBrownianSigma P t)
      (NullMeasurableSpace.instMeasurableSpace (μ := P)) := by
  have ht : (t : ℝ) < ((2 : ℝ≥0) : ℝ) := by
    have := unitInterval.le_one t
    simp only [NNReal.coe_ofNat]; linarith
  refine le_trans (iInf_le _ ⟨2, ht⟩) (sup_le (iSup_le fun r => ?_) ?_)
  · -- `comap (brownianEval r) borel ≤ borel ≤ null-measurable`
    intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    have hmeas : Measurable (brownianEval r.val) :=
      (continuous_eval_const (r.val : ℝ≥0) : Continuous fun ω : BrownianPath => ω r.val).measurable
    exact (hmeas hu).nullMeasurableSet
  · -- generators of `nullSigma P` are `P`-null sets
    refine MeasurableSpace.generateFrom_le fun s hs => ?_
    exact NullMeasurableSet.of_null hs

/-- Item 1 in set form: every `usualBrownianSigma P t`-measurable set is `P`-null-measurable. -/
theorem usualBrownianSigma_le_completion (P : Measure BrownianPath) (t : Time) :
    ∀ s : Set BrownianPath, MeasurableSet[usualBrownianSigma P t] s → NullMeasurableSet s P :=
  fun s hs => usualBrownianSigma_le_nullMeasurableSpace P t s hs

/-! ### Item 2 -/

/-- Generic form of the time integral: if `(s, ω) ↦ w s ω` is jointly measurable on `Iic 1 × Ω`, then
`ω ↦ ∫ m w(·, ω) dt` is measurable on `Ω`. -/
theorem measurable_timeIntegral_of_Iic_one {Ω : Type*} [MeasurableSpace Ω] (m : Trial)
    (w : Time → Ω → ℝ)
    (h : Measurable (fun p : Set.Iic (1 : Time) × Ω => w p.1.val p.2)) :
    Measurable fun ω => ∫ t, m t * w t ω ∂timeLaw := by
  have hemb : Measurable (fun p : Time × Ω =>
      ((⟨p.1, Set.mem_Iic.2 (show (p.1 : ℝ) ≤ ((1 : Time) : ℝ) from unitInterval.le_one p.1)⟩ :
        Set.Iic (1 : Time)), p.2)) :=
    (measurable_fst.subtype_mk).prodMk measurable_snd
  have hw : Measurable (fun p : Time × Ω => w p.1 p.2) := h.comp hemb
  have hg : Measurable (fun p : Time × Ω => m p.1 * w p.1 p.2) :=
    (m.measurable.comp measurable_fst).mul hw
  exact (hg.stronglyMeasurable.integral_prod_left' (μ := timeLaw)).measurable

/-- The control drift `ω ↦ ∫ m v(·, ω) dt` of a progressive control is `P`-null-measurable. -/
theorem nullMeasurable_drift (P : Measure BrownianPath) (m : Trial)
    (v : Time → BrownianPath → ℝ) (hv : Progressive P v) :
    NullMeasurable (fun ω => ∫ t, m t * v t ω ∂timeLaw) P := by
  have h1 : @Measurable BrownianPath ℝ (usualBrownianSigma P 1) _
      (fun ω => ∫ t, m t * v t ω ∂timeLaw) :=
    @measurable_timeIntegral_of_Iic_one BrownianPath (usualBrownianSigma P 1) m v (hv 1)
  exact h1.mono (usualBrownianSigma_le_nullMeasurableSpace P 1) le_rfl

/-- The payoff integrand of a progressive control is `P`-null-measurable. -/
theorem nullMeasurable_payoff_integrand (P : Measure BrownianPath) (f : ℝ →ᵇ ℝ) (m : Trial)
    (v : Time → BrownianPath → ℝ) (hv : Progressive P v) :
    NullMeasurable (fun ω => f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw)) P := by
  have hB : NullMeasurable (brownianEval 1) P :=
    ((continuous_eval_const (1 : ℝ≥0) : Continuous fun ω : BrownianPath => ω 1).measurable).nullMeasurable
  have hD := nullMeasurable_drift P m v hv
  have hsum : @Measurable (NullMeasurableSpace BrownianPath P) ℝ _ _
      (fun ω => brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw) :=
    Measurable.add hB.measurable' hD.measurable'
  exact f.continuous.measurable.comp hsum

/-- Item 2: the payoff integrand is `AEStronglyMeasurable` for `P`, so the outer Bochner integral of
`controlPayoff` is never the junk value coming from non-measurability. -/
theorem payoff_integrand_aestronglyMeasurable (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (f : ℝ →ᵇ ℝ) (m : Trial) (v : Time → BrownianPath → ℝ) (hv : Progressive P v) :
    AEStronglyMeasurable (fun ω => f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw)) P :=
  (nullMeasurable_payoff_integrand P f m v hv).aemeasurable.aestronglyMeasurable

/-- Item 2: the payoff integrand is `P`-integrable (bounded by `‖f‖`). -/
theorem payoff_integrand_integrable (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (f : ℝ →ᵇ ℝ) (m : Trial) (v : Time → BrownianPath → ℝ) (hv : Progressive P v) :
    Integrable (fun ω => f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw)) P :=
  Integrable.of_bound (C := ‖f‖) (payoff_integrand_aestronglyMeasurable P f m v hv)
    (Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)

/-! ### Item 3 -/

/-- Each admissible payoff is at most `‖f‖`, proved through the genuine (integrable) integral. -/
theorem controlPayoff_le (P : Measure BrownianPath) [IsProbabilityMeasure P] (f : ℝ →ᵇ ℝ) (m : Trial)
    (v : Time → BrownianPath → ℝ) (hv : Progressive P v) (hc : controlCost P m v < ∞) :
    controlPayoff P f m v ≤ ‖f‖ := by
  have _hc := hc
  have hint := payoff_integrand_integrable P f m v hv
  have h1 : (∫ ω, f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw) ∂P) ≤ ∫ _ω, ‖f‖ ∂P :=
    integral_mono hint (integrable_const _) fun ω =>
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm _)
  have h2 : (0 : ℝ) ≤ (controlCost P m v).toReal / 2 := by positivity
  simp only [integral_const, probReal_univ, one_smul] at h1
  unfold controlPayoff
  linarith

/-- Any payoff value (admissible or not) is at most `‖f‖`; used for boundedness of the admissible set. -/
theorem controlPayoff_le_norm (P : Measure BrownianPath) [IsProbabilityMeasure P] (f : ℝ →ᵇ ℝ)
    (m : Trial) (v : Time → BrownianPath → ℝ) : controlPayoff P f m v ≤ ‖f‖ := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := ‖f‖)
    (f := fun ω => f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw))
    (Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have h2 : (0 : ℝ) ≤ (controlCost P m v).toReal / 2 := by positivity
  simp only [probReal_univ, mul_one] at h1
  have h3 := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ h1)
  unfold controlPayoff
  linarith

/-- The zero control is progressive. -/
theorem progressive_zero (P : Measure BrownianPath) : Progressive P (fun _ _ => 0) :=
  fun _ => @measurable_const _ _ _ _ (0 : ℝ)

/-- The zero control has zero cost. -/
theorem controlCost_zero (P : Measure BrownianPath) (m : Trial) :
    controlCost P m (fun _ _ => 0) = 0 := by
  simp [controlCost]

/-- The zero control's payoff is `∫ f(B_1) dP ≥ -‖f‖`. -/
theorem neg_norm_le_controlPayoff_zero (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (f : ℝ →ᵇ ℝ) (m : Trial) : -‖f‖ ≤ controlPayoff P f m (fun _ _ => 0) := by
  have h1 := norm_integral_le_of_norm_le_const (μ := P) (C := ‖f‖)
    (f := fun ω => f (brownianEval 1 ω + ∫ t, m t * (fun _ _ => (0 : ℝ)) t ω ∂timeLaw))
    (Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  simp only [probReal_univ, mul_one] at h1
  have h3 := (neg_abs_le _).trans' (neg_le_neg ((Real.norm_eq_abs _) ▸ h1))
  unfold controlPayoff
  rw [controlCost_zero]
  simpa using h3

/-- Item 3: the admissible set in `controlValue` is nonempty and bounded above by `‖f‖`, so `controlValue` is a true
supremum and lies in `[-‖f‖, ‖f‖]`. -/
theorem controlValue_bounds (P : Measure BrownianPath) [IsProbabilityMeasure P] (f : ℝ →ᵇ ℝ)
    (m : Trial) : -‖f‖ ≤ controlValue P f m ∧ controlValue P f m ≤ ‖f‖ := by
  set S : Set ℝ := {a | ∃ v : Time → BrownianPath → ℝ,
    Progressive P v ∧ controlCost P m v < ∞ ∧ a = controlPayoff P f m v} with hS
  have h0 : controlPayoff P f m (fun _ _ => 0) ∈ S :=
    ⟨_, progressive_zero P, by rw [controlCost_zero]; exact ENNReal.zero_lt_top, rfl⟩
  have hub : ∀ a ∈ S, a ≤ ‖f‖ := by
    rintro a ⟨v, hv, hc, rfl⟩
    exact controlPayoff_le P f m v hv hc
  have hbdd : BddAbove S := ⟨‖f‖, hub⟩
  refine ⟨(neg_norm_le_controlPayoff_zero P f m).trans (le_csSup hbdd h0), ?_⟩
  exact csSup_le ⟨_, h0⟩ hub

/-- The admissible set of `controlValue` is nonempty and bounded above (no `Real.sSup` junk). -/
theorem controlValue_set_nonempty_bddAbove (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (f : ℝ →ᵇ ℝ) (m : Trial) :
    ({a | ∃ v : Time → BrownianPath → ℝ,
      Progressive P v ∧ controlCost P m v < ∞ ∧ a = controlPayoff P f m v} : Set ℝ).Nonempty ∧
    BddAbove ({a | ∃ v : Time → BrownianPath → ℝ,
      Progressive P v ∧ controlCost P m v < ∞ ∧ a = controlPayoff P f m v} : Set ℝ) := by
  refine ⟨⟨_, _, progressive_zero P, by rw [controlCost_zero]; exact ENNReal.zero_lt_top, rfl⟩,
    ⟨‖f‖, ?_⟩⟩
  rintro a ⟨v, hv, hc, rfl⟩
  exact controlPayoff_le P f m v hv hc

end

end ClosureP

#print axioms ClosureP.usualBrownianSigma_le_nullMeasurableSpace
#print axioms ClosureP.usualBrownianSigma_le_completion
#print axioms ClosureP.payoff_integrand_aestronglyMeasurable
#print axioms ClosureP.payoff_integrand_integrable
#print axioms ClosureP.controlPayoff_le
#print axioms ClosureP.controlValue_bounds
#print axioms ClosureP.controlValue_set_nonempty_bddAbove
