import Closure.DFunB

/-!
# Closure.DClosureB: reader B's statement is equivalent to the frozen statement

`FrozenDil` is the type of `OAI.DilutedSpinGlass.mezard_parisi` and `B_Stmt` the type of
`ReaderDB.reading_main`, each checked by `rfl` against `type_of%` of the theorem (no proof term of
either `sorry`ed theorem is used). `frozen_iff_B : FrozenDil ↔ B_Stmt`.

* B ⇒ frozen: an admissible `M` gives reader data (`frozen_to_reader_data`: `thetaLaw M`,
  `M.field`, `M.alpha`, `repOfModel`), `pressure M = Fpress …` and
  `variationalValue M = ⨅ r, Phi …` (`variationalValue_eq_iInf_Phi`).
* frozen ⇒ B: reader data `(μθ, μh, α, R)` give the admissible model `modelOfRep α R μh` with
  `thetaLaw = μθ`, field `μh`, density `α`, the same `F_N`, and `Phi` transported by `Phi_congr`.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

/-- The frozen statement, as a proposition. -/
def FrozenDil : Prop :=
  ∀ {p : ℕ} (M : Model p), Admissible M → Tendsto (pressure M) atTop (𝓝 (variationalValue M))

/-- Reader B's statement, as a proposition (binders copied from `ReaderDB.reading_main`). -/
def B_Stmt : Prop :=
  ∀ (p : ℕ) (_hp : Even p) (_hp2 : 2 ≤ p) (α : ℝ) (_hα : 0 < α)
    (μθ : Measure (ReaderDB.Theta p)) (μh : Measure ℝ) [IsProbabilityMeasure μθ]
    [IsProbabilityMeasure μh]
    (_hint : Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh)
    (_hfac : ∃ R : ReaderDB.Representation p μθ, R.Positive),
    Tendsto (fun N : ℕ => ReaderDB.Fpress μθ μh α N) atTop (𝓝 (⨅ r : ℕ, ReaderDB.Phi α μθ μh r))

/-- `FrozenDil` is literally the statement of `mezard_parisi`. -/
theorem frozen_type_check : FrozenDil = type_of% @OAI.DilutedSpinGlass.mezard_parisi := rfl

/-- `B_Stmt` is literally the statement of `reading_main`. -/
theorem B_type_check : B_Stmt = type_of% @ReaderDB.reading_main := rfl

theorem frozen_of_B (hB : B_Stmt) : FrozenDil := by
  intro p M hM
  obtain ⟨⟨hp, hp2, hα, hint, hfac⟩, hpress⟩ := frozen_to_reader_data M hM
  have h := hB p hp hp2 (M.alpha : ℝ) hα (thetaLaw M) M.field.toMeasure hint hfac
  have e1 : pressure M =
      fun N : ℕ => ReaderDB.Fpress (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) N :=
    funext hpress
  rw [e1, variationalValue_eq_iInf_Phi M hM]
  exact h

theorem B_of_frozen (hF : FrozenDil) : B_Stmt := by
  intro p hp hp2 α hα μθ μh _ _ hint hfac
  obtain ⟨R, hR⟩ := hfac
  have hM := admissible_modelOfRep hp hp2 hα μh R hR hint
  have h := hF (modelOfRep α R μh) hM
  rw [tendsto_Fpress_iff_modelOfRep hα.le μh R hint]
  have hv : variationalValue (modelOfRep α R μh) = ⨅ r : ℕ, ReaderDB.Phi α μθ μh r := by
    rw [variationalValue_eq_iInf_Phi _ hM]
    congr 1
    funext r
    rw [modelOfRep_alpha hα.le]
    exact Phi_congr (modelOfRep_theta α R μh) (modelOfRep_field α R μh) α r
  rw [← hv]
  exact h

/-- **Closure of reader B.** -/
theorem frozen_iff_B : FrozenDil ↔ B_Stmt := ⟨B_of_frozen, frozen_of_B⟩

end ClosureD

#print axioms ClosureD.frozen_type_check
#print axioms ClosureD.B_type_check
#print axioms ClosureD.frozen_of_B
#print axioms ClosureD.B_of_frozen
#print axioms ClosureD.frozen_iff_B
