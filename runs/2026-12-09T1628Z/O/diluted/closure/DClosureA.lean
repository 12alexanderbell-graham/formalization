import Closure.DClosureB
import Closure.DModelA
import Closure.DFunA

/-!
# Closure.DClosureA: reader A's statement is equivalent to the frozen statement

`A_Stmt` is the type of `ReaderDA.reading_main`, checked by `rfl` against `type_of%` (no proof term of the
`sorry`ed reading is used). `frozen_iff_A : FrozenDil ↔ A_Stmt`.

* A ⇒ frozen: an admissible `M` gives reader A's data (`frozen_to_readerA_data`); reader A's limit `L` of
  `F_{n+1}` satisfies `↑L = ⨅ r, Phi … = ↑(variationalValue M)` in `EReal` (`variationalValue_eq_iInf_PhiA`),
  so `L = variationalValue M`, and `F_{n+1} = pressure M (n+1)` (`tendsto_FN_iff_pressure`).
* frozen ⇒ A: reader A's data give an admissible model with the same marginal, field, density and `F_{n+1}`
  (`readerA_data_to_frozen`); take `L := variationalValue M`.

Reader A's second claim `reading_wellposed` is proved outright in `Closure.DWellA` (`A_wellposed`).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

set_option linter.unusedVariables false in
/-- Reader A's statement, as a proposition (binders copied from `ReaderDA.reading_main`). -/
def A_Stmt : Prop :=
  ∀ (p : ℕ) (hp2 : 2 ≤ p) (hpe : Even p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ] (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hint : ReaderDA.Integrability μθ μh) (hfac : ReaderDA.FactorizationPositivity p μθ),
    ∃ L : ℝ, Tendsto (fun n : ℕ => ReaderDA.FN p α μθ μh (n + 1)) atTop (𝓝 L) ∧
      (L : EReal) = ⨅ r : ℕ, ReaderDA.Phi p α μθ μh r

/-- `A_Stmt` is literally the statement of reader A's `reading_main`. -/
theorem A_type_check : A_Stmt = type_of% @ReaderDA.reading_main := rfl

theorem frozen_of_A (hA : A_Stmt) : FrozenDil := by
  intro p M hM
  obtain ⟨⟨hp, hp2, hα, hint, hfac⟩, _, htend⟩ := frozen_to_readerA_data M hM
  obtain ⟨L, hL, hLe⟩ := hA p hp2 hp (M.alpha : ℝ) hα (thetaLaw M) M.field.toMeasure hint hfac
  have hv := variationalValue_eq_iInf_PhiA M hM
  have hLv : L = variationalValue M := by
    have : (L : EReal) = (variationalValue M : EReal) := by rw [hLe, hv]
    exact_mod_cast this
  rw [← hLv]
  exact (htend L).1 hL

theorem A_of_frozen (hF : FrozenDil) : A_Stmt := by
  intro p hp2 hpe α hα μθ _ μh _ hint hfac
  obtain ⟨M, hM, hθ, hh, hα', _, htend⟩ := readerA_data_to_frozen hpe hp2 hα μh hint hfac
  subst hθ hh hα'
  refine ⟨variationalValue M, (htend _).2 (hF M hM), ?_⟩
  exact variationalValue_eq_iInf_PhiA M hM

/-- **Closure of reader A.** -/
theorem frozen_iff_A : FrozenDil ↔ A_Stmt := ⟨A_of_frozen, frozen_of_A⟩

/-- All three blind readings are equivalent to each other through the frozen statement. -/
theorem A_iff_B : A_Stmt ↔ B_Stmt := frozen_iff_A.symm.trans frozen_iff_B

end ClosureD

#print axioms ClosureD.A_type_check
#print axioms ClosureD.frozen_of_A
#print axioms ClosureD.A_of_frozen
#print axioms ClosureD.frozen_iff_A
#print axioms ClosureD.A_iff_B
