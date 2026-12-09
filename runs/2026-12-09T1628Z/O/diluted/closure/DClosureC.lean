import Closure.DFunC
import Closure.DClosureB

/-!
# Closure.DClosureC: reader C's statement is equivalent to the frozen statement

`FrozenDil` (from `Closure.DClosureB`) is the type of `OAI.DilutedSpinGlass.mezard_parisi` and
`C_Stmt` the type of `ReaderDC.reading_main` (binders and conclusion copied verbatim), each checked
by `rfl` against `type_of%` of the theorem (no proof term of either `sorry`ed theorem is used).
`frozen_iff_C : FrozenDil ↔ C_Stmt`.

* C ⇒ frozen: an admissible `M` gives all of reader C's hypotheses for
  `(M.alpha, thetaLaw M, M.field)` (`frozen_to_readerC_data`), the same `F_N` for every `N`;
  reader C's conclusion gives `L` with `Tendsto … (𝓝 L)` and `L = ⨅ r, Phi_r`, and
  `variationalValue M = ⨅ r, Phi_r` (`variationalValue_eq_iInf_PhiC`), so `L = variationalValue M`.
* frozen ⇒ C: reader C's data give an admissible model with the same θ-law, field law, density and
  `F_N` (`readerC_data_to_frozen`); take `L := variationalValue M`, which is `⨅ r, Phi_r` on reader
  C's data (`variationalValue_eq_iInf_PhiC_of_eq`).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

set_option linter.unusedVariables false in
/-- Reader C's statement, as a proposition (binders and conclusion copied verbatim from
`ReaderDC.reading_main`, names qualified; the unused binder names are kept verbatim). -/
def C_Stmt : Prop :=
  ∀ {p : ℕ} (α : ℝ) (hpeven : Even p) (hp : 2 ≤ p) (hα : 0 < α)
    (μθ : Measure (ReaderDC.Theta p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh]
    -- model:integrability
    (hint : Integrable (fun θ : ReaderDC.Theta p => ReaderDC.Bsup θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh)
    -- model:factorization and model:positivity: a representation of θ on some probability space
    (hfac : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (θ' : Ω → ReaderDC.Theta p) (a b : Ω → ℝ) (f : Fin p → Ω → Bool → ℝ),
      Measurable θ' ∧ Measurable a ∧ Measurable b ∧ (∀ ℓ, Measurable (f ℓ)) ∧
      P.map θ' = μθ ∧
      (∀ ω (s : Fin p → Bool), Real.exp (θ' ω s) = a ω * (1 + b ω * ∏ ℓ : Fin p, f ℓ ω (s ℓ))) ∧
      (∀ ω, 0 < a ω) ∧
      (∀ s : Fin p → Bool, ∀ᵐ ω ∂P, |b ω * ∏ ℓ : Fin p, f ℓ ω (s ℓ)| < 1) ∧
      iIndepFun (fun ℓ => f ℓ) P ∧
      (∀ ℓ ℓ', P.map (f ℓ) = P.map (f ℓ')) ∧
      Indep (MeasurableSpace.comap b inferInstance)
        (⨆ ℓ, MeasurableSpace.comap (f ℓ) inferInstance) P ∧
      (∀ n : ℕ, 1 ≤ n → Integrable (fun ω => (-b ω) ^ n) P ∧ 0 ≤ ∫ ω, (-b ω) ^ n ∂P)),
    ∃ L : ℝ, Tendsto (ReaderDC.pressure (p := p) α μθ μh) atTop (𝓝 L) ∧
      L = ⨅ r : ℕ, ReaderDC.Phi (p := p) α μθ μh r

/-- `C_Stmt` is literally the statement of `ReaderDC.reading_main`. -/
theorem C_type_check : C_Stmt = type_of% @ReaderDC.reading_main := rfl

theorem frozen_of_C (hC : C_Stmt) : FrozenDil := by
  intro p M hM
  obtain ⟨⟨hp, hp2, hα, hint, hfac⟩, hpress⟩ := frozen_to_readerC_data M hM
  obtain ⟨L, hL, hLeq⟩ :=
    hC (M.alpha : ℝ) hp hp2 hα (thetaLaw M) M.field.toMeasure hint hfac
  have e1 : pressure M =
      ReaderDC.pressure (p := p) (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure :=
    funext hpress
  rw [e1, variationalValue_eq_iInf_PhiC M hM, ← hLeq]
  exact hL

theorem C_of_frozen (hF : FrozenDil) : C_Stmt := by
  intro p α hpeven hp hα μθ _ μh _ hint hfac
  obtain ⟨M, hM, hθ, hh, hαM, hpress⟩ := readerC_data_to_frozen hpeven hp hα μh hint hfac
  refine ⟨variationalValue M, ?_, variationalValue_eq_iInf_PhiC_of_eq M hM hαM hθ hh⟩
  have e1 : ReaderDC.pressure (p := p) α μθ μh = pressure M := (funext hpress).symm
  rw [e1]
  exact hF M hM

/-- **Closure of reader C.** -/
theorem frozen_iff_C : FrozenDil ↔ C_Stmt := ⟨C_of_frozen, frozen_of_C⟩

/-- Readers B and C are equivalent (through the frozen statement). -/
theorem B_iff_C : B_Stmt ↔ C_Stmt := frozen_iff_B.symm.trans frozen_iff_C

end ClosureD

#print axioms ClosureD.C_type_check
#print axioms ClosureD.frozen_of_C
#print axioms ClosureD.C_of_frozen
#print axioms ClosureD.frozen_iff_C
#print axioms ClosureD.B_iff_C
