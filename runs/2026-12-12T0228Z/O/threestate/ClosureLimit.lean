import Closure.ThreeStateLimitCore
import Closure.ThreeStateAssemble

/-!
# O152 `threestate`: existence of the limit and monotonicity of `a_ℓ` (run 2026-12-12T0228Z)

Closes, outright and with no frozen statement, the six limit-existence readings (Proposition fnd:limit,
information degradation, for every admissible `λ`):
`ReaderB.readingRegLimitFinite`, `ReaderB.readingPoiLimitFinite`, `ReaderA.reading_limit_regular`,
`ReaderA.reading_limit_poisson`, `ReaderC.regular_limit_exists`, `ReaderC.poisson_limit_exists`.

Reader B from `ThreeStateLimit.limitExists_general` (module `LimitCore.lean`: `advE` antitone for any
offspring law of mass one, by data processing through the extension kernel `Ext`). Reader A through
`ThreeStateClosure.advB_reg_eq` / `advGW_eq_advB` (reader A's advantages are reader B's). Reader C through
`ThreeStateC.advC_eq_advB` (reader C's `advantage` is reader B's `advE`), with the antitone `ℝ≥0∞` sequence
converging to its infimum.
-/

open scoped ENNReal
open Filter Topology

namespace ThreeStateLimit

/-! ## Reader B -/

theorem closure_B_RegLimitFinite_limit : type_of% @ReaderB.readingRegLimitFinite :=
  fun b _ lam hl => limitExists_general (ReaderB.regPMF b) (ThreeStateClosure.regPMF_nonneg b)
    (ThreeStateClosure.regPMF_mass b) lam hl

theorem closure_B_PoiLimitFinite_limit : type_of% @ReaderB.readingPoiLimitFinite :=
  fun d _ lam hl => limitExists_general (ReaderB.poiPMF d) (ThreeStateClosure.poiPMF_nonneg d)
    (ThreeStateClosure.poiPMF_mass d) lam hl

/-! ## Reader A -/

theorem closure_A_regular_limit : type_of% @ReaderA.reading_limit_regular := by
  intro b hb lam h1 h2
  rw [← ThreeStateClosure.advB_reg_eq b lam ⟨h1, h2⟩]
  exact (closure_B_RegLimitFinite_limit b hb lam ⟨h1, h2⟩).2

theorem closure_A_poisson_limit : type_of% @ReaderA.reading_limit_poisson := by
  intro d hd lam h1 h2
  rw [ThreeStateClosure.advGW_eq_advB d lam h1 h2]
  exact (closure_B_PoiLimitFinite_limit d hd lam ⟨h1, h2⟩).2

/-! ## Reader C -/

theorem limit_of_antitone_ennreal {a : ℕ → ℝ≥0∞} (ha : Antitone a) :
    ∃ L : ℝ≥0∞, Tendsto a atTop (𝓝 L) ∧ Antitone a :=
  ⟨⨅ n, a n, tendsto_atTop_iInf ha, ha⟩

theorem C_poisson_weight (d : ℝ) (hd : 0 ≤ d) :
    (fun k : ℕ => Real.exp (-d) * d ^ k / (k.factorial : ℝ)) = ReaderB.poiPMF d := by
  funext k
  rw [ReaderB.poiPMF, ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal d hd]

theorem closure_C_regular_limit : type_of% @ReaderC.regular_limit_exists := by
  intro b _ lam hlam
  have hl : ReaderB.Admissible lam := hlam
  have e : ReaderC.advRegular b lam = ReaderB.advE (ReaderB.regPMF b) lam :=
    funext fun ℓ => ThreeStateC.advC_eq_advB (ReaderB.regPMF b) (ThreeStateClosure.regPMF_nonneg b)
      lam hlam.1 hlam.2 ℓ
  rw [e]
  exact limit_of_antitone_ennreal (advE_antitone _ (ThreeStateClosure.regPMF_nonneg b)
    (ThreeStateClosure.regPMF_mass b) lam hl)

theorem closure_C_poisson_limit : type_of% @ReaderC.poisson_limit_exists := by
  intro d hd lam hlam
  have hl : ReaderB.Admissible lam := hlam
  have e : ReaderC.advPoisson d lam = ReaderB.advE (ReaderB.poiPMF d) lam := by
    funext ℓ
    unfold ReaderC.advPoisson
    rw [C_poisson_weight d (by linarith)]
    exact ThreeStateC.advC_eq_advB (ReaderB.poiPMF d) (ThreeStateClosure.poiPMF_nonneg d)
      lam hlam.1 hlam.2 ℓ
  rw [e]
  exact limit_of_antitone_ennreal (advE_antitone _ (ThreeStateClosure.poiPMF_nonneg d)
    (ThreeStateClosure.poiPMF_mass d) lam hl)

end ThreeStateLimit

#print axioms ThreeStateLimit.closure_B_RegLimitFinite_limit
#print axioms ThreeStateLimit.closure_B_PoiLimitFinite_limit
#print axioms ThreeStateLimit.closure_A_regular_limit
#print axioms ThreeStateLimit.closure_A_poisson_limit
#print axioms ThreeStateLimit.closure_C_regular_limit
#print axioms ThreeStateLimit.closure_C_poisson_limit
