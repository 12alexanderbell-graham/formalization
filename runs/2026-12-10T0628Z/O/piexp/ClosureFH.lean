import ComparatorChallenges.PiExponent
import Readings.PiExp
import Closure.PiExpFlintHills

/-! # Target O, family O9 (irrationality exponent of π): Flint–Hills closures (run 2026-12-10T0628Z).
Frozen statement taken with `type_of%`, never retyped. The four Flint–Hills readings (the abstract's
corollary "Σ_{n≥1} 1/(n³ sin² n) converges"), left open on 2026-11-27, are closed from the first
conjunct of `OAI.PiExponent.main` (the "more precisely" bound) via `Closure.PiExpFlintHills`. -/

namespace TargetO.PiExp

theorem closure_A_readingPiExp_flintHills : (type_of% @OAI.PiExponent.main) →
    (type_of% @ReaderA.ReadingA.PiExp.readingPiExp_flintHills) := by
  intro h
  exact Closure.PiExpFlintHills.flintHills_tendsto h.1

theorem closure_A_readingPiExp_flintHills_summable : (type_of% @OAI.PiExponent.main) →
    (type_of% @ReaderA.ReadingA.PiExp.readingPiExp_flintHills_summable) := by
  intro h
  exact Closure.PiExpFlintHills.flintHills_summable h.1

theorem closure_B_reading_flint_hills : (type_of% @OAI.PiExponent.main) →
    (type_of% @ReaderB.ReadingO9B.reading_flint_hills) := by
  intro h
  exact Closure.PiExpFlintHills.flintHills_summable h.1

theorem closure_C_reading_corollary_flint_hills : (type_of% @OAI.PiExponent.main) →
    (type_of% @ReaderC.reading_corollary_flint_hills) := by
  intro h
  exact Closure.PiExpFlintHills.flintHills_summable h.1

end TargetO.PiExp

#print axioms TargetO.PiExp.closure_A_readingPiExp_flintHills
#print axioms TargetO.PiExp.closure_A_readingPiExp_flintHills_summable
#print axioms TargetO.PiExp.closure_B_reading_flint_hills
#print axioms TargetO.PiExp.closure_C_reading_corollary_flint_hills
