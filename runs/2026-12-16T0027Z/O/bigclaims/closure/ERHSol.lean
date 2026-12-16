import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip
import Closure.BigERH

/-! # Target O, family 384: the readers' ERH readings, unconditionally (run 2026-12-16T0027Z).
`Closure.BigERH` proves every reader's `reading_erh` from the frozen `extended_riemann_hypothesis` and
`CriticalLineExists`, the verbatim type of OpenAI's `dedekindZeta_criticalLine`. This file proves that hypothesis
with the proof term of OpenAI's `Main.lean` (line 16-21), from the same seven imports (`Main` itself cannot be
imported next to the challenge: both declare `riemannHypothesis`), and states the closures without it.
Built only inside the replay (the library's closure is 1,078 modules). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain
open scoped Classical

theorem closure_criticalLine_copy : TargetO.BigERHHyp.CriticalLineExists :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace TargetO.BigERHSol

universe u

theorem erh_closes_A : type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} →
    type_of% @ReaderBigA.reading_erh.{u} :=
  TargetO.BigERH.ERH_closes_A OAI.NumberTheory.ExtendedRiemannHypothesis.closure_criticalLine_copy

theorem erh_closes_B : type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} →
    type_of% @ReaderBigB.reading_erh.{u} :=
  TargetO.BigERH.ERH_closes_B OAI.NumberTheory.ExtendedRiemannHypothesis.closure_criticalLine_copy

theorem erh_closes_C : type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{0} →
    type_of% @ReaderBigC.reading_erh :=
  TargetO.BigERH.ERH_closes_C OAI.NumberTheory.ExtendedRiemannHypothesis.closure_criticalLine_copy

theorem C_implies_erh : type_of% @ReaderBigC.reading_erh →
    type_of% @OAI.NumberTheory.ERH.extended_riemann_hypothesis.{u} :=
  TargetO.BigERH.C_implies_ERH OAI.NumberTheory.ExtendedRiemannHypothesis.closure_criticalLine_copy

end TargetO.BigERHSol

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.closure_criticalLine_copy
#print axioms TargetO.BigERHSol.erh_closes_A
#print axioms TargetO.BigERHSol.erh_closes_B
#print axioms TargetO.BigERHSol.erh_closes_C
