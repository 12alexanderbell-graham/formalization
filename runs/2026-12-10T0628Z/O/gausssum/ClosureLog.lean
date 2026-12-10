import Closure.GaussSumLogLemmas

/-!
# Closure of the log-weighted `gausssum` readings (family O127) against `patterson_firstMoment`

Each reader's `∑_{Nπ ≤ X} G(π) log Nπ` is the frozen `primeCutoffSum` of `gaussAtPrime p * log (norm p)`
(bridges `primeSumA_eq`/`GA_eq`, `psumB_eq`/`GB_eq euler`, `sumC_eq`/`GC_eq` of `Closure.GaussSum`), and
`GaussSumLogLemmas.log_moment_frozen` derives the log-weighted asymptotic from the frozen first moment
by partial summation.
-/

namespace GaussSumLogClosure

open OAI.CubicFirstMoment (gaussAtPrime)
open GaussSumLogLemmas (clog log_moment_frozen)

theorem closure_A_reading_log_weighted :
    (type_of% @OAI.CubicFirstMoment.patterson_firstMoment) →
      type_of% @ReaderA.reading_log_weighted := by
  intro hF
  refine (log_moment_frozen hF).congr (fun X => ?_) (fun X => rfl)
  rw [GaussSumClosure.primeSumA_eq (fun p => ReaderA.G p * (Real.log (ReaderA.N p) : ℂ))
    (fun p => gaussAtPrime p * clog (OAI.CubicFirstMoment.norm p))
    (fun p hp => by rw [GaussSumClosure.GA_eq p hp]; rfl) X]
  rfl

theorem closure_B_readingLogWeighted :
    (type_of% @OAI.CubicFirstMoment.patterson_firstMoment) →
      type_of% @ReaderB.readingLogWeighted := by
  intro hF
  refine (log_moment_frozen hF).congr (fun X => ?_) (fun X => rfl)
  rw [GaussSumClosure.psumB_eq (fun π => ReaderB.G π * ((Real.log (ReaderB.Nrm π) : ℝ) : ℂ))
    (fun p => gaussAtPrime p * clog (OAI.CubicFirstMoment.norm p))
    (fun p hp => by rw [GaussSumClosure.GB_eq GaussSumClosure.euler p hp]; rfl) X,
    ← Complex.ofReal_mul]
  rfl

theorem closure_C_reading_log_weighted :
    (type_of% @OAI.CubicFirstMoment.patterson_firstMoment) →
      type_of% @ReaderC.reading_log_weighted := by
  intro hF
  refine (log_moment_frozen hF).congr (fun X => ?_) (fun X => rfl)
  unfold ReaderC.primaryLogSum
  rw [GaussSumClosure.sumC_eq
    (fun b => ReaderC.G b * ((Real.log (ReaderC.normE (b : ℂ)) : ℝ) : ℂ))
    (fun p => gaussAtPrime p * clog (OAI.CubicFirstMoment.norm p))
    (fun b hb => by rw [GaussSumClosure.GC_eq b hb]; rfl) X]
  rfl

end GaussSumLogClosure

#print axioms GaussSumLogClosure.closure_A_reading_log_weighted
#print axioms GaussSumLogClosure.closure_B_readingLogWeighted
#print axioms GaussSumLogClosure.closure_C_reading_log_weighted
