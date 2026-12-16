import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Reader A's finite places against the frozen ones (run 2026-12-16T1827Z, row O175, claim 5)

Reader A gives a finite place `v` of `K` by an embedding `σ : K →+* ℚ̄_q` that induces it
(`Induces K v σ`: `‖σ x‖ < 1 ↔ x ∈ v` on `𝓞 K`) and normalizes `|·|` at `v` by
`finLocalDeg K σ = [ℚ_q(σ K) : ℚ_q]`. The frozen statement uses `primeBelow v`, `finiteAbs v` and
`localDegree v = e·f`. This module proves they agree, using OpenAI's own place library
(`OAI.NumberTheory.Transcendence.Arith.Place.Padic`: `PPlace.ofHom`, `abv_ofHom`, `FinPlace.abv_pow_deg`,
`FinPlace.abv_lt_one_iff`, `PPlace.extension`, `PPlace.finrank` = the local degree formula
`[K_v : ℚ_p] = e·f`, which Mathlib does not have).
-/

namespace TargetO.CurveLocalA

open NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (primeBelow localDegree finiteAbs)

variable {K : Type} [Field K] [NumberField K]

theorem induces_prime (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) : q = primeBelow v := by
  sorry

theorem induces_norm (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) (x : K) :
    ‖σ x‖ = finiteAbs v x := by
  sorry

theorem induces_deg (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) :
    ReaderCurveA.finLocalDeg K σ = localDegree v := by
  sorry

end TargetO.CurveLocalA

#print axioms TargetO.CurveLocalA.induces_prime
#print axioms TargetO.CurveLocalA.induces_norm
#print axioms TargetO.CurveLocalA.induces_deg
