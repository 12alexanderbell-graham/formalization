import Mathlib
import Readings.PadicA
import Readings.PadicB
import Readings.PadicC
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge

/-!
# Work in progress: Gross–Kuz'min closures (sorry)

Not done. What each needs:

* Common to A, B, C (frozen ⇒ reading): rationality of the local-norm logarithm,
  `∑_{σ inducing v} log σ(u) ∈ algebraMap ℚ_[p] ℂ_[p]`, for `u ∈ Fˣ`. Without it the frozen
  `logNorm` is an `epsilon` junk value and the frozen equivalence says nothing about the
  readings' `ℂ_p`-valued vectors. OpenAI proves it via completions
  (`Arith/Place/Padic.lean`, `PPlace.extensionEquiv`, `Algebra.norm_eq_prod_embeddings`,
  `Consequences/GrossKuzmin.lean: NormLog.sum_fiber`), ~1–2k lines of infrastructure.
* p-unit sets: `(Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ` (frozen) vs B/C's valuation description
  (`v(u) = 1` for `v ∤ p`) vs A's `∃ n, IsIntegral (p^n u) ∧ IsIntegral (p^n u⁻¹)`.
* A and C only: places above `p` as classes of embeddings under equal norms vs
  `HeightOneSpectrum` primes containing `p` (needs: every prime above `p` is induced by an
  embedding into `ℂ_p`, and the induced absolute value is determined by the prime).
* A: local norm is `logp (∏ σ u)` (= `∑ log σ u` by multiplicativity, all factors nonzero);
  C: `finprod`, same.
* Converse B ⇒ frozen avoids rationality (B's span equality itself forces every vector into
  `ℚ_p`), so it only needs the p-unit identification.
-/

namespace TargetO.PadicReg

theorem gross_kuzmin_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicA.reading_gross_kuzmin := by
  sorry

theorem gross_kuzmin_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicB.reading_gross_kuzmin := by
  sorry

theorem gross_kuzmin_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicC.reading_gross_kuzmin := by
  sorry

end TargetO.PadicReg
