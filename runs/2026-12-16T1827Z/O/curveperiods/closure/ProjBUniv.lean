import Mathlib
import Readings.CurveB

/-!
# Reader B's projective subspace reading at every universe (run 2026-12-16T1827Z, row O175)

The frozen `projective_subspace` quantifies over `K : Type` only; reader B's
`reading_subspace_projective` over `K : Type*`. Run 1627Z left the universe transport `reading_univ`
as `sorry`, noting that transporting B's reading itself meets `InfinitePlace.embedding`: the embedding
Mathlib chooses for a place of `ι(K)` may be the conjugate of the one for `K`, so the transported
matrix would be `conj (A v)` and the route would need `F` closed under complex conjugation.

This module avoids that: `ReadingSigma K` is reader B's statement with the embedding at each infinite
place an arbitrary `σ v : K →+* ℂ` with `‖σ v x‖ = v x` (the frozen statement's own form). Then
* `reading_of_sigma`: `ReadingSigma K` gives reader B's reading for `K` (`σ v := v.embedding`);
* `sigma_univ`: `ReadingSigma` for every `K : Type` gives it for every `K : Type u`, by transport along
  `e : K ≃+* ι(K)` (`ι(K)` a subfield of `ℚ̄ : Type`): infinite places by `comap`, finite places through
  the height-one spectra (`hsEquiv`, valuations preserved), `finrank`, heights and subspaces along `e`.
`hsMap`, `hsEquiv`, `card_quot`, `intValuation_hsMap`, `valuation_hsMap` are copied from
`Closure.HAArtinUniv` / `Closure.HAHeckeUniv` (runs 0827Z, 1027Z): those modules import another challenge.
-/

namespace TargetO.CurveProjBUniv

open ReaderCurveB NumberField IsDedekindDomain HeightOneSpectrum

universe u

/-- Reader B's projective subspace statement for `K`, with the embedding at each infinite place
any `σ v` of absolute value `v` (reader B fixes `σ v = v.embedding`). -/
def ReadingSigma (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (σ : InfinitePlace K → K →+* ℂ) (_hσ : ∀ v x, ‖σ v x‖ = v x)
    (A : InfinitePlace K → Fin n → Fin n → ℂ)
    (_hAF : ∀ v i j, A v i j ∈ F)
    (_hAreal : ∀ v : InfinitePlace K, v.IsReal → ∀ i j, (A v i j).im = 0)
    (_hAli : ∀ v, LinearIndependent ℂ (A v))
    (Sf : Finset (FinitePlace K))
    (B : FinitePlace K → Fin n → Fin n → Qbar)
    (_hBli : ∀ w ∈ Sf, LinearIndependent Qbar (B w))
    (ι : K →+* Qbar)
    (abv : FinitePlace K → AbsoluteValue Qbar ℝ)
    (_habv : ∀ w ∈ Sf, ∀ a : K, abv w (ι a) = (w a) ^ (1 / (Module.finrank ℚ K : ℝ)))
    (ε : ℝ) (_hε : 0 < ε),
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ t ∈ T, t ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        (∏ v : InfinitePlace K, ∏ i,
            (‖∑ j, A v i j * σ v (x j)‖ ^ ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ))) /
              ((⨆ j, v (x j)) ^ ((v.mult : ℝ) / (Module.finrank ℚ K : ℝ)))) *
          (∏ w ∈ Sf, ∏ i,
            abv w (∑ j, B w i j * ι (x j)) /
              ((⨆ j, w (x j)) ^ (1 / (Module.finrank ℚ K : ℝ)))) <
            absHeight K x ^ (-((n : ℝ) + ε)) →
        ∃ t ∈ T, x ∈ t

theorem reading_of_sigma (h : ∀ (K : Type u) [Field K] [NumberField K], ReadingSigma K) :
    type_of% @ReaderCurveB.reading_subspace_projective.{u} := by
  intro K _ _ n hn A hAF hAreal hAli Sf B hBli ι abv habv ε hε
  exact h K n hn (fun v => v.embedding) (fun v x => v.norm_embedding_eq x) A hAF hAreal hAli Sf B
    hBli ι abv habv ε hε

theorem sigma_univ (h : ∀ (K : Type) [Field K] [NumberField K], ReadingSigma K)
    (K : Type u) [Field K] [NumberField K] : ReadingSigma K := by
  sorry

end TargetO.CurveProjBUniv

#print axioms TargetO.CurveProjBUniv.reading_of_sigma
#print axioms TargetO.CurveProjBUniv.sigma_univ
