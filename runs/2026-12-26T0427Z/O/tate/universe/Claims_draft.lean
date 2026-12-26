import Closure.UnivTateBAssembly
import Closure.UnivReaderLower
import Closure.TateBClose

/-!
# DRAFT, NOT COMPILED (imports `Transport_draft.lean`'s `integral_lift`, `rational_lift`, which are not compiled).
# O176 TateDivisorsSurface, reader B: both reading claims at EVERY universe, from OpenAI's frozen theorems
(run 2026-12-26T0427Z)

The end of reader B's universe route (`runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`). Given reader B's data at
universe `u` (`k` finite, `f : X ⟶ Spec k` smooth of relative dimension 2 and projective in reader B's sense, `ℓ`
prime with `ℓ ≠ 0` in `k`, `K` an algebraic closure of `k`):

1. `UnivReaderLower.reader_lower` lowers `(k, X, f)` to `(k₀, X₀, f₀)` at universe 0 with OpenAI's three hypotheses
   (`Smooth f₀`, `Projective f₀`, `krullDim X₀ ≤ 2`);
2. OpenAI's frozen `Comparator.tate_divisors_surface_integral` (resp. `tate_divisors_surface`) at
   `(k₀, X₀, f₀, AlgebraicClosure k₀)` gives reader B's claim there (`TateBClose.integral_of`, `rational_of`);
3. `UnivTateBAssembly.integral_lift` (resp. `rational_lift`) moves it to `(k, X, f, K)`.

**`closure_B_integral_univ`** and **`closure_B_rational_univ`** have exactly the types of reader B's
`ReaderTateB.reading_tate_integral.{u}` and `ReaderTateB.reading_tate_rational.{u}`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry OAI.ArithmeticGeometry.FunctionField

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

namespace UnivTateBClaims

/-- **Reader B's integral Tate claim at every universe, from OpenAI's frozen integral theorem.** -/
theorem closure_B_integral_univ : type_of% @ReaderTateB.reading_tate_integral.{u} := by
  intro k _ _ X f _ hf ℓ _ hℓ K _ _ _
  obtain ⟨k₀, _, _, c, X₀, f₀, eX, h1, _, hsm, hP, hD⟩ := reader_lower k X f hf
  have hℓ₀ := UnivTateBAssembly.hℓ₀ c ℓ hℓ
  obtain ⟨P, hPl⟩ := Comparator.tate_divisors_surface_integral
  obtain ⟨T, hT⟩ := hPl ℓ
  exact UnivTateBAssembly.integral_lift c f₀ f eX h1 K ℓ hℓ
    (TateBClose.integral_of f₀ (AlgebraicClosure k₀) T hℓ₀
      (hT k₀ X₀ f₀ hP hD (AlgebraicClosure k₀) hℓ₀))

/-- **Reader B's rational Tate claim at every universe, from OpenAI's frozen rational theorem.** -/
theorem closure_B_rational_univ : type_of% @ReaderTateB.reading_tate_rational.{u} := by
  intro k _ _ X f _ hf ℓ _ hℓ K _ _ _
  obtain ⟨k₀, _, _, c, X₀, f₀, eX, h1, _, hsm, hP, hD⟩ := reader_lower k X f hf
  have hℓ₀ := UnivTateBAssembly.hℓ₀ c ℓ hℓ
  obtain ⟨P, hPl⟩ := Comparator.tate_divisors_surface
  obtain ⟨T, hT⟩ := hPl ℓ
  exact UnivTateBAssembly.rational_lift c f₀ f eX h1 K ℓ hℓ
    (TateBClose.rational_of f₀ (AlgebraicClosure k₀) T hℓ₀
      (hT k₀ X₀ f₀ hP hD (AlgebraicClosure k₀) hℓ₀))

end UnivTateBClaims

#print axioms UnivTateBClaims.closure_B_integral_univ
#print axioms UnivTateBClaims.closure_B_rational_univ
