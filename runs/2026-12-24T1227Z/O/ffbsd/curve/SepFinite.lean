import Mathlib

/-!
# Finiteness of an integral extension inside a separable field extension (general tool, Mathlib only)

Run 2026-12-24T1227Z, piece (i) of the curve-model route (`../CURVE_ROUTE.md`). OpenAI's
`AlgebraicGeometry.Scheme.Hom.finite_fromNormalization` (`Geo/Scheme/Normalize.lean`) proves the normalization of a
scheme locally of finite type over a field `k` in a finitely generated field is finite, but only under
`[CharZero k]`: its private `finite_aux` uses `IsIntegralClosure.finite`, which needs separability, and gets it from
characteristic zero. For a global function field `K` over its constant field, a separating transcendental `t`
exists (`exists_isTranscendenceBasis_and_isSeparable_of_perfectField`), so the separable form below is what the
characteristic-`p` normalization of `ℙ¹` in `K` needs.

* `finite_of_sep`: `A` a noetherian integrally closed domain with fraction field `F`, `K` a finite separable
  extension of `F` (as an `A`-algebra through `F`), `B` integral over `A` with an injective `A`-algebra map into
  `K`: then `B` is a finite `A`-module.
-/

namespace FFCurveFin

open Function

theorem finite_of_sep {A B F K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [CommRing B] [Field F] [Field K] [Algebra A B] [Algebra A F] [IsFractionRing A F] [Algebra F K]
    [Algebra A K] [IsScalarTower A F K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [Algebra.IsIntegral A B] (g : B →ₐ[A] K) (hg : Injective g) :
    Module.Finite A B := by
  have := IsIntegralClosure.finite A F K (integralClosure A K)
  let g' : B →ₐ[A] integralClosure A K :=
    g.codRestrict (integralClosure A K) fun b => (Algebra.IsIntegral.isIntegral (R := A) b).map g
  exact .of_injective g'.toLinearMap fun _ _ h => hg (congrArg Subtype.val h)

end FFCurveFin
