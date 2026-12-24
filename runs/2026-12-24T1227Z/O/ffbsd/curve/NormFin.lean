import Mathlib

/-!
# Finiteness of a relative normalization, affine by affine (general tool, Mathlib only)

Run 2026-12-24T1227Z, piece (ii-a) of the curve-model route (`../CURVE_ROUTE.md`). Mathlib's relative normalization
(`Scheme.Hom.normalization`, `fromNormalization_app`, `normalizationObjIso`) has sections over `fromNormalization⁻¹ U`
equal to the integral closure of `Γ(Y, U)` in `Γ(X, f⁻¹ U)` for affine `U`, so finiteness of `fromNormalization` is
a statement about integral closures, open by open (`isFinite_fromNormalization`); `finite_integralClosure` (separable
case, `IsIntegralClosure.finite`) and `finite_integralClosure_of_subsingleton` (empty preimage) are the two cases for
`f : Spec K ⟶ Y` dominant. Piece (ii-b), identifying `Γ(Spec K, f⁻¹ U)` with `K` over the function field of `Y`, is next.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory

/-- **Finiteness of a relative normalization, affine by affine.** If for every affine open `U` of `Y` the integral
closure of `Γ(Y, U)` in `Γ(X, f⁻¹ U)` is a finite `Γ(Y, U)`-module, `f.fromNormalization` is finite. -/
theorem isFinite_fromNormalization {X Y : Scheme} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (h : ∀ U : Y.Opens, IsAffineOpen U → letI := (f.app U).hom.toAlgebra;
      Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) :
    IsFinite f.fromNormalization := by
  refine { toIsAffineHom := inferInstance, finite_app := fun U hU => ?_ }
  let := (f.app U).hom.toAlgebra
  rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
  have h1 : (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))).Finite :=
    RingHom.finite_algebraMap.mpr (h U hU)
  have h2 : (f.normalizationObjIso hU).inv.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).inv).2
  exact h2.comp h1

/-- The integral closure of a noetherian integrally closed domain `A` in a field `S` that is finite separable over
`Frac A` (compatibly) is a finite `A`-module; in a subsingleton ring it is trivially finite. -/
theorem finite_integralClosure {A S F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] [Field F] [Algebra A F] [IsFractionRing A F] [Field S] [Algebra A S] [Algebra F S]
    [IsScalarTower A F S] [FiniteDimensional F S] [Algebra.IsSeparable F S] :
    Module.Finite A (integralClosure A S) :=
  IsIntegralClosure.finite A F S _

theorem finite_integralClosure_of_subsingleton {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [Subsingleton S] : Module.Finite A (integralClosure A S) := by
  have : Subsingleton (integralClosure A S) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  infer_instance

end FFCurveFin
