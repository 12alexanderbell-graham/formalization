import Mathlib
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal

/-!
# Affine sections of a smooth scheme over a field are integrally closed (general tool)

Run 2026-12-24T1227Z, toward the ℙ¹ instance of `FFCurveFin.isFinite_genMap` (`../CURVE_ROUTE.md`, piece (ii)):
for `π : X ⟶ Spec k` smooth, `k` a field, and `U` an affine open with `Γ(X, U)` a domain, `Γ(X, U)` is integrally
closed (`affine_ic_of_smooth`: Mathlib's `HasRingHomProperty.appLE` makes `k → Γ(X, U)` smooth, OpenAI's public
`OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosed_of_smooth` does the rest).
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory

theorem affine_ic_of_smooth {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π]
    (U : X.Opens) (hU : IsAffineOpen U) [IsDomain Γ(X, U)] : IsIntegrallyClosed Γ(X, U) := by
  have hs : (π.appLE ⊤ U le_top).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth π inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have hi : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom.Smooth :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  let := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.Smooth k Γ(X, U) := by
    have h := hi.comp hs
    rw [← CommRingCat.hom_comp] at h
    exact h
  exact OAI.NumberTheory.Transcendence.Shared.isIntegrallyClosed_of_smooth k Γ(X, U)

end FFCurveFin
