import Closure.UnivProjectiveLower
import Closure.FFUnivSmoothULift

/-!
# Lowering reader B's surface data to universe 0 (piece (u5), general)

Run 2026-12-25T2027Z, for piece (u5) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

**`lower_surface`**: for a finite field `k : Type u`, a scheme `X : Scheme.{u}` with `f : X ⟶ Spec k`,
`SmoothOfRelativeDimension 2 f`, and reader B's projectivity (a closed immersion `i : X ⟶ Proj k[x_ι]` with
`i ≫ str = f`; reader B's `PPstr k n` is `str (Fin (n+1)) k`), there are a finite field `k₀ : Type`, `c : k₀ ≃+* k`,
`X₀ : Scheme.{0}`, `f₀ : X₀ ⟶ Spec k₀` and `eX : lift X₀ ≅ X` with `lift f₀ = eX.hom ≫ f ≫ specLiftIso c`,
`SmoothOfRelativeDimension 2 f₀`, and OpenAI's projectivity shape for `f₀` (`UnivProjectiveLower.projective_lower`).
What is left for (u5) after this: `krullDim X₀ ≤ 2` (run 2026-12-23T2227Z's `TateBDim.krullDim_le` at universe 0,
from OpenAI's library), the algebraic closure `K` (countable, so `Shrink.{0} K`), and reader B's objects along
`eX` and `c` (piece (u4)).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace UnivSurfaceLower

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule

/-- `k[x_ι]` is of finite type over its degree-0 part (so `Proj.toSpecZero` is quasi-compact). -/
instance finiteType_zero (ι : Type) [Fintype ι] (k : Type u) [CommRing k] :
    Algebra.FiniteType (𝒜 ι k 0) (MvPolynomial ι k) :=
  by classical exact ⟨⟨Finset.univ.image X, by simpa using UnivProjProd.adjoin_X ι k⟩⟩

/-- **Reader B's surface data at universe `u` lowered to universe 0.** -/
theorem lower_surface {ι : Type} [Fintype ι] (k : Type u) [Field k] [Finite k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] (i : X ⟶ Proj (𝒜 ι k)) [IsClosedImmersion i]
    (hi : i ≫ UnivProjProd.str ι k = f) :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : Finite k₀) (c : k₀ ≃+* k) (X₀ : Scheme.{0}) (f₀ : X₀ ⟶ Spec (.of k₀))
      (eX : FFUniv.schemeLift.{u, 0}.obj X₀ ≅ X),
      FFUniv.schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (FFUniv.specLiftIso.{u, 0} c).hom ∧
      SmoothOfRelativeDimension 2 f₀ ∧ ∃ g₀ : X₀ ⟶ Proj (𝒜 ι ℤ), IsClosedImmersion (prod.lift f₀ g₀) := by
  let c : Shrink.{0} k ≃+* k := Shrink.ringEquiv.{0} k
  have : Finite (Shrink.{0} k) := Finite.of_equiv k c.toEquiv.symm
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : QuasiCompact (UnivProjProd.str ι k) := by unfold UnivProjProd.str; infer_instance
  have : QuasiCompact f := by rw [← hi]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hX : FFUniv.schemeLift.{u, 0}.essImage X := FFUniv.mem_essImage_of_finiteType.{u, 0} f
  obtain ⟨X₀, f₀, eX, hf₀⟩ := FFUniv.lowerOver.{u, 0} (f ≫ (FFUniv.specLiftIso.{u, 0} c).hom) hX
  have hcomp : FFUniv.schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (FFUniv.specLiftIso.{u, 0} c).hom := hf₀
  have : SmoothOfRelativeDimension 2 (FFUniv.schemeLift.{u, 0}.map f₀) := by
    rw [hcomp, show (2 : ℕ) = 0 + (2 + 0) from rfl]
    infer_instance
  have hs₀ : SmoothOfRelativeDimension 2 f₀ := FFUniv.smoothOfRelativeDimension_of_lift.{u, 0} 2 f₀
  refine ⟨Shrink.{0} k, inferInstance, inferInstance, c, X₀, f₀, eX, hcomp, hs₀, ?_⟩
  exact UnivProjectiveLower.projective_lower c f₀ eX i (by rw [hi]; exact hcomp)

end

end UnivSurfaceLower
