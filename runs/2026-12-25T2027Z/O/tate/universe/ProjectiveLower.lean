import Closure.UnivProjLift
import Closure.UnivProjProd
import Closure.FFUnivPullbackULift
import Closure.FFUnivSeparatedULift

/-!
# OpenAI's projectivity shape for a lowered surface (piece (u5), general tool)

Run 2026-12-25T2027Z, for piece (u5) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

OpenAI's `Projective f` (`OAI.ArithmeticGeometry.FunctionField.Projective`, at universe 0) is: some finite `ι` and
`g : X ⟶ Proj ℤ[x_ι]` with `prod.lift f g` a closed immersion into `Spec k ⨯ Proj ℤ[x_ι]`. Reader B's hypothesis at
universe `u` is a closed immersion `i : X ⟶ ℙⁿ_k = Proj k[x]` with `i ≫ PPstr = f`. Here, for a lowering
`(k₀, X₀, f₀)` of `(k, X, f)` (a ring isomorphism `c : k₀ ≃+* k`, `eX : lift X₀ ≅ X` with
`lift f₀ = eX.hom ≫ f ≫ specLiftIso c`, as FFUniv's `lowerOver` gives), **`projective_lower`** gives OpenAI's shape
for `f₀`, with no comparison of `PPstr` across universes: the first component of `prod.lift f₀ g₀` is `f₀` itself.

* `gmap`: change of coefficients as a graded ring map (any universes); `gmapZ`, `gmapZ'`: `ℤ[x] ≅ (ULift ℤ)[x]`;
* `liftProd`: the universe lift sends the product `Spec k₀ ⨯ Proj ℤ[x]` to a product (it preserves pullbacks over
  the affine `Spec ℤ`, and `lift (Spec ℤ) ≅ Spec (ULift ℤ)` is terminal);
* through `UnivProjProd.isClosedImmersion_h` at `Z = ULift ℤ` and `UnivProjLift.projLiftIso`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace UnivProjectiveLower

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule

/-- Change of coefficients along a ring map, as a graded ring map (any universes). -/
def gmap (ι : Type) {R S : Type*} [CommRing R] [CommRing S] (c : R →+* S) : 𝒜 ι R →+*ᵍ 𝒜 ι S where
  toRingHom := MvPolynomial.map c
  map_mem hx := (mem_homogeneousSubmodule _ _).mpr (((mem_homogeneousSubmodule _ _).mp hx).map c)

/-- `ℤ[x] → (ULift ℤ)[x]`. -/
abbrev gmapZ (ι : Type) : 𝒜 ι ℤ →+*ᵍ 𝒜 ι (ULift.{u} ℤ) := gmap ι (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom

/-- `(ULift ℤ)[x] → ℤ[x]`. -/
abbrev gmapZ' (ι : Type) : 𝒜 ι (ULift.{u} ℤ) →+*ᵍ 𝒜 ι ℤ := gmap ι (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom

theorem gmapZ_h1 (ι : Type) (a : MvPolynomial ι ℤ) : gmapZ'.{u} ι (gmapZ.{u} ι a) = a := by
  change MvPolynomial.map _ (MvPolynomial.map _ a) = a
  rw [MvPolynomial.map_map, show (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom.comp
    (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom = RingHom.id ℤ from RingHom.ext_int _ _]
  exact MvPolynomial.map_id a

theorem gmapZ_h2 (ι : Type) (b : MvPolynomial ι (ULift.{u} ℤ)) : gmapZ.{u} ι (gmapZ'.{u} ι b) = b := by
  change MvPolynomial.map _ (MvPolynomial.map _ b) = b
  rw [MvPolynomial.map_map, show (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom.comp
    (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom = RingHom.id (ULift.{u} ℤ) from RingHom.ext fun _ => rfl]
  exact MvPolynomial.map_id b

/-- **`Proj (ULift ℤ)[x] ≅ lift (Proj ℤ[x])`.** -/
abbrev projZ (ι : Type) : Proj (𝒜 ι (ULift.{u} ℤ)) ≅ FFUniv.schemeLift.{u, 0}.obj (Proj (𝒜 ι ℤ)) :=
  UnivProjLift.projLiftIso.{u, 0} (gmapZ.{u} ι) (gmapZ'.{u} ι) (gmapZ_h1 ι) (gmapZ_h2 ι)

/-- The lift of `Spec ℤ` is terminal. -/
def liftSpecZTerminal : IsTerminal (FFUniv.schemeLift.{u, 0}.obj (Spec (.of ℤ))) :=
  (specULiftZIsTerminal.{u}).ofIso (FFUniv.schemeSpecIso.{u, 0} (.of ℤ)).symm

/-- **The universe lift sends a binary product of schemes to a product.** -/
def liftProdIsLimit (S₀ P₀ : Scheme.{0}) :
    IsLimit (BinaryFan.mk (FFUniv.schemeLift.{u, 0}.map (prod.fst : S₀ ⨯ P₀ ⟶ S₀))
      (FFUniv.schemeLift.{u, 0}.map (prod.snd : S₀ ⨯ P₀ ⟶ P₀))) := by
  have hP0 : IsPullback (prod.fst : S₀ ⨯ P₀ ⟶ S₀) prod.snd (specZIsTerminal.from _) (specZIsTerminal.from _) :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal (prodIsProd _ _) specZIsTerminal
  have hL := hP0.map FFUniv.schemeLift.{u, 0}
  exact isProductOfIsTerminalIsPullback _ _ _ _ liftSpecZTerminal.{u} hL.isLimit

/-- The comparison isomorphism `lift (S₀ ⨯ P₀) ≅ lift S₀ ⨯ lift P₀`. -/
def liftProd (S₀ P₀ : Scheme.{0}) :
    FFUniv.schemeLift.{u, 0}.obj (S₀ ⨯ P₀) ≅ FFUniv.schemeLift.{u, 0}.obj S₀ ⨯ FFUniv.schemeLift.{u, 0}.obj P₀ :=
  (liftProdIsLimit.{u} S₀ P₀).conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
theorem liftProd_fst (S₀ P₀ : Scheme.{0}) :
    (liftProd.{u} S₀ P₀).hom ≫ prod.fst = FFUniv.schemeLift.{u, 0}.map (prod.fst : S₀ ⨯ P₀ ⟶ S₀) :=
  (liftProdIsLimit.{u} S₀ P₀).conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨.left⟩

@[reassoc (attr := simp)]
theorem liftProd_snd (S₀ P₀ : Scheme.{0}) :
    (liftProd.{u} S₀ P₀).hom ≫ prod.snd = FFUniv.schemeLift.{u, 0}.map (prod.snd : S₀ ⨯ P₀ ⟶ P₀) :=
  (liftProdIsLimit.{u} S₀ P₀).conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨.right⟩

/-- **OpenAI's projectivity shape for a lowered surface.** For a closed immersion `i : X ⟶ Proj k[x_ι]` and a
lowering `(k₀, X₀, f₀)` of `f = i ≫ str` (reader B's `PPstr` for `ι = Fin (n+1)`), there is
`g₀ : X₀ ⟶ Proj ℤ[x_ι]` with `prod.lift f₀ g₀` a closed immersion. -/
theorem projective_lower {ι : Type} [Fintype ι] {k₀ : Type} [Field k₀] {k : Type u} [Field k]
    (c : k₀ ≃+* k) {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) {X : Scheme.{u}}
    (eX : FFUniv.schemeLift.{u, 0}.obj X₀ ≅ X) (i : X ⟶ Proj (𝒜 ι k)) [IsClosedImmersion i]
    (hcomp : FFUniv.schemeLift.{u, 0}.map f₀ =
      eX.hom ≫ (i ≫ UnivProjProd.str ι k) ≫ (FFUniv.specLiftIso.{u, 0} c).hom) :
    ∃ g₀ : X₀ ⟶ Proj (𝒜 ι ℤ), IsClosedImmersion (prod.lift f₀ g₀) := by
  let _ : Algebra (ULift.{u} ℤ) k := ((Int.castRingHom k).comp (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom).toAlgebra
  let gU := UnivProjProd.g ι k (ULift.{u} ℤ)
  let g₀ : X₀ ⟶ Proj (𝒜 ι ℤ) := FFUniv.fullyFaithfulSchemeLift.{u, 0}.preimage (eX.hom ≫ i ≫ gU ≫ (projZ.{u} ι).hom)
  have hg₀ : FFUniv.schemeLift.{u, 0}.map g₀ = eX.hom ≫ i ≫ gU ≫ (projZ.{u} ι).hom :=
    FFUniv.fullyFaithfulSchemeLift.{u, 0}.map_preimage _
  have hclosed : IsClosedImmersion (i ≫ UnivProjProd.h ι k (ULift.{u} ℤ)) := by
    have := UnivProjProd.isClosedImmersion_h ι k (ULift.{u} ℤ)
    infer_instance
  have key : FFUniv.schemeLift.{u, 0}.map (prod.lift f₀ g₀) =
      (eX.hom ≫ (i ≫ UnivProjProd.h ι k (ULift.{u} ℤ)) ≫
        prod.map (FFUniv.specLiftIso.{u, 0} c).hom (projZ.{u} ι).hom) ≫ (liftProd.{u} _ _).inv := by
    rw [Iso.eq_comp_inv]
    apply prod.hom_ext
    · simp only [Category.assoc, liftProd_fst, ← Functor.map_comp, prod.lift_fst, prod.map_fst,
        UnivProjProd.h, prod.lift_fst_assoc]
      exact hcomp
    · simp only [Category.assoc, liftProd_snd, ← Functor.map_comp, prod.lift_snd, prod.map_snd,
        UnivProjProd.h, prod.lift_snd_assoc]
      exact hg₀
  have : IsClosedImmersion (FFUniv.schemeLift.{u, 0}.map (prod.lift f₀ g₀)) := by
    rw [key]
    infer_instance
  exact ⟨g₀, FFUniv.isClosedImmersion_of_lift.{u, 0} _⟩

end

end UnivProjectiveLower
