import Closure.FFUnivAVLower

/-!
# The comparison `schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R` (general tool)

Run 2026-12-25T0427Z, first piece of (v4) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md` (points of the lowered
abelian variety). Mathlib only.
* `specComp_naturality`: for `φ : R ⟶ S`, `liftHom (Spec φ) ≫ specComp R = specComp S ≫ Spec (ULift φ)` (the unit of
  the Γ-Spec adjunction is natural, and on global sections the lift of `Spec φ` is `ULift` of Mathlib's
  `Spec_Γ_naturality`);
* **`schemeSpecIso_naturality`**, and **`specLiftIso_naturality`**: for ring isomorphisms `e : R₀ ≃+* R`,
  `e' : S₀ ≃+* S` and maps `φ₀ : R₀ →+* S₀`, `φ : R →+* S` with `φ ∘ e = e' ∘ φ₀`, the square
  `Spec S ⟶ Spec R` / `schemeLift (Spec S₀) ⟶ schemeLift (Spec R₀)` commutes.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite CartesianMonoidalCategory

namespace FFUniv

theorem specComp_naturality {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R =
      specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
  have hn : liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec =
      (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) :=
    identityToΓSpec.naturality (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ))
  have hr : (globalIso.{w, v} R).hom ≫
      LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op =
      CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom := by
    ext r
    apply ULift.ext
    exact (congrArg (fun f => f.hom r.down) (Spec_Γ_naturality φ)).symm
  calc liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R
      = (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec) ≫
          Spec.locallyRingedSpaceMap (globalIso.{w, v} R).hom := (Category.assoc _ _ _).symm
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap ((globalIso.{w, v} R).hom ≫
          LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) := by
        rw [hn, Category.assoc, Spec.locallyRingedSpaceMap_comp]
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom) := by rw [hr]
    _ = specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
        rw [Spec.locallyRingedSpaceMap_comp, ← Category.assoc]; rfl

/-- **`schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R`.** -/
theorem schemeSpecIso_naturality {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    schemeLift.{w, v}.map (Spec.map φ) ≫ (schemeSpecIso.{w, v} R).hom =
      (schemeSpecIso.{w, v} S).hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) :=
  Scheme.Hom.ext' (specComp_naturality.{w, v} φ)

/-- **`specLiftIso` is natural along compatible ring isomorphisms.** -/
theorem specLiftIso_naturality {R₀ S₀ : Type v} {R S : Type (max v w)} [CommRing R₀] [CommRing S₀] [CommRing R]
    [CommRing S] (e : R₀ ≃+* R) (e' : S₀ ≃+* S) (φ₀ : R₀ →+* S₀) (φ : R →+* S)
    (h : φ.comp e.toRingHom = e'.toRingHom.comp φ₀) :
    Spec.map (CommRingCat.ofHom φ) ≫ (specLiftIso.{w, v} e).hom =
      (specLiftIso.{w, v} e').hom ≫ schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) := by
  have hn := schemeSpecIso_naturality.{w, v} (CommRingCat.ofHom φ₀)
  have hn' : (schemeSpecIso.{w, v} (CommRingCat.of S₀)).inv ≫
      schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) =
      Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀)) ≫
        (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀) ≫
      ((ULift.ringEquiv.{v, w} (R := S₀)).trans e').toCommRingCatIso.hom =
      ((ULift.ringEquiv.{v, w} (R := R₀)).trans e).toCommRingCatIso.hom ≫ CommRingCat.ofHom φ := by
    ext r
    exact (congrArg (fun f => f r.down) h).symm
  let iR := ((ULift.ringEquiv.{v, w} (R := R₀)).trans e).toCommRingCatIso
  let iS := ((ULift.ringEquiv.{v, w} (R := S₀)).trans e').toCommRingCatIso
  calc Spec.map (CommRingCat.ofHom φ) ≫ (specLiftIso.{w, v} e).hom
      = Spec.map (iR.hom ≫ CommRingCat.ofHom φ) ≫ (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by
        rw [Spec.map_comp]; exact (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀) ≫ iS.hom) ≫
          (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by rw [hr]; rfl
    _ = Spec.map iS.hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀)) ≫
          (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv :=
        (congrArg (fun k => k ≫ (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv) (Spec.map_comp _ _)).trans
          (Category.assoc _ _ _)
    _ = Spec.map iS.hom ≫ (schemeSpecIso.{w, v} (CommRingCat.of S₀)).inv ≫
          schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) :=
        congrArg (fun k => Spec.map iS.hom ≫ k) hn'.symm
    _ = (specLiftIso.{w, v} e').hom ≫ schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) := by
        exact (Category.assoc _ _ _).symm

/-! ### Reader A's points of the lowered abelian variety -/

section Pts

open MonObj

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K)
  (A : ReaderFFBSDA.AbelianVariety K)
  {L₀ : Type v} {L : Type (max v w)} [CommRing L₀] [CommRing L] (eL : L₀ ≃+* L) (φ₀ : K₀ →+* L₀) (φ : K →+* L)
  (h : φ.comp e.toRingHom = eL.toRingHom.comp φ₀)

/-- **The lift of reader A's `Spec L₀` over `Spec K₀` is `Spec L` over `Spec K`.** -/
noncomputable def ptsObjIso :
    (overLift (baseIso.{w, v} e)).obj (ReaderFFBSDA.ptsObj φ₀) ≅ ReaderFFBSDA.ptsObj φ :=
  Over.isoMk (specLiftIso.{w, v} eL).symm (by
    have hn := specLiftIso_naturality.{w, v} e eL φ₀ φ h
    change (specLiftIso.{w, v} eL).inv ≫ Spec.map (CommRingCat.ofHom φ) =
      schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) ≫ (specLiftIso.{w, v} e).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- Precomposition with an isomorphism, as a `MulEquiv` of `Hom` monoids. -/
def precompMulEquiv {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y M : C} [MonObj M] (i : Y ≅ X) :
    (X ⟶ M) ≃* (Y ⟶ M) where
  toFun g := i.hom ≫ g
  invFun g := i.inv ≫ g
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := MonObj.comp_mul _ _ _

/-- **Reader A's points of the lowered abelian variety along `φ₀` are those of `A` along `φ`, as groups.** -/
noncomputable def ptsEquivLower :
    ReaderFFBSDA.Pts (lowerAV.{w, v} e A) φ₀ ≃* ReaderFFBSDA.Pts A φ :=
  (ptsLower.{w, v} e A φ₀).trans (precompMulEquiv (ptsObjIso.{w, v} e eL φ₀ φ h).symm)

/-- `overIso` with its source written as `(lowerAV e A).X` (one spelling for rewriting). -/
noncomputable def overIsoAV : (overLift (baseIso.{w, v} e)).obj (lowerAV.{w, v} e A).X ≅ A.X := overIso.{w, v} e A

theorem ptsEquivLower_apply (g : ReaderFFBSDA.Pts (lowerAV.{w, v} e A) φ₀) :
    ptsEquivLower.{w, v} e A eL φ₀ φ h g =
      (ptsObjIso.{w, v} e eL φ₀ φ h).inv ≫ (overLift (baseIso.{w, v} e)).map g ≫ (overIsoAV.{w, v} e A).hom := rfl

variable {L₀' : Type v} {L' : Type (max v w)} [CommRing L₀'] [CommRing L'] (eL' : L₀' ≃+* L')
  (ψ₀ : K₀ →+* L₀') (ψ : K →+* L') (h' : ψ.comp e.toRingHom = eL'.toRingHom.comp ψ₀)
  (σ₀ : L₀ →+* L₀') (σ : L →+* L') (hσ : σ.comp eL.toRingHom = eL'.toRingHom.comp σ₀)
  (hh₀ : σ₀.comp φ₀ = ψ₀) (hh : σ.comp φ = ψ)

include hσ in
theorem ptsObjIso_ptsMap :
    (ptsObjIso.{w, v} e eL' ψ₀ ψ h').inv ≫ (overLift (baseIso.{w, v} e)).map (ReaderFFBSDA.ptsMap φ₀ ψ₀ σ₀ hh₀) =
      ReaderFFBSDA.ptsMap φ ψ σ hh ≫ (ptsObjIso.{w, v} e eL φ₀ φ h).inv := by
  apply Over.OverMorphism.ext
  change (specLiftIso.{w, v} eL').hom ≫ schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom σ₀)) =
    Spec.map (CommRingCat.ofHom σ) ≫ (specLiftIso.{w, v} eL).hom
  exact (specLiftIso_naturality.{w, v} eL eL' σ₀ σ hσ).symm

include hσ in
/-- **`ptsEquivLower` is natural in the algebra.** -/
theorem ptsEquivLower_ptsMap (g : ReaderFFBSDA.Pts (lowerAV.{w, v} e A) φ₀) :
    ptsEquivLower.{w, v} e A eL' ψ₀ ψ h' (ReaderFFBSDA.ptsMap φ₀ ψ₀ σ₀ hh₀ ≫ g) =
      ReaderFFBSDA.ptsMap φ ψ σ hh ≫ ptsEquivLower.{w, v} e A eL φ₀ φ h g := by
  rw [ptsEquivLower_apply, ptsEquivLower_apply, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (ptsObjIso.{w, v} e eL' ψ₀ ψ h').inv,
    ptsObjIso_ptsMap.{w, v} e eL φ₀ φ h eL' ψ₀ ψ h' σ₀ σ hσ hh₀ hh, Category.assoc]

end Pts

end FFUniv
