import Closure.FFUnivPullbackULift

/-!
# Group objects over a lifted base come from group objects over the small base (general tool)

Run 2026-12-25T0427Z, piece (v3) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only. For
`j : schemeLift.obj S₀ ≅ S`, `overLift j : Over S₀ ⥤ Over S` (`Over.post schemeLift` then `Over.map j.hom`) is fully
faithful. If `e : (overLift j).obj X₀ ≅ X` and `X` is a group object of `Over S`, then `X₀` carries the group object
structure **`grpLower j e`** (Mathlib's `GrpObj.ofRepresentableBy`: `Y ↦ Hom(overLift Y, X)` is a presheaf of
groups represented by `X₀`), and its points are those of `X` as groups: **`ptsMulEquiv j e Y : (Y ⟶ X₀) ≃*
((overLift j).obj Y ⟶ X)`**, `g ↦ (overLift j).map g ≫ e.hom` (**`ptsMulEquiv_apply`**, by `rfl`). No preservation of
products is needed.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite MonObj CartesianMonoidalCategory

namespace FFUniv

variable {S₀ : Scheme.{v}} {S : Scheme.{max v w}} (j : schemeLift.{w, v}.obj S₀ ≅ S)

/-- **Schemes over `S₀` as schemes over `S`.** -/
noncomputable abbrev overLift : Over S₀ ⥤ Over S := Over.post schemeLift.{w, v} ⋙ Over.map j.hom

/-- `overLift j` is fully faithful. -/
noncomputable def overLiftFF : (overLift j).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _

variable {X₀ : Over S₀} {X : Over S} [GrpObj X] (e : (overLift j).obj X₀ ≅ X)

/-- `X₀` represents `Y ↦ Hom(overLift Y, X)`. -/
noncomputable def lowerRepr : (((overLift j).op ⋙ yonedaGrpObj X) ⋙ forget _).RepresentableBy X₀ where
  homEquiv :=
    { toFun := fun g => (overLift j).map g ≫ e.hom
      invFun := fun h => (overLiftFF j).preimage (h ≫ e.inv)
      left_inv := fun g => by
        change (overLiftFF j).preimage (((overLift j).map g ≫ e.hom) ≫ e.inv) = g
        rw [Category.assoc, e.hom_inv_id, Category.comp_id, (overLiftFF j).preimage_map]
      right_inv := fun h => by
        change (overLift j).map ((overLiftFF j).preimage (h ≫ e.inv)) ≫ e.hom = h
        rw [(overLiftFF j).map_preimage]
        exact (Category.assoc (obj := Over S) h e.inv e.hom).trans
          ((congrArg (fun k => CategoryStruct.comp (obj := Over S) h k) e.inv_hom_id).trans
            (Category.comp_id (obj := Over S) h)) }
  homEquiv_comp f g := by
    change (overLift j).map (f ≫ g) ≫ e.hom = (overLift j).map f ≫ (overLift j).map g ≫ e.hom
    rw [Functor.map_comp, Category.assoc]

/-- **The group object structure on `X₀` lowered from `X`.** -/
@[instance_reducible]
noncomputable def grpLower : GrpObj X₀ :=
  GrpObj.ofRepresentableBy X₀ _ (lowerRepr j e)

/-- **The points of the lowered group object are those of `X`, as groups.** -/
noncomputable def ptsMulEquiv (Y : Over S₀) :
    letI := grpLower j e
    (Y ⟶ X₀) ≃* ((overLift j).obj Y ⟶ X) :=
  letI := grpLower j e
  { toEquiv := (lowerRepr j e).homEquiv
    map_mul' := fun f₁ f₂ => by
      change (overLift j).map (lift f₁ f₂ ≫ (overLiftFF j).preimage
          ((((overLift j).map (fst X₀ X₀) ≫ e.hom) * ((overLift j).map (snd X₀ X₀) ≫ e.hom)) ≫ e.inv)) ≫ e.hom =
        ((overLift j).map f₁ ≫ e.hom) * ((overLift j).map f₂ ≫ e.hom)
      rw [Functor.map_comp, (overLiftFF j).map_preimage, Category.assoc, Category.assoc, e.inv_hom_id,
        Category.comp_id, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, lift_fst, lift_snd] }

theorem ptsMulEquiv_apply (Y : Over S₀) (g : Y ⟶ X₀) :
    ptsMulEquiv j e Y g = (overLift j).map g ≫ e.hom := rfl

end FFUniv
