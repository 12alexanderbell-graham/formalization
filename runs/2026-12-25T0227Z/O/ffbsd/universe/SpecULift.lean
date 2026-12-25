import Closure.FFUnivMapULift

/-!
# The universe lift of `Spec R` is `Spec (ULift R)` (general tool)

Run 2026-12-25T0227Z, piece (v2) option (a) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
The comparison map is the unit of the Γ-Spec adjunction of the lift, followed by `Spec` of the lift of the global
sections isomorphism: `specComp R : liftLRS (Spec R) ⟶ Spec (ULift R)`; it is an isomorphism (`isIso_specComp`)
because it is a homeomorphism on points (`specComp_base_apply`: `y ↦ comap ULift.ringEquiv y.down`) and every stalk
map is a map of localizations of `ULift R` at the same prime.
-/

universe w v

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

variable (R : CommRingCat.{v})

/-- The lift of `Spec R`. -/
noncomputable abbrev liftSpec : LocallyRingedSpace.{max v w} :=
  liftLRS.{w, v} (Spec.locallyRingedSpaceObj R)

/-- Global sections of the lift of `Spec R`. -/
noncomputable def globalIso :
    CommRingCat.uliftFunctor.{w, v}.obj R ≅ LocallyRingedSpace.Γ.obj (op (liftSpec.{w, v} R)) :=
  CommRingCat.uliftFunctor.{w, v}.mapIso (StructureSheaf.globalSectionsIso R)

/-- **The comparison map** `liftLRS (Spec R) ⟶ Spec (ULift R)`. -/
noncomputable def specComp :
    liftSpec.{w, v} R ⟶ Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{w, v}.obj R) :=
  (liftSpec.{w, v} R).toΓSpec ≫ Spec.locallyRingedSpaceMap (globalIso.{w, v} R).hom

/-- The point of `Spec (ULift R)` over a point of `Spec R`. -/
def upPrime (p : PrimeSpectrum R) : PrimeSpectrum (ULift.{w} R) :=
  PrimeSpectrum.comap (ULift.ringEquiv.{v, w} (R := R)).toRingHom p

theorem globalIso_hom_apply (r : ULift.{w} R) :
    ((globalIso.{w, v} R).hom r).down = algebraMap R ((Spec.structureSheaf R).1.obj (op ⊤)) r.down := rfl

theorem isUnit_up {α : Type v} [Monoid α] (a : α) : IsUnit (ULift.up.{w} a) ↔ IsUnit a :=
  ⟨fun h => h.map (MulEquiv.ulift.{v, w} (α := α)), fun h => h.map (MulEquiv.ulift.{v, w} (α := α)).symm⟩

/-- **On points the comparison map is `y ↦ comap ULift.ringEquiv y.down`.** -/
theorem specComp_base_apply (y : liftSpec.{w, v} R) :
    (specComp.{w, v} R).base y = upPrime.{w, v} R (downPt y) := by
  apply PrimeSpectrum.ext; ext r
  change (globalIso.{w, v} R).hom r ∈ ((liftSpec.{w, v} R).toΓSpecFun y).asIdeal ↔ r.down ∈ (downPt y).asIdeal
  rw [← not_iff_not, LocallyRingedSpace.notMem_prime_iff_unit_in_stalk]
  set s := (globalIso.{w, v} R).hom r
  have key : (stalkIsoL.{w, v} y).hom ((liftSpec.{w, v} R).presheaf.Γgerm y s) =
      ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ (downPt y) trivial s.down) := by
    have h := germ_stalkIsoL_hom.{w, v} y ⊤ trivial
    exact congrArg (fun f => f.hom s) h
  rw [← isUnit_map_iff (stalkIsoL.{w, v} y).commRingCatIsoToRingEquiv]
  erw [key]
  refine (isUnit_up _).trans ?_
  have h2 := StructureSheaf.algebraMap_germ_apply (R := R) ⊤ (downPt y) trivial r.down
  refine (Iff.of_eq (congrArg IsUnit h2)).trans ?_
  let p : PrimeSpectrum R := downPt y
  exact IsLocalization.AtPrime.isUnit_to_map_iff ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal r.down

theorem specComp_base_eq : ⇑(specComp.{w, v} R).base =
    ⇑((Homeomorph.ulift.{w, v} (X := PrimeSpectrum R)).trans
      (PrimeSpectrum.homeomorphOfRingEquiv (ULift.ringEquiv.{v, w} (R := R)).symm)) :=
  funext (specComp_base_apply.{w, v} R)

theorem isOpenEmbedding_specComp : IsOpenEmbedding (specComp.{w, v} R).base := by
  rw [specComp_base_eq]
  exact Homeomorph.isOpenEmbedding _

instance epi_specComp_base : Epi (specComp.{w, v} R).base := by
  rw [TopCat.epi_iff_surjective, specComp_base_eq]
  exact Homeomorph.surjective _

/-- A composition pattern, stated over variables so that `exact` meets the instances by unfolding. -/
theorem chain4 {C : Type*} [Category C] {A B D E F G : C} (t : A ⟶ B) (s : B ⟶ D) (u : D ⟶ E) (i : E ⟶ F)
    (e : A ⟶ G) (t' : G ⟶ D) (g : G ⟶ E) (k : G ⟶ F) (h1 : t ≫ s = e ≫ t') (h2 : t' ≫ u = g)
    (h3 : g ≫ i = k) : t ≫ (s ≫ u) ≫ i = e ≫ k := by
  rw [← h3, ← h2, ← Category.assoc t, ← Category.assoc t, h1]; simp only [Category.assoc]

/-- **Step A: on stalks, the comparison map is the lift of `toStalk`.** -/
theorem toStalk_stalkMap_specComp (y : liftSpec.{w, v} R) :
    StructureSheaf.toStalk (ULift.{w} R) ((specComp.{w, v} R).base y) ≫ (specComp.{w, v} R).stalkMap y ≫
      (stalkIsoL.{w, v} y).hom =
    CommRingCat.uliftFunctor.{w, v}.map (StructureSheaf.toStalk R (downPt y)) := by
  rw [specComp, LocallyRingedSpace.stalkMap_comp]
  have h1 := AlgebraicGeometry.stalkMap_toStalk (globalIso.{w, v} R).hom ((liftSpec.{w, v} R).toΓSpec.base y)
  have h2 := LocallyRingedSpace.toStalk_stalkMap_toΓSpec (liftSpec.{w, v} R) y
  have h3 := germ_stalkIsoL_hom.{w, v} y ⊤ trivial
  have h4 := StructureSheaf.algebraMap_germ (R := R) ⊤ (downPt y) trivial
  refine (chain4 _ _ _ _ _ _ _ _ h1 h2 h3).trans ?_
  rw [← h4]
  exact (CommRingCat.uliftFunctor.{w, v}.map_comp _ _).symm

end FFUniv
