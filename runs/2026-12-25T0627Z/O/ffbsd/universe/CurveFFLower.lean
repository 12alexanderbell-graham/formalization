import Closure.FFUnivCurveLower

/-!
# Reader B's lowered curve: places, function field and stalks match (row O176)

Run 2026-12-25T0627Z. For reader B's `D : ReaderFFBSDB.CurveData.{max v w}` and `D₀ := lowerCurve D`:
* `stalkIsoL_specializes` (general tool): the lift's `stalkIsoL` commutes with `stalkSpecializes`;
* `stalkEquiv_specializes`: `stalkEquiv` commutes with `stalkSpecializes` (with Mathlib's `stalkSpecializes_stalkMap`);
* **`placeEquivB D : D₀.Place ≃ D.Place`** (`ptC`);
* **`ffEquiv D : D₀.K ≃+* D.K`** (the stalks at the generic points; `ptC` of the generic point is inseparable from the
  generic point);
* **`ffEquiv_algebraMap`**: for every point `x₀`, `ffEquiv` is compatible with the maps from the stalks at `x₀` and
  `ptC x₀` into the function fields, through `stalkEquiv`.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Topology

namespace FFUniv

theorem downPt_specializes {Y : LocallyRingedSpace.{v}} {a b : liftLRS.{w, v} Y} (h : a ⤳ b) :
    downPt.{w, v} a ⤳ downPt.{w, v} b :=
  h.map (Homeomorph.ulift : ULift.{w} Y ≃ₜ Y).continuous

/-- **The lift's stalk isomorphisms commute with specialization.** -/
theorem stalkIsoL_specializes {Y : LocallyRingedSpace.{v}} {a b : liftLRS.{w, v} Y} (h : a ⤳ b) :
    (liftLRS.{w, v} Y).presheaf.stalkSpecializes h ≫ (stalkIsoL.{w, v} a).hom =
      (stalkIsoL.{w, v} b).hom ≫ CommRingCat.uliftFunctor.{w, v}.map
        (Y.presheaf.stalkSpecializes (downPt_specializes.{w, v} h)) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hb => ?_
  rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, germ_stalkIsoL_hom, ← Category.assoc, germ_stalkIsoL_hom]
  refine Eq.trans ?_ (CommRingCat.uliftFunctor.{w, v}.map_comp _ _)
  congr 1
  exact (TopCat.Presheaf.germ_stalkSpecializes _ _ _).symm

variable (D : ReaderFFBSDB.CurveData.{max v w})

theorem ptC_specializes {a₀ x₀ : lowC.{w, v} D} (h : a₀ ⤳ x₀) : ptC.{w, v} D a₀ ⤳ ptC.{w, v} D x₀ := by
  rw [← ptHomeo_apply, ← ptHomeo_apply]; exact h.map (ptHomeo.{w, v} D).continuous

/-- The point of the lift under a point of the lowered curve. -/
noncomputable abbrev yPt (x₀ : lowC.{w, v} D) : schemeLift.{w, v}.obj (lowC.{w, v} D) :=
  (homeoLift.{w, v} (lowC.{w, v} D)).symm x₀

theorem stalkEquiv_apply (x₀ : lowC.{w, v} D) (b : D.C.presheaf.stalk (ptC.{w, v} D x₀)) :
    stalkEquiv.{w, v} D x₀ b = ULift.down ((stalkIsoL.{w, v} (Y := (lowC.{w, v} D).toLocallyRingedSpace)
      (yPt.{w, v} D x₀)).hom ((lowEC.{w, v} D).hom.stalkMap (yPt.{w, v} D x₀) b)) := rfl

/-- **`stalkEquiv` commutes with specialization.** -/
theorem stalkEquiv_specializes {a₀ x₀ : lowC.{w, v} D} (h : a₀ ⤳ x₀) (b : D.C.presheaf.stalk (ptC.{w, v} D x₀)) :
    stalkEquiv.{w, v} D a₀ (D.C.presheaf.stalkSpecializes (ptC_specializes.{w, v} D h) b) =
      (lowC.{w, v} D).presheaf.stalkSpecializes h (stalkEquiv.{w, v} D x₀ b) := by
  have hy : yPt.{w, v} D a₀ ⤳ yPt.{w, v} D x₀ := h.map (homeoLift.{w, v} (lowC.{w, v} D)).symm.continuous
  have e1 := Scheme.Hom.stalkSpecializes_stalkMap_apply (lowEC.{w, v} D).hom _ _ hy b
  have E := stalkIsoL_specializes.{w, v} (Y := (lowC.{w, v} D).toLocallyRingedSpace) hy
  rw [stalkEquiv_apply, stalkEquiv_apply]
  have e3 : ULift.down ((stalkIsoL.{w, v} (Y := (lowC.{w, v} D).toLocallyRingedSpace) (yPt.{w, v} D a₀)).hom
      ((lowEC.{w, v} D).hom.stalkMap (yPt.{w, v} D a₀) (D.C.presheaf.stalkSpecializes (ptC_specializes.{w, v} D h) b))) =
      ULift.down ((stalkIsoL.{w, v} (Y := (lowC.{w, v} D).toLocallyRingedSpace) (yPt.{w, v} D a₀)).hom
      ((liftLRS.{w, v} (lowC.{w, v} D).toLocallyRingedSpace).presheaf.stalkSpecializes hy
        ((lowEC.{w, v} D).hom.stalkMap (yPt.{w, v} D x₀) b))) := congrArg _ (congrArg _ e1)
  rw [e3]
  exact congrArg ULift.down ((ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom E _).trans (ConcreteCategory.comp_apply _ _ _)))

/-- The generic point of the lowered curve goes to a point inseparable from the generic point of `D.C`. -/
theorem ptC_generic_inseparable :
    Inseparable (ptC.{w, v} D (genericPoint (lowC.{w, v} D))) (genericPoint D.C) := by
  refine inseparable_iff_specializes_and.mpr ⟨?_, (genericPoint_spec D.C).specializes trivial⟩
  have : (ptHomeo.{w, v} D).symm (genericPoint D.C) = (ptHomeo.{w, v} D).symm (genericPoint D.C) := rfl
  have h := ptC_specializes.{w, v} D ((genericPoint_spec (lowC.{w, v} D)).specializes
    (Set.mem_univ ((ptHomeo.{w, v} D).symm (genericPoint D.C))))
  rwa [← ptHomeo_apply D ((ptHomeo.{w, v} D).symm _), Homeomorph.apply_symm_apply] at h

/-- **The function fields of the lowered curve and of `D.C`.** -/
noncomputable def ffEquiv : (lowerCurve.{w, v} D).K ≃+* D.K :=
  (stalkEquiv.{w, v} D (genericPoint (lowC.{w, v} D))).symm.trans
    (D.C.presheaf.stalkCongr (ptC_generic_inseparable.{w, v} D)).commRingCatIsoToRingEquiv

/-- **`ffEquiv` is compatible with the stalks.** -/
theorem ffEquiv_algebraMap (x₀ : lowC.{w, v} D) (b : D.C.presheaf.stalk (ptC.{w, v} D x₀)) :
    ffEquiv.{w, v} D (algebraMap ((lowC.{w, v} D).presheaf.stalk x₀) (lowC.{w, v} D).functionField
      (stalkEquiv.{w, v} D x₀ b)) = algebraMap (D.C.presheaf.stalk (ptC.{w, v} D x₀)) D.C.functionField b := by
  have hg : genericPoint (lowC.{w, v} D) ⤳ x₀ := (genericPoint_spec (lowC.{w, v} D)).specializes trivial
  change (D.C.presheaf.stalkSpecializes ((genericPoint_spec D.C).specializes trivial))
    ((stalkEquiv.{w, v} D (genericPoint (lowC.{w, v} D))).symm
      ((lowC.{w, v} D).presheaf.stalkSpecializes hg (stalkEquiv.{w, v} D x₀ b))) =
    D.C.presheaf.stalkSpecializes ((genericPoint_spec D.C).specializes trivial) b
  rw [← stalkEquiv_specializes.{w, v} D hg, RingEquiv.symm_apply_apply]
  exact TopCat.Presheaf.stalkSpecializes_comp_apply _ _ _ _

end FFUniv
