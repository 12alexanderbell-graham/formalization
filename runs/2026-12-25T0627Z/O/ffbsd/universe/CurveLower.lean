import Readings.FFBSDB
import Closure.FFUnivSmoothULift
import Closure.FFUnivAVLower

/-!
# Reader B's curve over a small finite field is the lift of one in the small universe (row O176)

Run 2026-12-25T0627Z, for reader B's Ш claim at every universe (`runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`). For
reader B's `D : ReaderFFBSDB.CurveData.{max v w}`:
* `kLow D := Shrink.{v} D.k`, `ekLow D : kLow D ≃+* D.k`;
* `lowC D`, `lowStr D`, `lowEC D : schemeLift.obj (lowC D) ≅ D.C` (`lowerOver`, `mem_essImage_of_isProper`);
* **`lowerCurve D : ReaderFFBSDB.CurveData.{v}`**: integrality, properness, geometric integrality reflected as for reader
  A's abelian variety, smoothness of relative dimension 1 by `smoothOfRelativeDimension_of_lift`, and the DVR property of
  the stalks at closed points through **`stalkEquiv D x₀ : D.C.stalk (ptC D x₀) ≃+* (lowC D).stalk x₀`**;
* `ptC D : lowC D → D.C`, a homeomorphism (`ptHomeo D`), so closed points correspond.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Topology

namespace FFUniv

variable (D : ReaderFFBSDB.CurveData.{max v w})

/-- The finite field of constants, in the small universe. -/
abbrev kLow : Type v := Shrink.{v} D.k

noncomputable def ekLow : kLow.{w, v} D ≃+* D.k := Shrink.ringEquiv.{v} D.k

instance : Finite (kLow.{w, v} D) := Finite.of_equiv _ (ekLow.{w, v} D).symm.toEquiv

theorem exists_lowerC : ∃ (C₀ : Scheme.{v}) (f₀ : C₀ ⟶ Spec (CommRingCat.of (kLow.{w, v} D)))
    (eC : schemeLift.{w, v}.obj C₀ ≅ D.C), schemeLift.{w, v}.map f₀ = eC.hom ≫ D.str ≫ (baseIso (ekLow.{w, v} D)).inv := by
  have : Small.{v} D.k := small_map (ekLow.{w, v} D).symm.toEquiv
  have : Small.{v} (CommRingCat.of D.k) := this
  haveI := D.proper
  exact lowerOver.{w, v} (D.str ≫ (baseIso (ekLow.{w, v} D)).inv) (mem_essImage_of_isProper.{w, v} D.str)

/-- The lowered curve. -/
noncomputable def lowC : Scheme.{v} := (exists_lowerC.{w, v} D).choose

noncomputable def lowStr : lowC.{w, v} D ⟶ Spec (CommRingCat.of (kLow.{w, v} D)) :=
  (exists_lowerC.{w, v} D).choose_spec.choose

noncomputable def lowEC : schemeLift.{w, v}.obj (lowC.{w, v} D) ≅ D.C :=
  (exists_lowerC.{w, v} D).choose_spec.choose_spec.choose

theorem lowStr_spec : schemeLift.{w, v}.map (lowStr.{w, v} D) =
    (lowEC.{w, v} D).hom ≫ D.str ≫ (baseIso (ekLow.{w, v} D)).inv :=
  (exists_lowerC.{w, v} D).choose_spec.choose_spec.choose_spec

instance lowC_isIntegral : IsIntegral (lowC.{w, v} D) := by
  have : IsIntegral (schemeLift.{w, v}.obj (lowC.{w, v} D)) := IsIntegral.of_isIso (lowEC.{w, v} D).inv
  exact isIntegral_of_lift.{w, v} (lowC.{w, v} D)

/-- The point of `D.C` under a point of the lowered curve. -/
noncomputable def ptC (x₀ : lowC.{w, v} D) : D.C := (lowEC.{w, v} D).hom.base ((homeoLift.{w, v} (lowC.{w, v} D)).symm x₀)

/-- `ptC` is a homeomorphism. -/
noncomputable def ptHomeo : lowC.{w, v} D ≃ₜ D.C :=
  (homeoLift.{w, v} (lowC.{w, v} D)).symm.trans (Scheme.homeoOfIso (lowEC.{w, v} D))

theorem ptHomeo_apply (x₀ : lowC.{w, v} D) : ptHomeo.{w, v} D x₀ = ptC.{w, v} D x₀ := rfl

theorem isClosed_ptC {x₀ : lowC.{w, v} D} (h : IsClosed ({x₀} : Set (lowC.{w, v} D))) :
    IsClosed ({ptC.{w, v} D x₀} : Set D.C) := by
  have := (ptHomeo.{w, v} D).isClosed_image.mpr h
  rwa [Set.image_singleton] at this

/-- **Stalks of the lowered curve are those of `D.C`.** -/
noncomputable def stalkEquiv (x₀ : lowC.{w, v} D) :
    D.C.presheaf.stalk (ptC.{w, v} D x₀) ≃+* (lowC.{w, v} D).presheaf.stalk x₀ :=
  ((asIso ((lowEC.{w, v} D).hom.stalkMap ((homeoLift.{w, v} (lowC.{w, v} D)).symm x₀))).commRingCatIsoToRingEquiv.trans
    (stalkIsoL.{w, v} (Y := (lowC.{w, v} D).toLocallyRingedSpace)
      ((homeoLift.{w, v} (lowC.{w, v} D)).symm x₀)).commRingCatIsoToRingEquiv).trans ULift.ringEquiv

/-- **Reader B's curve, lowered to the small universe.** -/
noncomputable def lowerCurve : ReaderFFBSDB.CurveData.{v} where
  k := kLow.{w, v} D
  C := lowC.{w, v} D
  integral := inferInstance
  str := lowStr.{w, v} D
  smooth1 := by
    have := D.smooth1
    have : SmoothOfRelativeDimension 1 (schemeLift.{w, v}.map (lowStr.{w, v} D)) := by
      rw [lowStr_spec]
      exact (inferInstance : SmoothOfRelativeDimension (0 + (1 + 0))
        ((lowEC.{w, v} D).hom ≫ D.str ≫ (baseIso (ekLow.{w, v} D)).inv))
    exact smoothOfRelativeDimension_of_lift.{w, v} 1 (lowStr.{w, v} D)
  proper := by
    have := D.proper
    have : IsProper (schemeLift.{w, v}.map (lowStr.{w, v} D)) := by rw [lowStr_spec]; infer_instance
    exact isProper_of_lift.{w, v} (lowStr.{w, v} D)
  geomInt := by
    have := D.geomInt
    have hr : MorphismProperty.RespectsIso @GeometricallyIntegral :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : GeometricallyIntegral (schemeLift.{w, v}.map (lowStr.{w, v} D)) := by
      rw [lowStr_spec, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral,
        MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral]
      infer_instance
    exact geometricallyIntegral_of_lift.{w, v} (lowStr.{w, v} D)
  dvr x₀ hx₀ := by
    have := D.dvr (ptC.{w, v} D x₀) (isClosed_ptC.{w, v} D hx₀)
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (stalkEquiv.{w, v} D x₀)

theorem lowerCurve_C : (lowerCurve.{w, v} D).C = lowC.{w, v} D := rfl

end FFUniv
