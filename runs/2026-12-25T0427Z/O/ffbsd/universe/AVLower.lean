import Readings.FFBSDA
import Closure.FFUnivSeparatedULift
import Closure.FFUnivGrpULift

/-!
# Reader A's abelian variety over a small field is the lift of one in the small universe (row O176)

Run 2026-12-25T0427Z, piece (v3) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`, assembled from the general
tools of this run and run 0227Z. For a ring isomorphism `e : K₀ ≃+* K` with `K₀ : Type v`, `K : Type (max v w)` and
reader A's abelian variety `A` over `K` (`ReaderFFBSDA.AbelianVariety`):
* **`lowerAV e A : ReaderFFBSDA.AbelianVariety K₀`**: the scheme `X₀` with `schemeLift.obj X₀ ≅ A.X.left`
  (`lowerOver`, `mem_essImage_of_isProper`), its structure map to `Spec K₀` lowered by full faithfulness, the group
  object lowered by representability (`grpLower`), properness and geometric integrality reflected
  (`isProper_of_lift`, `geometricallyIntegral_of_lift`), integrality reflected (`isIntegral_of_lift`), local
  Noetherianity from local finite type over a field;
* **`overIso e A : (overLift (baseIso e)).obj (lowerAV e A).X ≅ A.X`** (over `Spec K`);
* **`ptsLower e A φ₀`**: reader A's points of `lowerAV e A` along `φ₀ : K₀ →+* L₀` are, as groups, the morphisms
  `(overLift (baseIso e)).obj (ptsObj φ₀) ⟶ A.X` (`g ↦ (overLift _).map g ≫ (overIso e A).hom`, by `rfl`).
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace FFUniv

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K)

/-- `Spec K₀`, lifted, is `Spec K`. -/
noncomputable def baseIso : schemeLift.{w, v}.obj (Spec (CommRingCat.of K₀)) ≅ Spec (CommRingCat.of K) :=
  (specLiftIso.{w, v} e).symm

variable (A : ReaderFFBSDA.AbelianVariety K)

theorem exists_lower : ∃ (X₀ : Scheme.{v}) (f₀ : X₀ ⟶ Spec (CommRingCat.of K₀))
    (eX : schemeLift.{w, v}.obj X₀ ≅ A.X.left), schemeLift.{w, v}.map f₀ = eX.hom ≫ A.X.hom ≫ (baseIso e).inv := by
  have : Small.{v} K := small_map e.symm.toEquiv
  have : Small.{v} (CommRingCat.of K) := this
  exact lowerOver.{w, v} (A.X.hom ≫ (baseIso e).inv) (mem_essImage_of_isProper.{w, v} A.X.hom)

/-- The lowered scheme. -/
noncomputable def lowX : Scheme.{v} := (exists_lower e A).choose

/-- Its structure map to `Spec K₀`. -/
noncomputable def lowF : lowX e A ⟶ Spec (CommRingCat.of K₀) := (exists_lower e A).choose_spec.choose

/-- `schemeLift.obj (lowX e A) ≅ A.X.left`. -/
noncomputable def lowE : schemeLift.{w, v}.obj (lowX e A) ≅ A.X.left :=
  (exists_lower e A).choose_spec.choose_spec.choose

theorem lowF_spec : schemeLift.{w, v}.map (lowF e A) = (lowE e A).hom ≫ A.X.hom ≫ (baseIso e).inv :=
  (exists_lower e A).choose_spec.choose_spec.choose_spec

/-- **The lowered scheme over `Spec K₀`, lifted, is `A.X` over `Spec K`.** -/
noncomputable def overIso : (overLift (baseIso e)).obj (Over.mk (lowF e A)) ≅ A.X :=
  Over.isoMk (lowE e A) (by
    change (lowE e A).hom ≫ A.X.hom = schemeLift.{w, v}.map (lowF e A) ≫ (baseIso e).hom
    rw [lowF_spec, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Reader A's abelian variety over `K`, lowered to `K₀`.** -/
noncomputable def lowerAV : ReaderFFBSDA.AbelianVariety K₀ where
  X := Over.mk (lowF e A)
  grp := grpLower (baseIso e) (overIso e A)
  proper := by
    have : IsProper (schemeLift.{w, v}.map (lowF e A)) := by rw [lowF_spec]; infer_instance
    exact isProper_of_lift.{w, v} (lowF e A)
  geomInt := by
    have hr : MorphismProperty.RespectsIso @GeometricallyIntegral :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : GeometricallyIntegral (schemeLift.{w, v}.map (lowF e A)) := by
      rw [lowF_spec, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral,
        MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral]
      infer_instance
    exact geometricallyIntegral_of_lift.{w, v} (lowF e A)
  integral := by
    have : IsIntegral (schemeLift.{w, v}.obj (lowX e A)) := IsIntegral.of_isIso (lowE e A).inv
    exact isIntegral_of_lift.{w, v} (lowX e A)
  noeth := by
    have : LocallyOfFiniteType (lowF e A) := by
      have : IsProper (schemeLift.{w, v}.map (lowF e A)) := by rw [lowF_spec]; infer_instance
      have := isProper_of_lift.{w, v} (lowF e A)
      infer_instance
    exact LocallyOfFiniteType.isLocallyNoetherian (lowF e A)

/-- **Reader A's points of the lowered abelian variety are, as groups, morphisms of the lift into `A.X`.** -/
noncomputable def ptsLower {L₀ : Type v} [CommRing L₀] (φ₀ : K₀ →+* L₀) :
    ReaderFFBSDA.Pts (lowerAV e A) φ₀ ≃* ((overLift (baseIso e)).obj (ReaderFFBSDA.ptsObj φ₀) ⟶ A.X) :=
  ptsMulEquiv (baseIso e) (overIso e A) _

theorem ptsLower_apply {L₀ : Type v} [CommRing L₀] (φ₀ : K₀ →+* L₀) (g : ReaderFFBSDA.Pts (lowerAV e A) φ₀) :
    ptsLower e A φ₀ g = (overLift (baseIso e)).map g ≫ (overIso e A).hom := rfl

end FFUniv
