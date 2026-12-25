import Closure.UnivEtaleSheaf

/-!
# The universe lift on the small étale site, and the chain as a restriction (general tool)

Run 2026-12-25T1627Z, piece (u4), pullback part, of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.
For `Y₀ : Scheme.{v}` and `L := schemeLift.{w, v}`:

* **`liftEt Y₀ : Y₀.Etale ⥤ (L.obj Y₀).Etale`**: an étale `Y₀`-scheme `U` goes to `L.obj U`, étale over `L.obj Y₀`
  (`UnivEtale.etale_lift`); full and faithful;
* `specLift`: on affine étale objects `liftEt` is `liftAE` (`Spec R ↦ Spec (ULift R)`, `schemeSpecIso`, natural by
  `UnivAffineEtale.specIsoNat`);
* **`liftEt_isDenseSubsite`**: `liftEt` is a dense subsite for the étale topologies (covers are jointly surjective, and
  the points of `L.obj U` are those of `U`; every étale scheme over the lift is covered by lifts of affine ones);
* **`midInv`**: the middle of `UnivEtaleSheaf.chain` (through the two affine étale sites) has, as inverse functor,
  the restriction along `liftEt`: `(midEquiv Y₀ A).inverse ≅ (liftEt Y₀).sheafPushforwardContinuous A …`, for any
  coefficients `A` with limits of size `v` and `max v w`. So the inverse of the chain computes sections:
  `(chain.inverse F)(U) = F(L.obj U)`.

The point of the last item: reader B's `push g` is a restriction along base change, so it commutes with a restriction
along `liftEt` as soon as base change commutes with the lift (next module), while the chain itself goes through the
affine étale sites, where base change is not defined.
-/

universe w v u t s

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivEtLift

noncomputable section

variable (Y₀ : Scheme.{v})

/-- The lift of an étale `Y₀`-scheme, étale over the lift of `Y₀`. -/
def liftEtObj (U : Y₀.Etale) : (schemeLift.{w, v}.obj Y₀).Etale :=
  haveI : Etale U.hom := U.prop
  Scheme.Etale.mk (schemeLift.{w, v}.map U.hom)

theorem liftEtObj_left (U : Y₀.Etale) : (liftEtObj.{w, v} Y₀ U).left = schemeLift.{w, v}.obj U.left := rfl

theorem liftEtObj_hom (U : Y₀.Etale) : (liftEtObj.{w, v} Y₀ U).hom = schemeLift.{w, v}.map U.hom := rfl

/-- **The universe lift on the small étale site.** -/
def liftEt : Y₀.Etale ⥤ (schemeLift.{w, v}.obj Y₀).Etale where
  obj := liftEtObj.{w, v} Y₀
  map {U V} f := MorphismProperty.Over.homMk (schemeLift.{w, v}.map f.left) (by
    change schemeLift.{w, v}.map f.left ≫ schemeLift.{w, v}.map V.hom = schemeLift.{w, v}.map U.hom
    rw [← Functor.map_comp, MorphismProperty.Over.w f])
  map_id U := by
    refine MorphismProperty.Over.Hom.ext ?_
    exact schemeLift.{w, v}.map_id U.left
  map_comp f g := by
    refine MorphismProperty.Over.Hom.ext ?_
    exact schemeLift.{w, v}.map_comp f.left g.left

theorem liftEt_map_left {U V : Y₀.Etale} (f : U ⟶ V) :
    ((liftEt.{w, v} Y₀).map f).left = schemeLift.{w, v}.map f.left := rfl

instance faithful_liftEt : (liftEt.{w, v} Y₀).Faithful where
  map_injective {U V} f g h := by
    refine MorphismProperty.Over.Hom.ext ?_
    exact schemeLift.{w, v}.map_injective (congrArg (fun k => k.left) h)

instance full_liftEt : (liftEt.{w, v} Y₀).Full where
  map_surjective {U V} h := by
    let g := fullyFaithfulSchemeLift.{w, v}.preimage h.left
    have hg : schemeLift.{w, v}.map g = h.left := fullyFaithfulSchemeLift.{w, v}.map_preimage _
    refine ⟨MorphismProperty.Over.homMk g ?_, ?_⟩
    · apply schemeLift.{w, v}.map_injective
      rw [Functor.map_comp, hg]
      exact MorphismProperty.Over.w h
    · refine MorphismProperty.Over.Hom.ext ?_
      exact hg

/-- **On affine étale objects, `liftEt` is `liftAE`.** -/
def specLift : Scheme.AffineEtale.Spec Y₀ ⋙ liftEt.{w, v} Y₀ ≅
    UnivAffineEtale.liftAE.{w, v} Y₀ ⋙ Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀) :=
  NatIso.ofComponents
    (fun X => MorphismProperty.Over.isoMk (schemeSpecIso.{w, v} X.left.unop) (by
      change (schemeSpecIso.{w, v} X.left.unop).hom ≫ (schemeSpecIso.{w, v} X.left.unop).inv ≫
        schemeLift.{w, v}.map X.hom = schemeLift.{w, v}.map X.hom
      rw [Iso.hom_inv_id_assoc]))
    (fun {X X'} f => by
      refine MorphismProperty.Over.Hom.ext ?_
      exact UnivAffineEtale.specIsoNat.{w, v} f.left.unop)

/-! ## `liftEt` is a dense subsite -/

theorem liftEt_base_apply {U V : Y₀.Etale} (f : U ⟶ V) (x : ((liftEt.{w, v} Y₀).obj U).left) :
    homeoLift.{w, v} V.left (((liftEt.{w, v} Y₀).map f).left x) = f.left (homeoLift.{w, v} U.left x) := rfl

instance liftEt_isCoverDense : (liftEt.{w, v} Y₀).IsCoverDense (schemeLift.{w, v}.obj Y₀).smallEtaleTopology where
  is_cover U := by
    refine GrothendieckTopology.superset_covering _ ?_
      ((Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).is_cover_of_isCoverDense _ U)
    rintro V f ⟨⟨A, a, b, fac⟩⟩
    let A₀ := (UnivAffineEtale.liftAE.{w, v} Y₀).objPreimage A
    let i : (liftEt.{w, v} Y₀).obj ((Scheme.AffineEtale.Spec Y₀).obj A₀) ≅
        (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).obj A :=
      (specLift.{w, v} Y₀).app A₀ ≪≫ (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).mapIso
        ((UnivAffineEtale.liftAE.{w, v} Y₀).objObjPreimageIso A)
    exact ⟨⟨(Scheme.AffineEtale.Spec Y₀).obj A₀, a ≫ i.inv, i.hom ≫ b, by simp [fac]⟩⟩

instance liftEt_isDenseSubsite : (liftEt.{w, v} Y₀).IsDenseSubsite Y₀.smallEtaleTopology
    (schemeLift.{w, v}.obj Y₀).smallEtaleTopology where
  functorPushforward_mem_iff {U S} := by
    rw [UnivAffineEtale.mem_smallEtale', UnivAffineEtale.mem_smallEtale']
    constructor
    · intro h x
      obtain ⟨V, f, v, ⟨Y, g, k, hg, hf⟩, hv⟩ := h ((homeoLift.{w, v} U.left).symm x)
      refine ⟨Y, g, homeoLift.{w, v} Y.left (k.left v), hg, ?_⟩
      have hfv : f.left v = ((liftEt.{w, v} Y₀).map g).left (k.left v) := by
        subst hf; rfl
      rw [← liftEt_base_apply, ← hfv, hv, Homeomorph.apply_symm_apply]
    · intro h x
      obtain ⟨Y, g, y, hg, hy⟩ := h (homeoLift.{w, v} U.left x)
      refine ⟨(liftEt.{w, v} Y₀).obj Y, (liftEt.{w, v} Y₀).map g, (homeoLift.{w, v} Y.left).symm y,
        ⟨Y, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, ?_⟩
      apply (homeoLift.{w, v} U.left).injective
      rw [liftEt_base_apply, Homeomorph.apply_symm_apply, hy]

/-! ## The middle of the chain is the restriction along `liftEt` -/

section Mid

variable (A : Type t) [Category.{s} A] [HasLimitsOfSize.{v, v} A] [HasLimitsOfSize.{max v w, max v w} A]

/-- The middle of `UnivEtaleSheaf.chain`: small étale site of `Y₀`, its affine étale site, the lift's affine étale
site, the lift's small étale site (exactly as in `chain`). -/
def midEquiv : Sheaf Y₀.smallEtaleTopology A ≌ Sheaf (schemeLift.{w, v}.obj Y₀).smallEtaleTopology A :=
  (UnivEtaleSheaf.affineEquiv Y₀ A).symm.trans ((UnivAffineEtale.sheafEquivAE.{w, v} Y₀ A).trans
    (UnivEtaleSheaf.affineEquiv (schemeLift.{w, v}.obj Y₀) A))

/-- Restriction along `liftEt`. -/
abbrev resLift : Sheaf (schemeLift.{w, v}.obj Y₀).smallEtaleTopology A ⥤ Sheaf Y₀.smallEtaleTopology A :=
  (liftEt.{w, v} Y₀).sheafPushforwardContinuous A Y₀.smallEtaleTopology (schemeLift.{w, v}.obj Y₀).smallEtaleTopology

/-- Restriction along `liftAE` is the inverse functor of `sheafEquivAE`. -/
def resAE : (UnivAffineEtale.liftAE.{w, v} Y₀).sheafPushforwardContinuous A (Scheme.AffineEtale.topology Y₀)
      (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) ≅
    (UnivAffineEtale.sheafEquivAE.{w, v} Y₀ A).inverse :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The inverse of the middle of the chain is the restriction along `liftEt`.** -/
def midInv : (midEquiv.{w, v} Y₀ A).inverse ≅ resLift.{w, v} Y₀ A := by
  let RY := (Scheme.AffineEtale.Spec Y₀).sheafPushforwardContinuous A (Scheme.AffineEtale.topology Y₀)
    Y₀.smallEtaleTopology
  let RL := (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) (schemeLift.{w, v}.obj Y₀).smallEtaleTopology
  let RA := (UnivAffineEtale.liftAE.{w, v} Y₀).sheafPushforwardContinuous A (Scheme.AffineEtale.topology Y₀)
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀))
  haveI := Functor.isContinuous_comp (UnivAffineEtale.liftAE.{w, v} Y₀)
    (Scheme.AffineEtale.Spec (schemeLift.{w, v}.obj Y₀)) (Scheme.AffineEtale.topology Y₀)
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) (schemeLift.{w, v}.obj Y₀).smallEtaleTopology
  -- restricting `resLift` to the affine étale site of `Y₀` is restricting along `liftAE ⋙ Spec`
  let e1 : resLift.{w, v} Y₀ A ⋙ RY ≅ RL ⋙ RA :=
    Functor.sheafPushforwardContinuousComp' (specLift.{w, v} Y₀) A (Scheme.AffineEtale.topology Y₀)
        Y₀.smallEtaleTopology (schemeLift.{w, v}.obj Y₀).smallEtaleTopology ≪≫
      (Functor.sheafPushforwardContinuousComp' (Iso.refl _) A (Scheme.AffineEtale.topology Y₀)
        (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀))
        (schemeLift.{w, v}.obj Y₀).smallEtaleTopology).symm
  haveI : RY.IsEquivalence := UnivEtaleSheaf.isEquivalence_affine Y₀ A
  exact (Functor.isoWhiskerRight (Functor.isoWhiskerLeft RL (resAE.{w, v} Y₀ A).symm) RY.inv ≪≫
    Functor.isoWhiskerRight e1.symm RY.inv ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (resLift.{w, v} Y₀ A) RY.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)

end Mid

end

end UnivEtLift
