import Closure.TateBGmPull

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's `coeff` IS reader B's `muMap` (run 2026-12-23T1627Z)

Piece (c)(ii) of the closure plan. At universe 0.

For every `T : Kummer P ℓ` (OpenAI's frozen comparator data) and every `g : Y ⟶ Z`, OpenAI's coefficient map
`T.coeff g n : (T.invImage g).star (T.F Z n) ⟶ T.F Y n` is, under `TateBPull.starIso` (OpenAI's `star` is reader B's
pullback) and `TateBKummer.muIso` (OpenAI's `F` is reader B's `μ_{ℓⁿ}`), reader B's `muMap g (ℓ ^ n)` carried to
Mathlib's site (`coeff_eq`). The only property of `coeff` used is `Kummer.canonical` (its value on sections), with
`Kummer.mono` (the inclusion into `g Y` is mono) and the adjunction of `invImage`; on reader B's side,
`TateBGmPull.transpose_sections` (its pullback of units on sections).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBCoeff

noncomputable section

variable {Y Z : Scheme.{0}} (g : Y ⟶ Z) {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ) (n : ℕ)

/-- Reader B's `muMap g (ℓ ^ n)`, carried to Mathlib's site, between OpenAI's `T.F Z n` and `T.F Y n`. -/
def coeffB : (TateBPull.pullB g).obj (T.F Z n) ⟶ T.F Y n :=
  (TateBPull.pullB g).map (TateBKummer.muIso (Y := Z) T n).inv ≫
    (SheafHTransport.congrU Y).functor.map
      ((ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.mu Z (ℓ ^ n))) ≫
        ReaderTateB.muMap g (ℓ ^ n)) ≫
    (TateBKummer.muIso (Y := Y) T n).hom

/-- `coeffB` followed by OpenAI's inclusion into `g Y` is the carried 𝔾_m pullback `gamma` after the inclusion on
`Z`. -/
lemma coeffB_incl :
    coeffB g T n ≫ T.incl Y n =
      (TateBPull.pullB g).map (T.incl Z n ≫ (TateBKummer.gmIso (T.g Z)).inv) ≫ TateBGmPull.gamma g (T.g Y) := by
  have h1 : (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.mu Z (ℓ ^ n))) ≫
      ReaderTateB.muMap g (ℓ ^ n) ≫ kernel.ι (ℓ ^ n • 𝟙 (ReaderTateB.Gm Y)) =
      (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).inverse.map (TateBKummer.fB (ℓ := ℓ) (Y := Z) n)) ≫
        (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.Gm Z)) ≫
          ReaderTateB.gmMap g :=
    (congrArg (_ ≫ ·) (ReaderTateB.muMap_ι g _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ReaderTateB.gmMap g) (((ReaderTateB.pull g).map_comp _ _).symm.trans
        ((congrArg (ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.naturality
          (kernel.ι (ℓ ^ n • 𝟙 (ReaderTateB.Gm Z)))).symm).trans ((ReaderTateB.pull g).map_comp _ _)))).trans
        (Category.assoc _ _ _)))
  have h2 : (SheafHTransport.congrU Y).functor.map
        ((ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.mu Z (ℓ ^ n))) ≫
          ReaderTateB.muMap g (ℓ ^ n)) ≫ TateBKummer.fB (ℓ := ℓ) (Y := Y) n =
      (TateBPull.pullB g).map (TateBKummer.fB (ℓ := ℓ) (Y := Z) n) ≫
        (SheafHTransport.congrU Y).functor.map
          ((ReaderTateB.pull g).map ((SheafHTransport.congrU Z).unitIso.inv.app (ReaderTateB.Gm Z)) ≫
            ReaderTateB.gmMap g) :=
    (((SheafHTransport.congrU Y).functor.map_comp _ _).symm.trans
      (congrArg (SheafHTransport.congrU Y).functor.map ((Category.assoc _ _ _).trans h1))).trans
      ((SheafHTransport.congrU Y).functor.map_comp _ _)
  have h3 : (TateBKummer.muIso (Y := Z) T n).inv ≫ TateBKummer.fB (ℓ := ℓ) (Y := Z) n =
      T.incl Z n ≫ (TateBKummer.gmIso (T.g Z)).inv := TateBKummer.muInv_f T n
  rw [← h3, Functor.map_comp, coeffB, Category.assoc, Category.assoc, TateBKummer.muIso_incl,
    ← Category.assoc _ (TateBKummer.fB n), h2, TateBGmPull.gamma, Category.assoc, Category.assoc]

/-- Reader B's carried transpose of `coeffB`, after OpenAI's inclusion, is the carried 𝔾_m transpose after the
inclusion on `Z`. -/
lemma transpose_coeffB [(baseChange g).IsContinuous Z.smallEtaleTopology Y.smallEtaleTopology] :
    ((TateBPull.adjB g).homEquiv _ _ (coeffB g T n) ≫ (TateBPull.pushIso g).hom.app (T.F Y n)) ≫
        ((baseChange g).sheafPushforwardContinuous AddCommGrpCat.{1} Z.smallEtaleTopology
          Y.smallEtaleTopology).map (T.incl Y n) =
      (T.incl Z n ≫ (TateBKummer.gmIso (T.g Z)).inv) ≫
        (TateBPull.adjB g).homEquiv _ _ (TateBGmPull.gamma g (T.g Y)) :=
  (congrArg (· ≫ _) (Category.comp_id _)).trans (((TateBPull.adjB g).homEquiv_naturality_right _ _).symm.trans
    ((congrArg ((TateBPull.adjB g).homEquiv _ _) (coeffB_incl g T n)).trans
      ((TateBPull.adjB g).homEquiv_naturality_left _ _)))

/-- `gmIso⁻¹` of any section `t` of OpenAI's `g Z` is the class of the unit `GZ.sections U t`. -/
lemma gmIso_inv_sections (G : Gm Z) (U : Z.Etale) (t : G.sheaf.obj.obj (op U)) :
    (TateBKummer.gmIso G).inv.hom.app (op U) t =
      (toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app (op ((ReaderTateB.up Z).obj U))
        (ULift.up (G.sections U t)) := by
  have h1 := TateBGmPull.gmIso_toSheafify G U (ULift.up (G.sections U t))
  have h2 : TateBKummer.compEquiv G U (ULift.up (G.sections U t)) = t := (G.sections U).symm_apply_apply t
  have h3 := ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app (op U)) (TateBKummer.gmIso G).hom_inv_id)
    ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app (op ((ReaderTateB.up Z).obj U))
        (ULift.up (G.sections U t)))
  calc (TateBKummer.gmIso G).inv.hom.app (op U) t
      = (TateBKummer.gmIso G).inv.hom.app (op U) ((TateBKummer.gmIso G).hom.hom.app (op U)
          ((toSheafify (ReaderTateB.J Z) (ReaderTateB.unitsPresheaf Z)).app (op ((ReaderTateB.up Z).obj U))
            (ULift.up (G.sections U t)))) :=
        congrArg (ConcreteCategory.hom ((TateBKummer.gmIso G).inv.hom.app (op U))) (h1.trans h2).symm
    _ = _ := h3

/-- **OpenAI's coefficient map is reader B's `muMap`**: for every `T : Kummer P ℓ`, every `g : Y ⟶ Z` and every `n`,
`T.coeff g n = starIso ≫ coeffB`, where `coeffB` is reader B's `muMap g (ℓ ^ n)` carried to Mathlib's site through
`muIso`. -/
theorem coeff_eq :
    T.coeff g n = (TateBPull.starIso (T.invImage g)).hom.app (T.F Z n) ≫ coeffB g T n := by
  haveI := (T.invImage g).continuous
  have := (T.invImage g).adj.isRightAdjoint
  have := T.mono Y n
  apply ((T.invImage g).adj.homEquiv _ _).injective
  rw [TateBPull.homEquiv_starIso, TateBPull.adjT_homEquiv]
  apply (cancel_mono (((baseChange g).sheafPushforwardContinuous AddCommGrpCat.{1} Z.smallEtaleTopology
    Y.smallEtaleTopology).map (T.incl Y n))).1
  refine Eq.trans ?_ (transpose_coeffB g T n).symm
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  induction U using Opposite.rec with | op U => ?_
  ext s
  apply ((T.g Y).sections ((baseChange g).obj U)).injective
  apply Additive.toMul.injective
  refine (T.canonical g n U s).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => Additive.toMul ((T.g Y).sections ((baseChange g).obj U)
    (((TateBPull.adjB g).homEquiv _ _ (TateBGmPull.gamma g (T.g Y))).hom.app (op U) z)))
      (gmIso_inv_sections (T.g Z) U ((T.incl Z n).hom.app (op U) s))).symm
  exact (TateBGmPull.transpose_sections g (T.g Y) U _).symm

end

end TateBCoeff
