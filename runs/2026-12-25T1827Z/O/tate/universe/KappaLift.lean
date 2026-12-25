import Readings.TateB
import Closure.UnivPullHLift
import Closure.UnivKappaGen

/-!
# Reader B's `constMap` and `pullH` along the universe lift

Run 2026-12-25T1827Z, piece (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Imports reader B's reading.

* `isTerminal_liftTop`: the universe lift of the étale site sends reader B's terminal object to a terminal object;
* `alphaInv X`: sections of the chain's inverse (restriction along the lift) at the terminal object are sections at
  the terminal object of the lift (an isomorphism); `sig X : Γ_X ⋙ U ⟶ liftSh X ⋙ Γ_{L X}`, its mate composed with the
  value lift: the section comparison of `liftSh`;
* **`ell X : liftSh (ZZ X) ≅ ZZ (L X)`**: the identification of the constant sheaf `ℤ` along the lift whose section is
  `σ(1)` (the mate of `sig`, an isomorphism: Mathlib's `constantCommuteCompose` for the value lift, an iterated mate
  of `alphaInv` for the chain);
* **`kappa_eq`**: with `ell`, the lift of reader B's `constMap g` is reader B's `constMap (L.map g)`
  (`UnivKappa.cmap_lift`);
* **`pullH_lift`**: reader B's `pullH g φ` moved along the lift is reader B's own `pullH (L.map g)`.
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv TwoSquare

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivKappaLift

noncomputable section

/-! ## Terminal objects -/

/-- An étale scheme over `Y` whose structure map is an isomorphism is terminal. -/
def isTerminalOfIsIso {Y : Scheme.{u}} (V : Y.Etale) [IsIso V.hom] : IsTerminal V :=
  IsTerminal.ofUniqueHom (fun W => MorphismProperty.Over.homMk (W.hom ≫ inv V.hom) (by simp) trivial)
    (fun W m => by
      apply MorphismProperty.Over.Hom.ext
      have := CategoryTheory.Over.w ((Scheme.Etale.forget Y).map m)
      change m.left ≫ V.hom = W.hom at this
      change m.left = W.hom ≫ inv V.hom
      rw [← this, Category.assoc, IsIso.hom_inv_id, Category.comp_id])

variable (X : Scheme.{v})

/-- The universe lift of reader B's terminal object is terminal. -/
def isTerminal_liftTop : IsTerminal ((UnivBaseLift.liftEtU.{w, v} X).obj (ReaderTateB.topObj X)) := by
  haveI : IsIso ((UnivEtLift.liftEt.{w, v} X).obj (Scheme.Etale.mk (𝟙 X))).hom := by
    change IsIso (schemeLift.{w, v}.map (𝟙 X))
    infer_instance
  exact (isTerminalOfIsIso ((UnivEtLift.liftEt.{w, v} X).obj (Scheme.Etale.mk (𝟙 X)))).isTerminalObj
    (ReaderTateB.up (schemeLift.{w, v}.obj X))

/-! ## Sections -/

/-- Sections at reader B's terminal object, values `AddCommGrpCat.{max v w + 1}`, on `Y₀`'s site. -/
abbrev SecW : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{max v w + 1} ⥤ AddCommGrpCat.{max v w + 1} :=
  (sheafSections (SheafHTransport.JU X) AddCommGrpCat.{max v w + 1}).obj (op (ReaderTateB.topObj X))

/-- Sections at reader B's terminal object of the lift. -/
abbrev SecL : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj X)) AddCommGrpCat.{max v w + 1} ⥤
    AddCommGrpCat.{max v w + 1} :=
  (sheafSections (SheafHTransport.JU (schemeLift.{w, v}.obj X)) AddCommGrpCat.{max v w + 1}).obj
    (op (ReaderTateB.topObj (schemeLift.{w, v}.obj X)))

/-- Sections at reader B's terminal object, values `AddCommGrpCat.{v + 1}`. -/
abbrev Sec0 : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{v + 1} ⥤ AddCommGrpCat.{v + 1} :=
  (sheafSections (SheafHTransport.JU X) AddCommGrpCat.{v + 1}).obj (op (ReaderTateB.topObj X))

/-- The comparison map of the terminal objects. -/
abbrev topMap : ReaderTateB.topObj (schemeLift.{w, v}.obj X) ⟶
    (UnivBaseLift.liftEtU.{w, v} X).obj (ReaderTateB.topObj X) :=
  (isTerminal_liftTop.{w, v} X).from _

instance isIso_topMap : IsIso (topMap.{w, v} X) :=
  ⟨⟨(ReaderTateB.isTerminalTop (schemeLift.{w, v}.obj X)).from _,
    (ReaderTateB.isTerminalTop _).hom_ext _ _, (isTerminal_liftTop.{w, v} X).hom_ext _ _⟩⟩

/-- **Sections of the chain's inverse are sections of the lift** (inverse form). -/
def alphaInv : TwoSquare (UnivEtaleSheaf.chain.{w, v} X).inverse (SecL.{w, v} X) (SecW.{w, v} X) (𝟭 _) :=
  TwoSquare.mk _ _ _ _
    { app := fun M => ((UnivPushLift.chainInvU.{w, v} X).hom.app M).hom.app (op (ReaderTateB.topObj X)) ≫
        M.obj.map (topMap.{w, v} X).op
      naturality := fun M N f => by
        have h1 := congrArg (fun k => k.hom.app (op (ReaderTateB.topObj X)))
          ((UnivPushLift.chainInvU.{w, v} X).hom.naturality f)
        have h2 := f.hom.naturality (topMap.{w, v} X).op
        simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h1
        change (((UnivEtaleSheaf.chain.{w, v} X).inverse.map f).hom.app (op (ReaderTateB.topObj X)) ≫
            ((UnivPushLift.chainInvU.{w, v} X).hom.app N).hom.app (op (ReaderTateB.topObj X))) ≫
            N.obj.map (topMap.{w, v} X).op = _
        rw [h1, Category.assoc, Category.assoc]
        exact congrArg _ h2.symm }

instance isIso_alphaInv : IsIso (alphaInv.{w, v} X).natTrans := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun M => ?_)
  change IsIso (((UnivPushLift.chainInvU.{w, v} X).hom.app M).hom.app (op (ReaderTateB.topObj X)) ≫
    M.obj.map (topMap.{w, v} X).op)
  have h0 : IsIso ((UnivPushLift.chainInvU.{w, v} X).hom.app M).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((UnivPushLift.chainInvU.{w, v} X).hom.app M)))
  have h1 : IsIso (((UnivPushLift.chainInvU.{w, v} X).hom.app M).hom.app (op (ReaderTateB.topObj X))) :=
    NatIso.isIso_app_of_isIso _ _
  have h3 : IsIso (topMap.{w, v} X).op := @isIso_op _ _ _ _ _ (isIso_topMap.{w, v} X)
  have h2 : IsIso (M.obj.map (topMap.{w, v} X).op) := Functor.map_isIso M.obj _
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- The section comparison of the chain: `Γ_X ⟶ chain ⋙ Γ_{L X}`, the mate of `alphaInv`. -/
def sigC : TwoSquare (SecW.{w, v} X) (UnivEtaleSheaf.chain.{w, v} X).functor (𝟭 _) (SecL.{w, v} X) :=
  (mateEquiv (UnivEtaleSheaf.chain.{w, v} X).toAdjunction Adjunction.id).symm (alphaInv.{w, v} X)

/-- The value lift on sections (the identity), `UnivKappa.secSq`. -/
def sigU : TwoSquare (Sec0 X) (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU X)) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
    (SecW.{w, v} X) :=
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} X
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU X)
  UnivKappa.secSq (SheafHTransport.JU X) AddCommGrpCat.uliftFunctor.{w + 1, v + 1} (T := ReaderTateB.topObj X)

/-- **The section comparison of `liftSh`**: `Γ_X ⋙ U ⟶ liftSh X ⋙ Γ_{L X}`. -/
def sig : TwoSquare (Sec0 X) (UnivEtaleSheaf.liftSh.{w, v} X) AddCommGrpCat.uliftFunctor.{w + 1, v + 1} (SecL.{w, v} X) :=
  sigU.{w, v} X ≫ᵥ sigC.{w, v} X

/-! ## The constant sheaf `ℤ` along the lift -/

/-- Reader B's constant-sheaf adjunction (any universe). -/
abbrev aB (Y : Scheme.{u}) := constantSheafAdj (ReaderTateB.J Y) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Y)

/-- `ULift ℤ` across the universes. -/
def uZ : AddCommGrpCat.uliftFunctor.{w + 1, v + 1}.obj (AddCommGrpCat.of (ULift.{v + 1} ℤ)) ≅
    AddCommGrpCat.of (ULift.{max v w + 1} ℤ) :=
  (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm) :
    ULift.{w + 1} (ULift.{v + 1} ℤ) ≃+ ULift.{max v w + 1} ℤ).toAddCommGrpIso

/-- The mate of `sig`: `U ⋙ c_{L X} ⟶ c_X ⋙ liftSh X`. -/
abbrev mateSig := ((mateEquiv (aB X) (aB (schemeLift.{w, v}.obj X))).symm (sig.{w, v} X)).natTrans

instance isIso_mateSig : IsIso (mateSig.{w, v} X) := by
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} X
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU X)
  let aW := constantSheafAdj (SheafHTransport.JU X) AddCommGrpCat.{max v w + 1} (ReaderTateB.isTerminalTop X)
  have e := UnivKappa.mateEquiv_symm_vcomp (aB X) aW (aB (schemeLift.{w, v}.obj X)) (sigU.{w, v} X)
    (sigC.{w, v} X)
  have h1 : IsIso ((mateEquiv (aB X) aW).symm (sigU.{w, v} X)).natTrans :=
    UnivKappa.isIso_mate_secSq (SheafHTransport.JU X) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
      (ReaderTateB.isTerminalTop X)
  have h2 : IsIso ((mateEquiv aW (aB (schemeLift.{w, v}.obj X))).symm (sigC.{w, v} X)).natTrans :=
    UnivPushLift.isIso_iterated aW (aB (schemeLift.{w, v}.obj X)) Adjunction.id
      (UnivEtaleSheaf.chain.{w, v} X).toAdjunction (alphaInv.{w, v} X)
  exact (congrArg (fun t => IsIso (TwoSquare.natTrans t)) e).mpr (UnivKappa.isIso_hComp' _ _)

/-- **The constant sheaf `ℤ` along the lift**, the identification whose section is the lift of `1`. -/
def ell : (UnivEtaleSheaf.liftSh.{w, v} X).obj (ReaderTateB.ZZ X) ≅ ReaderTateB.ZZ (schemeLift.{w, v}.obj X) :=
  (asIso ((constantSheaf _ _).map (uZ.{w, v}).inv ≫ (mateSig.{w, v} X).app (AddCommGrpCat.of (ULift.{v + 1} ℤ)))).symm

/-- The section of `ell⁻¹` is `σ(1)`. -/
theorem homEquiv_ell_inv : (aB (schemeLift.{w, v}.obj X)).homEquiv _ _ (ell.{w, v} X).inv =
    uZ.{w, v}.inv ≫ AddCommGrpCat.uliftFunctor.{w + 1, v + 1}.map ((aB X).unit.app _) ≫
      (sig.{w, v} X).natTrans.app ((constantSheaf _ _).obj (AddCommGrpCat.of (ULift.{v + 1} ℤ))) := by
  change (aB (schemeLift.{w, v}.obj X)).homEquiv _ _ ((constantSheaf _ _).map (uZ.{w, v}).inv ≫
    (mateSig.{w, v} X).app (AddCommGrpCat.of (ULift.{v + 1} ℤ))) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  congr 1
  exact (unit_mateEquiv_symm (aB X) (aB (schemeLift.{w, v}.obj X)) (sig.{w, v} X) _).symm

-- `ell` is used below only through `homEquiv_ell_inv` and its inverse laws: keep `rfl` checks from unfolding it.
attribute [irreducible] ell

/-! ## Reader B's `constMap` in the shape of `UnivKappa.cmap` -/

section Tau

universe t s

/-- Restriction to reader B's terminal object of the sections of a pushforward along `siteMap g`. -/
def tauG {Y Z : Scheme.{u}} (g : Y ⟶ Z) (A : Type t) [Category.{s} A] :
    (ReaderTateB.siteMap g).sheafPushforwardContinuous A (ReaderTateB.J Z) (ReaderTateB.J Y) ⋙
      (sheafSections (ReaderTateB.J Z) A).obj (op (ReaderTateB.topObj Z)) ⟶
    (sheafSections (ReaderTateB.J Y) A).obj (op (ReaderTateB.topObj Y)) where
  app P := P.obj.map (((ReaderTateB.isTerminalTop Z).isTerminalObj (ReaderTateB.siteMap g)).from
    (ReaderTateB.topObj Y)).op
  naturality P Q f := (f.hom.naturality _).symm

/-- **Reader B's `constMap g` is `UnivKappa.cmap`** (by `rfl`). -/
theorem constMap_eq {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    ReaderTateB.constMap g = UnivKappa.cmap (aB Z) (aB Y) (ReaderTateB.adj g) (tauG g AddCommGrpCat.{u + 1})
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) := rfl

end Tau

/-! ## The push square and the sections -/

section Push

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- The image of the terminal object under the lift of `siteMap g` is terminal. -/
def isTerminal_liftSiteTop : IsTerminal ((UnivBaseLift.liftEtU.{w, v} Y₀).obj
    ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z₀))) :=
  (isTerminal_liftTop.{w, v} Y₀).ofIso ((UnivBaseLift.liftEtU.{w, v} Y₀).mapIso
    ((ReaderTateB.isTerminalTop Y₀).uniqueUpToIso
      ((ReaderTateB.isTerminalTop Z₀).isTerminalObj (ReaderTateB.siteMap g))))

/-- **The chain's inverse square is compatible with the sections** (inverse form). -/
theorem sections_invSquare (M : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}) :
    (SecW.{w, v} Z₀).map ((UnivPushLift.invSquare.{w, v} (ReaderTateB.siteMap g)
        (ReaderTateB.siteMap (schemeLift.{w, v}.map g)) (UnivBaseLift.siteLift.{w, v} g)).hom.app M) ≫
      (alphaInv.{w, v} Z₀).natTrans.app ((UnivPushLift.pushL.{w, v} (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).obj M) ≫
        (tauG (schemeLift.{w, v}.map g) AddCommGrpCat.{max v w + 1}).app M =
    (tauG g AddCommGrpCat.{max v w + 1}).app ((UnivEtaleSheaf.chain.{w, v} Y₀).inverse.obj M) ≫
      (alphaInv.{w, v} Y₀).natTrans.app M := by
  let tZ := ReaderTateB.topObj Z₀
  let N := (UnivPushLift.pushL.{w, v} (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).obj M
  let eZ : (ReaderTateB.siteMap (schemeLift.{w, v}.map g)).obj ((UnivBaseLift.liftEtU.{w, v} Z₀).obj tZ) ⟶
      (UnivBaseLift.liftEtU.{w, v} Y₀).obj ((ReaderTateB.siteMap g).obj tZ) :=
    (UnivBaseLift.siteLift.{w, v} g).hom.app tZ
  let aL := ((ReaderTateB.isTerminalTop (schemeLift.{w, v}.obj Z₀)).isTerminalObj
    (ReaderTateB.siteMap (schemeLift.{w, v}.map g))).from (ReaderTateB.topObj (schemeLift.{w, v}.obj Y₀))
  have hcancel : ((UnivPushLift.chainInvU.{w, v} Z₀).inv.app N).hom.app (op tZ) ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).hom.app N).hom.app (op tZ) = 𝟙 _ :=
    congrArg (fun k => k.hom.app (op tZ)) ((UnivPushLift.chainInvU.{w, v} Z₀).inv_hom_id_app N)
  have hn := ((UnivPushLift.chainInvU.{w, v} Y₀).hom.app M).hom.naturality
    (((ReaderTateB.isTerminalTop Z₀).isTerminalObj (ReaderTateB.siteMap g)).from (ReaderTateB.topObj Y₀)).op
  change (((UnivPushLift.chainInvU.{w, v} Y₀).hom.app M).hom.app (op ((ReaderTateB.siteMap g).obj tZ)) ≫
      (𝟙 _ ≫ M.obj.map eZ.op ≫ 𝟙 _) ≫
      ((UnivPushLift.chainInvU.{w, v} Z₀).inv.app N).hom.app (op tZ)) ≫
      (((UnivPushLift.chainInvU.{w, v} Z₀).hom.app N).hom.app (op tZ) ≫
        M.obj.map ((ReaderTateB.siteMap (schemeLift.{w, v}.map g)).map (topMap.{w, v} Z₀)).op) ≫
      M.obj.map aL.op = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have E := (reassoc_of% hcancel)
    (M.obj.map ((ReaderTateB.siteMap (schemeLift.{w, v}.map g)).map (topMap.{w, v} Z₀)).op ≫ M.obj.map aL.op)
  have E2 := (reassoc_of% hn) (M.obj.map (topMap.{w, v} Y₀).op)
  refine (congrArg (fun k => ((UnivPushLift.chainInvU.{w, v} Y₀).hom.app M).hom.app
    (op ((ReaderTateB.siteMap g).obj tZ)) ≫ M.obj.map eZ.op ≫ k) E).trans ((?_ : _ = _).trans E2.symm)
  congr 1
  change M.obj.map _ ≫ M.obj.map _ ≫ M.obj.map _ = M.obj.map ((UnivBaseLift.liftEtU.{w, v} Y₀).map
    (((ReaderTateB.isTerminalTop Z₀).isTerminalObj (ReaderTateB.siteMap g)).from (ReaderTateB.topObj Y₀))).op ≫
      M.obj.map (topMap.{w, v} Y₀).op
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [← op_comp]
  congr 1
  exact (isTerminal_liftSiteTop.{w, v} g).hom_ext _ _

/-- Reader B's push square of `liftSh` along `g` (`UnivPullLift.pushSqLift`). -/
abbrev pushSqB := UnivPullLift.pushSqLift.{w, v} (ReaderTateB.siteMap g) (ReaderTateB.siteMap (schemeLift.{w, v}.map g))
  (UnivBaseLift.siteLift.{w, v} g)

theorem sig_app (X : Scheme.{v}) (F : Sheaf (SheafHTransport.JU X) AddCommGrpCat.{v + 1}) :
    (sig.{w, v} X).natTrans.app F = (sigC.{w, v} X).natTrans.app ((UnivSheafUlift.ul.{w + 1} _).obj F) := by
  simp [sig, sigU, UnivKappa.secSq, TwoSquare.vComp]
  exact Category.id_comp _

theorem pushSqB_app (P : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}) :
    (pushSqB.{w, v} g).natTrans.app P = (UnivPushLift.pushSq.{w, v} (ReaderTateB.siteMap g)
      (ReaderTateB.siteMap (schemeLift.{w, v}.map g)) (UnivBaseLift.siteLift.{w, v} g)).natTrans.app
        ((UnivSheafUlift.ul.{w + 1} _).obj P) := by
  simp [pushSqB, UnivPullLift.pushSqLift, UnivPullLift.sqUl, UnivUlPull.sqU, TwoSquare.vComp]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- **The push square of `liftSh` is compatible with the section comparisons.** -/
theorem sections_pushSqB (P : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}) :
    (sig.{w, v} Z₀).natTrans.app ((ReaderTateB.push g).obj P) ≫ (SecL.{w, v} Z₀).map ((pushSqB.{w, v} g).natTrans.app P) ≫
      (tauG (schemeLift.{w, v}.map g) AddCommGrpCat.{max v w + 1}).app ((UnivEtaleSheaf.liftSh.{w, v} Y₀).obj P) =
    AddCommGrpCat.uliftFunctor.{w + 1, v + 1}.map ((tauG g AddCommGrpCat.{v + 1}).app P) ≫
      (sig.{w, v} Y₀).natTrans.app P := by
  rw [sig_app, sig_app, pushSqB_app]
  exact UnivKappa.sections_pushSq (UnivEtaleSheaf.chain.{w, v} Y₀).toAdjunction
    (UnivEtaleSheaf.chain.{w, v} Z₀).toAdjunction (alphaInv.{w, v} Y₀) (alphaInv.{w, v} Z₀)
    (TwoSquare.mk _ _ _ _ (UnivPushLift.invSquare.{w, v} (ReaderTateB.siteMap g)
      (ReaderTateB.siteMap (schemeLift.{w, v}.map g)) (UnivBaseLift.siteLift.{w, v} g)).hom)
    (tauG g AddCommGrpCat.{max v w + 1}) (tauG (schemeLift.{w, v}.map g) AddCommGrpCat.{max v w + 1})
    (sections_invSquare.{w, v} g) ((UnivSheafUlift.ul.{w + 1} _).obj P)

/-- The lift of reader B's `constMap g`, through `ell` and `pullLiftB`. -/
def kappaE : ReaderTateB.ZZ (schemeLift.{w, v}.obj Y₀) ⟶
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).obj (ReaderTateB.ZZ (schemeLift.{w, v}.obj Z₀)) :=
  (ell.{w, v} Y₀).inv ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.constMap g) ≫
    (UnivPullHLift.pullLiftB.{w, v} g).inv.app (ReaderTateB.ZZ Z₀) ≫
    (ReaderTateB.pull (schemeLift.{w, v}.map g)).map (ell.{w, v} Z₀).hom

/-- **The lift of reader B's `constMap g` is reader B's `constMap (L.map g)`.** -/
theorem kappaE_eq : kappaE.{w, v} g = ReaderTateB.constMap (schemeLift.{w, v}.map g) := by
  haveI : IsIso ((mateEquiv (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g))).symm
      (pushSqB.{w, v} g)).natTrans :=
    UnivPullLift.isIso_pullSqLift.{w, v} _ _ _ (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g))
  rw [constMap_eq (schemeLift.{w, v}.map g)]
  exact UnivKappa.cmap_lift (aB Z₀) (aB Y₀) (aB (schemeLift.{w, v}.obj Z₀)) (aB (schemeLift.{w, v}.obj Y₀))
    (ReaderTateB.adj g) (ReaderTateB.adj (schemeLift.{w, v}.map g)) (tauG g AddCommGrpCat.{v + 1})
    (tauG (schemeLift.{w, v}.map g) AddCommGrpCat.{max v w + 1}) (sig.{w, v} Z₀) (sig.{w, v} Y₀) (pushSqB.{w, v} g)
    _ _ uZ.{w, v} (ell.{w, v} Z₀) (ell.{w, v} Y₀) (homEquiv_ell_inv.{w, v} Z₀) (homEquiv_ell_inv.{w, v} Y₀)
    (sections_pushSqB.{w, v} g)

end Push

/-! ## Reader B's `pullH` along the lift -/

/-- Over variables: `f ≫ P e ≫ P e⁻¹ = f`. -/
theorem cancel_map {C : Type*} {D : Type*} [Category C] [Category D] (P : C ⥤ D) {X Y : C} {V : D}
    (f : V ⟶ P.obj X) (e : X ≅ Y) : f ≫ P.map e.hom ≫ P.map e.inv = f := by
  rw [← P.map_comp, e.hom_inv_id, P.map_id, Category.comp_id]

section PullH

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

/-- Cohomology of `Y₀` into `Ext` from the lift's `ℤ`: `extEquivLift`, then `ell`. -/
def hE (Y₀ : Scheme.{v}) (F : ReaderTateB.Sh Y₀) (n : ℕ) (y : ReaderTateB.Hn Y₀ F n) :
    ReaderTateB.Hn (schemeLift.{w, v}.obj Y₀) ((UnivEtaleSheaf.liftSh.{w, v} Y₀).obj F) n :=
  (Abelian.Ext.mk₀ (ell.{w, v} Y₀).inv).comp (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ n y) (zero_add n)

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- `kappaE_eq` without the last identification. -/
theorem kappaE'_eq : (ell.{w, v} Y₀).inv ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.constMap g) ≫
      (UnivPullHLift.pullLiftB.{w, v} g).inv.app (ReaderTateB.ZZ Z₀) =
    ReaderTateB.constMap (schemeLift.{w, v}.map g) ≫
      (ReaderTateB.pull (schemeLift.{w, v}.map g)).map (ell.{w, v} Z₀).inv := by
  rw [← kappaE_eq]
  exact (congrArg (fun k => (ell.{w, v} Y₀).inv ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.constMap g) ≫ k)
    (cancel_map (ReaderTateB.pull (schemeLift.{w, v}.map g))
      ((UnivPullHLift.pullLiftB.{w, v} g).inv.app (ReaderTateB.ZZ Z₀)) (ell.{w, v} Z₀))).symm

/-- Reader B's `pullH`, unfolded (any universe). -/
theorem pullH_eq {Y Z : Scheme.{u}} (f : Y ⟶ Z) {G : ReaderTateB.Sh Z} {F : ReaderTateB.Sh Y}
    (ψ : (ReaderTateB.pull f).obj G ⟶ F) (n : ℕ) (y : ReaderTateB.Hn Z G n) :
    ReaderTateB.pullH f ψ n y = ((Abelian.Ext.mk₀ (ReaderTateB.constMap f)).comp
      (y.mapExactFunctor (ReaderTateB.pull f)) (zero_add n)).comp (Abelian.Ext.mk₀ ψ) (add_zero n) := rfl

/-- `pullH g φ` along the lift, before the identification of the constant sheaf of `Z₀`. -/
theorem pullH_liftK {G : ReaderTateB.Sh Z₀} {F : ReaderTateB.Sh Y₀} (φ : (ReaderTateB.pull g).obj G ⟶ F) (n : ℕ)
    (x : ReaderTateB.Hn Z₀ G n) :
    hE.{w, v} Y₀ F n (ReaderTateB.pullH g φ n x) =
      ((Abelian.Ext.mk₀ ((ell.{w, v} Y₀).inv ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (ReaderTateB.constMap g) ≫
          (UnivPullHLift.pullLiftB.{w, v} g).inv.app (ReaderTateB.ZZ Z₀))).comp
        ((x.mapExactFunctor (UnivEtaleSheaf.liftSh.{w, v} Z₀)).mapExactFunctor
          (ReaderTateB.pull (schemeLift.{w, v}.map g))) (zero_add n)).comp
        (Abelian.Ext.mk₀ ((UnivPullHLift.pullLiftB.{w, v} g).hom.app G ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map φ))
          (add_zero n) := by
  have key := UnivPullHLift.pullExt_lift (ReaderTateB.pull g) (ReaderTateB.pull (schemeLift.{w, v}.map g))
    (UnivEtaleSheaf.liftSh.{w, v} Z₀) (UnivEtaleSheaf.liftSh.{w, v} Y₀) (UnivPullHLift.pullLiftB.{w, v} g) x
    (ReaderTateB.constMap g) φ
  simp only [hE]
  rw [pullH_eq, UnivPullHLift.extEquivLift_apply, key]
  simp only [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- `hE` moved by the lift's pullback. -/
theorem hE_map {G : ReaderTateB.Sh Z₀} (n : ℕ) (x : ReaderTateB.Hn Z₀ G n) :
    (hE.{w, v} Z₀ G n x).mapExactFunctor (ReaderTateB.pull (schemeLift.{w, v}.map g)) =
      (Abelian.Ext.mk₀ ((ReaderTateB.pull (schemeLift.{w, v}.map g)).map (ell.{w, v} Z₀).inv)).comp
        ((x.mapExactFunctor (UnivEtaleSheaf.liftSh.{w, v} Z₀)).mapExactFunctor
          (ReaderTateB.pull (schemeLift.{w, v}.map g))) (zero_add n) := by
  simp only [hE]
  rw [UnivPullHLift.extEquivLift_apply, Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]

/-- **Reader B's `pullH g φ` along the universe lift is reader B's `pullH (L.map g)`** of the lifted `φ` (through
`pullLiftB`). -/
theorem pullH_lift {G : ReaderTateB.Sh Z₀} {F : ReaderTateB.Sh Y₀} (φ : (ReaderTateB.pull g).obj G ⟶ F) (n : ℕ)
    (x : ReaderTateB.Hn Z₀ G n) :
    hE.{w, v} Y₀ F n (ReaderTateB.pullH g φ n x) =
      ReaderTateB.pullH (schemeLift.{w, v}.map g)
        ((UnivPullHLift.pullLiftB.{w, v} g).hom.app G ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map φ) n
        (hE.{w, v} Z₀ G n x) := by
  rw [pullH_liftK, pullH_eq, hE_map, Abelian.Ext.mk₀_comp_mk₀_assoc, ← kappaE'_eq]

end PullH

end

end UnivKappaLift
