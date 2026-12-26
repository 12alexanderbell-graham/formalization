import Closure.TateAB

/-!
# Blind reader A's `𝔾_m`, carried to reader B's site, is reader B's `𝔾_m` (run 2026-12-26T1027Z)

Piece (a5), first half, of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface): `TateAB.bSheaf f`
moves an abelian sheaf on reader A's big étale site of `Spec k` to reader B's site of `X` along four restrictions
(to the slice at `(X, f)`, along the iterated-slice equivalence, to the small étale site, to reader B's
universe-lifted site). Each is the pushforward along a continuous and cocontinuous functor, which commutes with
sheafification (Mathlib's `pushforwardContinuousSheafificationCompatibility`), and the composite of the four functors
sends `V` to the scheme `V.left`, so reader A's presheaf of units restricts to reader B's on the nose:

**`gmIso : TateAB.bSheaf f (ReaderTateA.Gm k) ≅ ReaderTateB.Gm X`**, and, the four functors being exact and additive,
**`muIso : TateAB.bSheaf f (ReaderTateA.mu k ℓ n) ≅ ReaderTateB.mu X (ℓ ^ n)`**.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TateAGm

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)

/-- Pushforward along a continuous and cocontinuous functor, applied to a sheafified presheaf. -/
abbrev compat {C D : Type*} [Category C] [Category D] (G : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [G.IsContinuous J K] [G.IsCocontinuous J K]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [∀ F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}, G.op.HasPointwiseRightKanExtension F] (P : Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (G.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K).obj ((presheafToSheaf K _).obj P) ≅
      (presheafToSheaf J _).obj (G.op ⋙ P) :=
  ((G.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u + 1} J K).app P).symm

/-- Step 1: restriction to the slice at `(X, f)`. -/
def step1 : (ReaderTateA.Gm k).over (ReaderTateA.Xo f) ≅
    (presheafToSheaf _ _).obj ((Over.forget (ReaderTateA.Xo f)).op ⋙ ReaderTateA.GmPre k) :=
  compat (Over.forget (ReaderTateA.Xo f)) _ _ (ReaderTateA.GmPre k)

/-- Step 2: along the iterated-slice equivalence (Mathlib's `sheafCongr.functor` is the pushforward along its
inverse). -/
def step2 (Q : (Over (ReaderTateA.Xo f))ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (TateASlice.sheafEquiv f).functor.obj ((presheafToSheaf _ _).obj Q) ≅
      (presheafToSheaf (TateASlice.JX f) _).obj ((TateASlice.sliceEquiv f).inverse.op ⋙ Q) :=
  compat (TateASlice.sliceEquiv f).inverse (TateASlice.JX f) ((ReaderTateA.J k).over (ReaderTateA.Xo f)) Q

/-- Step 3: restriction to the small étale site. -/
def step3 (Q : (Over (ReaderTateA.Xo f).left)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (SmallBig.res (ReaderTateA.Xo f).left).obj ((presheafToSheaf (TateASlice.JX f) _).obj Q) ≅
      (presheafToSheaf (ReaderTateA.Xo f).left.smallEtaleTopology _).obj
        ((Scheme.Etale.forget (ReaderTateA.Xo f).left).op ⋙ Q) :=
  compat (Scheme.Etale.forget (ReaderTateA.Xo f).left) _ _ Q

/-- Step 4: to reader B's universe-lifted site (`congrU`'s inverse is the pushforward along `down`). -/
def step4 (Q : ((ReaderTateA.Xo f).left.Etale)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.obj
        ((presheafToSheaf (ReaderTateA.Xo f).left.smallEtaleTopology _).obj Q) ≅
      (presheafToSheaf (ReaderTateB.J (ReaderTateA.Xo f).left) _).obj
        ((ReaderTateB.down (ReaderTateA.Xo f).left).op ⋙ Q) :=
  compat (ReaderTateB.down (ReaderTateA.Xo f).left) _ _ Q

/-- Reader A's presheaf of units, moved along the four functors, is reader B's presheaf of units. -/
def preIso : (ReaderTateB.down (ReaderTateA.Xo f).left).op ⋙ (Scheme.Etale.forget (ReaderTateA.Xo f).left).op ⋙
      (TateASlice.sliceEquiv f).inverse.op ⋙ (Over.forget (ReaderTateA.Xo f)).op ⋙ ReaderTateA.GmPre k ≅
    ReaderTateB.unitsPresheaf (ReaderTateA.Xo f).left :=
  Iso.refl _

/-- **Reader A's `𝔾_m`, carried to reader B's site of `X`, is reader B's `𝔾_m`.** -/
def gmIso : TateAB.bSheaf f (ReaderTateA.Gm k) ≅ ReaderTateB.Gm (ReaderTateA.Xo f).left :=
  (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.mapIso
      ((SmallBig.res (ReaderTateA.Xo f).left).mapIso ((TateASlice.sheafEquiv f).functor.mapIso (step1 f))) ≪≫
    (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.mapIso
      ((SmallBig.res (ReaderTateA.Xo f).left).mapIso (step2 f _)) ≪≫
    (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.mapIso (step3 f _) ≪≫
    step4 f _ ≪≫ (presheafToSheaf _ _).mapIso (preIso f)

/-- The functor `TateAB.bSheaf f`. -/
abbrev bFun : ReaderTateA.Ab k ⥤ ReaderTateB.Sh (ReaderTateA.Xo f).left :=
  (ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo f) ⋙ (TateASlice.sheafEquiv f).functor ⋙
    SmallBig.res (ReaderTateA.Xo f).left ⋙ (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse

instance : PreservesFiniteLimits (bFun f) := by
  have : PreservesFiniteLimits ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo f)) :=
    SliceShriek.preservesFiniteLimits_overPullback (ReaderTateA.Xo f) (ReaderTateA.J k) AddCommGrpCat.{u + 1}
  have : PreservesFiniteLimits ((TateASlice.sheafEquiv f).functor ⋙ SmallBig.res (ReaderTateA.Xo f).left ⋙
      (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse) := by
    have : PreservesFiniteLimits (SmallBig.res (ReaderTateA.Xo f).left ⋙
        (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse) := comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits _ _

instance : (bFun f).Additive := by
  have : ((ReaderTateA.J k).overPullback AddCommGrpCat.{u + 1} (ReaderTateA.Xo f)).Additive := ⟨rfl⟩
  have : (TateASlice.sheafEquiv f).functor.Additive := ⟨rfl⟩
  have : (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.Additive := ⟨rfl⟩
  infer_instance

instance : (bFun f).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reader A's `μ_{ℓⁿ}`, carried to reader B's site of `X`, is reader B's `μ_{ℓⁿ}`.** -/
def muIso (ℓ n : ℕ) : TateAB.bSheaf f (ReaderTateA.mu k ℓ n) ≅ ReaderTateB.mu (ReaderTateA.Xo f).left (ℓ ^ n) :=
  PreservesKernel.iso (bFun f) (ReaderTateA.kum k ℓ n) ≪≫
    kernel.mapIso _ _ (gmIso f) (gmIso f) (by
      show (bFun f).map ((ℓ ^ n) • 𝟙 (ReaderTateA.Gm k)) ≫ (gmIso f).hom = (gmIso f).hom ≫ ((ℓ ^ n) • 𝟙 _)
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
        Category.comp_id])

end

end TateAGm
