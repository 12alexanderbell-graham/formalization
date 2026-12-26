import Closure.TateASmall
import Readings.TateB

/-!
# Blind reader A's cohomology of `X` is blind reader B's cohomology of `X` (run 2026-12-26T1027Z)

Pieces (a1)-(a3) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` carried to reader B's site (O176 TateDivisorsSurface):
reader B computes `Hⁿ` as `Sheaf.H.{u+1}` on `ReaderTateB.Et X = ULiftHom.{u+1} X.Etale`. For `f : X ⟶ Spec k` and an
abelian sheaf `F` on reader A's big étale site,

`ReaderTateA.HH k F n (Xo f) ≃+ ReaderTateB.Hn X (bSheaf f F) n`

with `bSheaf f F` the sheaf on reader B's site obtained from `F` by restriction to the slice at `(X, f)`, the
iterated-slice equivalence, restriction to the small étale site and reader B's universe-lifted site.

* `chgUnivAdd`: Mathlib's `Ext.chgUniv` (change of the `Ext` universe) is additive;
* **`hhB`**: the composite.
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe w w' u

namespace TateAB

noncomputable section

/-- **Mathlib's change of `Ext` universe is additive.** -/
def chgUnivAdd {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasExt.{w'} C] {X Y : C} {n : ℕ} :
    Ext.{w} X Y n ≃+ Ext.{w'} X Y n where
  toEquiv := Ext.chgUniv.{w'}
  map_add' a b := by
    letI := HasDerivedCategory.standard C
    apply Ext.homEquiv.injective
    change (Ext.chgUniv.{w'} (a + b)).hom = (Ext.chgUniv.{w'} a + Ext.chgUniv.{w'} b).hom
    rw [Ext.add_hom, Ext.hom, Ext.hom, Ext.hom, Ext.homEquiv_chgUniv, Ext.homEquiv_chgUniv,
      Ext.homEquiv_chgUniv]
    exact Ext.add_hom a b

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)

/-- The sheaf on reader B's site of `X` that reader A's cohomology of `X` computes. -/
abbrev bSheaf (F : ReaderTateA.Ab k) : ReaderTateB.Sh (ReaderTateA.Xo f).left :=
  (SheafHTransport.congrU (ReaderTateA.Xo f).left).inverse.obj (TateASmall.smallSheaf f F)

/-- **Reader A's `Hⁿ(X, F)` is reader B's `Hⁿ(X, bSheaf f F)`.** -/
def hhB (F : ReaderTateA.Ab k) (n : ℕ) :
    ReaderTateA.HH k F n (ReaderTateA.Xo f) ≃+ ReaderTateB.Hn (ReaderTateA.Xo f).left (bSheaf f F) n :=
  (TateASmall.hhSmall f F n).trans <|
    (ExtTransport.postIso ((SheafHTransport.congrU (ReaderTateA.Xo f).left).counitIso.app
      (TateASmall.smallSheaf f F)).symm n).trans <|
    chgUnivAdd.{u + 2, u + 1}.trans
      (SheafHTransport.hEquivU (ReaderTateA.Xo f).left (bSheaf f F) n).symm

end

end TateAB
