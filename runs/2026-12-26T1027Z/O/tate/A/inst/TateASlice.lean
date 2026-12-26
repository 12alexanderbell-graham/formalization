import Closure.TateAH
import Closure.ExtTransport

/-!
# Blind reader A's cohomology of `X` is cohomology on the big étale site of `X` (run 2026-12-26T1027Z)

Piece (a1) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface), composed with (a2): for
`f : X ⟶ Spec k`, the slice of reader A's big étale site of `Spec k` at `(X, f)` is equivalent, as a site, to
the big étale site of `X` (`Over.iteratedSliceEquiv`, a dense subsite by Mathlib), so

`ReaderTateA.HH k F n (Xo f) ≃+ Sheaf.H (Φ (F.over (Xo f))) n`

with `Φ` the induced equivalence of sheaf categories onto `Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u+1}`
(`TateASlice.hhBig`; `SheafHTransport.hEquiv` of run 2026-12-23T1227Z for the transport of `Sheaf.H`).
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

namespace TateASlice

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)

/-- The equivalence of sites: the slice of reader A's site at `(X, f)` and the big étale site of `X`. -/
abbrev sliceEquiv : Over (ReaderTateA.Xo f) ≌ Over (ReaderTateA.Xo f).left := (ReaderTateA.Xo f).iteratedSliceEquiv

/-- The big étale site of `X` (written over `(Xo f).left`, which is `X`, so that Mathlib's dense-subsite instance for
iterated slices applies). -/
abbrev JX : GrothendieckTopology (Over (ReaderTateA.Xo f).left) := Scheme.etaleTopology.over (ReaderTateA.Xo f).left

instance : HasExt.{u + 2} (Sheaf (JX f) AddCommGrpCat.{u + 1}) := HasExt.standard _

instance : (sliceEquiv f).inverse.IsDenseSubsite (JX f) ((ReaderTateA.J k).over (ReaderTateA.Xo f)) :=
  inferInstanceAs ((ReaderTateA.Xo f).iteratedSliceEquiv.inverse.IsDenseSubsite
    (Scheme.etaleTopology.over _) ((Scheme.etaleTopology.over _).over _))

/-- The equivalence of sheaf categories induced by `sliceEquiv`. -/
abbrev sheafEquiv : Sheaf ((ReaderTateA.J k).over (ReaderTateA.Xo f)) AddCommGrpCat.{u + 1} ≌
    Sheaf (JX f) AddCommGrpCat.{u + 1} :=
  (sliceEquiv f).sheafCongr _ _ _

/-- **Reader A's `Hⁿ(X, F)` is `Sheaf.H` on the big étale site of `X`** of the transported restriction of `F`. -/
def hhBig (F : ReaderTateA.Ab k) (n : ℕ) :
    ReaderTateA.HH k F n (ReaderTateA.Xo f) ≃+
      Sheaf.H.{u + 2} ((sheafEquiv f).functor.obj (F.over (ReaderTateA.Xo f))) n :=
  (TateAH.hhEquiv k F n (ReaderTateA.Xo f)).trans
    (SheafHTransport.hEquiv _ _ (sliceEquiv f) Over.mkIdTerminal (F.over (ReaderTateA.Xo f)) n)

end

end TateASlice
