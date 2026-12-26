import Closure.TateASlice
import Closure.SmallBig

/-!
# Blind reader A's cohomology of `X` is cohomology on the small étale site of `X` (run 2026-12-26T1027Z)

Pieces (a1), (a2), (a3) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` composed (O176 TateDivisorsSurface): for
`f : X ⟶ Spec k` and an abelian sheaf `F` on reader A's big étale site of `Spec k`,

`ReaderTateA.HH k F n (Xo f) ≃+ Sheaf.H (res (Φ (F.over (Xo f)))) n`

where `Φ` is the equivalence from the slice at `(X, f)` to the big étale site of `X` (`TateASlice.sheafEquiv`) and
`res` the restriction to Mathlib's small étale site `X.smallEtaleTopology` (`SmallBig.res`).
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

namespace TateASmall

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ ReaderTateA.SpecK k)

instance : HasExt.{u + 2} (Sheaf (ReaderTateA.Xo f).left.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  HasExt.standard _

/-- The sheaf on the small étale site of `X` that reader A's cohomology of `X` computes. -/
abbrev smallSheaf (F : ReaderTateA.Ab k) : Sheaf (ReaderTateA.Xo f).left.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (SmallBig.res (ReaderTateA.Xo f).left).obj ((TateASlice.sheafEquiv f).functor.obj (F.over (ReaderTateA.Xo f)))

/-- **Reader A's `Hⁿ(X, F)` is `Sheaf.H` on the small étale site of `X`.** -/
def hhSmall (F : ReaderTateA.Ab k) (n : ℕ) :
    ReaderTateA.HH k F n (ReaderTateA.Xo f) ≃+ Sheaf.H.{u + 2} (smallSheaf f F) n :=
  (TateASlice.hhBig f F n).trans (SmallBig.hSmallBig _ n)

end

end TateASmall
