import Readings.TateA
import Closure.SliceFreeUlift

/-!
# Blind reader A's cohomology is the cohomology of the slice (run 2026-12-26T1027Z)

Piece (a2) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`, instantiated at reader A's objects (O176
TateDivisorsSurface): reader A defines `Hⁿ(U, F) := Extⁿ(ℤ[h_U]^sh, F)` on the big étale site of `Spec k`
(`ReaderTateA.HH`); by `SliceShriek.extZEquiv` this is Mathlib's `Sheaf.H` of the restriction `F.over U` to the
slice site `(J k).over U`.
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

namespace TateAH

noncomputable section

variable (k : Type u) [Field k]

instance (V U : ReaderTateA.Site k) : HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{u + 1} := by
  have := AB4OfSize_shrink.{u, u + 1} AddCommGrpCat.{u + 1}
  infer_instance

/-- `Ext` on the slice site, in the universe reader A uses on the big site. -/
instance (U : ReaderTateA.Site k) : HasExt.{u + 2} (Sheaf ((ReaderTateA.J k).over U) AddCommGrpCat.{u + 1}) :=
  HasExt.standard _

/-- **Reader A's `Hⁿ(U, F)` is the cohomology of the slice `(J k).over U`.** -/
def hhEquiv (F : ReaderTateA.Ab k) (n : ℕ) (U : ReaderTateA.Site k) :
    ReaderTateA.HH k F n U ≃+ Sheaf.H.{u + 2} (F.over U) n :=
  SliceShriek.extZEquiv.{u + 2, u + 1} (ReaderTateA.J k) U F n

end

end TateAH
