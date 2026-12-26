import Closure.TateANatB
import Closure.PullNat

/-!
# Reader A's pullback is reader B's `pullH`, given one natural transformation and one equation of unit maps
(run 2026-12-26T1427Z)

Piece (a6) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A), first step:
for a morphism `γ : Xo g' ⟶ Xo g` of reader A's site (`γ.left : Y' ⟶ Y`), a natural transformation
`α : bFun g ⋙ pull γ.left ⟶ bFun g'` (reader B's sheaf pullback along `γ.left` of the transported sheaf, to the
transported sheaf), and the one equation `hc` between maps out of reader B's constant sheaf `ℤ_{Y'}`,

`hhB g' F n (pull γ F n x) = pullH γ.left (α.app F) n (hhB g F n x)`   (**`hhB_pull`**)

for every sheaf `F` of reader A, every degree `n` and every class `x`. Proved from the general `PullNat.pull_nat`
and `TateANatB.hhB_comp`; no computation with reader A's or reader B's objects. Still open for a6: `α` itself and
`hc` (the sections of the unit maps), and `α` at `𝔾_m`, `μ_{ℓⁿ}` against reader B's `gmMap`, `muMap`.
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAPull

noncomputable section

variable {k : Type u} [Field k] {Y Y' : Scheme.{u}} (g : Y ⟶ ReaderTateA.SpecK k) (g' : Y' ⟶ ReaderTateA.SpecK k)

/-- The unit map of reader A's transport at `Xo g`: `ℤ_Y ⟶ bFun g (ℤ[h_{Xo g}])`. -/
abbrev unitB : ReaderTateB.ZZ (ReaderTateA.Xo g).left ⟶
    (TateAGm.bFun g).obj ((ReaderTateA.zFun k).obj (ReaderTateA.Xo g)) :=
  PullNat.unitMap (TateAGm.bFun g) (fun {F n} x => TateAB.hhB g F n x)

/-- **Reader A's pullback is reader B's `pullH`** along `γ.left`, for every sheaf, degree and class, given `α` and
the unit equation `hc`. -/
theorem hhB_pull (γ : ReaderTateA.Xo g' ⟶ ReaderTateA.Xo g)
    (α : TateAGm.bFun g ⋙ ReaderTateB.pull γ.left ⟶ TateAGm.bFun g')
    (hc : ReaderTateB.constMap γ.left ≫ (ReaderTateB.pull γ.left).map (unitB g) ≫
        α.app ((ReaderTateA.zFun k).obj (ReaderTateA.Xo g)) =
      unitB g' ≫ (TateAGm.bFun g').map ((ReaderTateA.zFun k).map γ))
    (F : ReaderTateA.Ab k) (n : ℕ) (x : ReaderTateA.HH k F n (ReaderTateA.Xo g)) :
    TateAB.hhB g' F n (ReaderTateA.pull γ F n x) =
      ReaderTateB.pullH γ.left (α.app F) n (TateAB.hhB g F n x) :=
  PullNat.pull_nat (TateAGm.bFun g) (TateAGm.bFun g') (ReaderTateB.pull γ.left) α
    ((ReaderTateA.zFun k).map γ) (ReaderTateB.constMap γ.left)
    (fun {F n} x => TateAB.hhB g F n x) (fun x e h => TateANatB.hhB_comp g x e h)
    (fun {F n} x => TateAB.hhB g' F n x) (fun x e h => TateANatB.hhB_comp g' x e h) hc x

end

end TateAPull

#print axioms TateAPull.hhB_pull
