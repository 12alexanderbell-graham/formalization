import Readings.TateB
import Closure.ConstGen

/-!
# O176 TateDivisorsSurface, reader B: its constant comparison, at EVERY universe (run 2026-12-26T0227Z)

Run 2026-12-23T1627Z's `TateBConst` (universe 0) with `Scheme.{0}`, `AddCommGrpCat.{1}`, `ULift.{1}` replaced by
`Scheme.{u}`, `AddCommGrpCat.{u + 1}`, `ULift.{u + 1}`; proofs unchanged. Original text follows.


Mathlib and reader B only (no outside import).

OpenAI's `InverseImage.canonical` pins the constant iso `star (ℤ_Y) ≅ ℤ_X` by: its transpose sends the generator over
`U` to the generator over the base change of `U`. Reader B's `constMap g : ℤ_Y → g^* ℤ_Z` (`ReaderTateB.constMap`) has
the inverse `rB g` (the inverse built in reader B's proof of `isIso_constMap`). Proved here: `rB_canonical`, the same
normalization for reader B, on its own site: the transpose of `rB g` along reader B's adjunction sends the generator
over `V` to the generator over `siteMap g V`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace UnivTateBConst

noncomputable section

variable {Y Z : Scheme.{u}} (g : Y ⟶ Z)

/-- The coefficient group `ℤ` of reader B's constant sheaves. -/
abbrev M : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)

/-- The section of `g_* ℤ_Y` over the terminal object of `Z` that defines `rB`: the generator `1` of `ℤ_Y` restricted
to `siteMap g (top Z)`. -/
def mZ : M ⟶ ((sheafSections (ReaderTateB.J Z) AddCommGrpCat.{u + 1}).obj (op (ReaderTateB.topObj Z))).obj
    ((ReaderTateB.push g).obj (ReaderTateB.ZZ Y)) :=
  (((constantSheafAdj (ReaderTateB.J Y) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Y)).homEquiv _ _
      (𝟙 (ReaderTateB.ZZ Y)) : M ⟶ (ReaderTateB.ZZ Y).obj.obj (op (ReaderTateB.topObj Y))) ≫
    (ReaderTateB.ZZ Y).obj.map
      ((ReaderTateB.isTerminalTop Y).from ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z))).op :
    M ⟶ (ReaderTateB.ZZ Y).obj.obj (op ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z))))

/-- The inverse of reader B's `constMap g` (the `r` of reader B's `isIso_constMap`, with its section named `mZ`). -/
def rB : (ReaderTateB.pull g).obj (ReaderTateB.ZZ Z) ⟶ ReaderTateB.ZZ Y :=
  ((ReaderTateB.adj g).homEquiv _ _).symm
    (((constantSheafAdj (ReaderTateB.J Z) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Z)).homEquiv _ _).symm
      (mZ g))

/-- **Reader B's constant comparison is normalized as OpenAI's `InverseImage.canonical` requires**: the transpose of
`rB g` sends the generator over `V` to the generator over `siteMap g V`. -/
theorem rB_canonical (V : ReaderTateB.Et Z) :
    (toSheafify (ReaderTateB.J Z) ((Functor.const _).obj M)).app (op V) ≫
        ((ReaderTateB.adj g).homEquiv _ _ (rB g)).hom.app (op V) =
      (toSheafify (ReaderTateB.J Y) ((Functor.const _).obj M)).app (op ((ReaderTateB.siteMap g).obj V)) := by
  have e1 : (ReaderTateB.adj g).homEquiv _ _ (rB g) =
      ((constantSheafAdj (ReaderTateB.J Z) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Z)).homEquiv _ _).symm
        (mZ g) :=
    Equiv.apply_symm_apply _ _
  have e2 := ConstGen.homEquiv_generator (ReaderTateB.J Y) (ReaderTateB.isTerminalTop Y) M
    (ReaderTateB.ZZ Y) (𝟙 _)
  have e3 := ConstGen.generator_homEquiv_symm (ReaderTateB.J Z) (ReaderTateB.isTerminalTop Z) M
    ((ReaderTateB.push g).obj (ReaderTateB.ZZ Y)) (mZ g) (op V)
  have e4 : ((ReaderTateB.isTerminalTop Y).from ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z))).op ≫
      ((ReaderTateB.siteMap g).map ((ReaderTateB.isTerminalTop Z).from V)).op =
      ((ReaderTateB.isTerminalTop Y).from ((ReaderTateB.siteMap g).obj V)).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op ((ReaderTateB.isTerminalTop Y).hom_ext _ _)
  have e5 := ConstGen.generator_map (ReaderTateB.J Y) M
    ((ReaderTateB.isTerminalTop Y).from ((ReaderTateB.siteMap g).obj V)).op
  rw [e1]
  refine e3.trans ?_
  have e6 : mZ g = (toSheafify (ReaderTateB.J Y) ((Functor.const _).obj M)).app (op (ReaderTateB.topObj Y)) ≫
      (ReaderTateB.ZZ Y).obj.map
        ((ReaderTateB.isTerminalTop Y).from ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z))).op :=
    congrArg (· ≫ _) (e2.trans (Category.comp_id _))
  rw [e6]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ e5)
  exact congrArg (_ ≫ ·) (((ReaderTateB.ZZ Y).obj.map_comp _ _).symm.trans (congrArg _ e4))

/-- `rB g` is a left inverse of reader B's `constMap g` (the first half of reader B's `isIso_constMap`, verbatim up to
the names). -/
theorem constMap_rB : ReaderTateB.constMap g ≫ rB g = 𝟙 _ := by
  let aZ := constantSheafAdj (ReaderTateB.J Z) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Z)
  let aY := constantSheafAdj (ReaderTateB.J Y) AddCommGrpCat.{u + 1} (ReaderTateB.isTerminalTop Y)
  let ht : IsTerminal ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z)) :=
    (ReaderTateB.isTerminalTop Z).isTerminalObj (ReaderTateB.siteMap g)
  let a : ReaderTateB.topObj Y ⟶ (ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z) := ht.from _
  let b : (ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z) ⟶ ReaderTateB.topObj Y :=
    (ReaderTateB.isTerminalTop Y).from _
  have ab : a ≫ b = 𝟙 _ := (ReaderTateB.isTerminalTop Y).hom_ext _ _
  let u := aY.homEquiv _ _ (𝟙 (ReaderTateB.ZZ Y))
  let r := rB g
  let s := aZ.homEquiv _ _ ((ReaderTateB.adj g).unit.app (ReaderTateB.ZZ Z))
  have hc : aY.homEquiv _ _ (ReaderTateB.constMap g) =
      s ≫ ((ReaderTateB.pull g).obj (ReaderTateB.ZZ Z)).obj.map a.op := by
    have hc' : ReaderTateB.constMap g = (aY.homEquiv _ _).symm
        (s ≫ ((ReaderTateB.pull g).obj (ReaderTateB.ZZ Z)).obj.map a.op) := rfl
    rw [hc', Equiv.apply_symm_apply]
  have hr : aZ.homEquiv _ _ ((ReaderTateB.adj g).homEquiv _ _ r) = u ≫ (ReaderTateB.ZZ Y).obj.map b.op :=
    (congrArg (aZ.homEquiv _ _) (Equiv.apply_symm_apply ((ReaderTateB.adj g).homEquiv _ _) _)).trans
      (Equiv.apply_symm_apply (aZ.homEquiv _ _) (mZ g))
  have hs : s ≫ r.hom.app (op ((ReaderTateB.siteMap g).obj (ReaderTateB.topObj Z))) =
      u ≫ (ReaderTateB.ZZ Y).obj.map b.op := by
    rw [← hr]
    exact (aZ.homEquiv_naturality_right _ _).symm.trans
      (congrArg _ ((ReaderTateB.adj g).homEquiv_unit _ _ r).symm)
  apply (aY.homEquiv _ _).injective
  refine (aY.homEquiv_naturality_right _ _).trans ?_
  rw [hc]
  change (s ≫ ((ReaderTateB.pull g).obj (ReaderTateB.ZZ Z)).obj.map a.op) ≫
    r.hom.app (op (ReaderTateB.topObj Y)) = u
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (s ≫ ·) (r.hom.naturality a.op)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ReaderTateB.ZZ Y).obj.map a.op) hs).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  rw [← Functor.map_comp, ← op_comp, ab, op_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Hence `rB g` is the inverse of `constMap g`. -/
theorem inv_constMap :
    haveI := ReaderTateB.isIso_constMap g
    inv (ReaderTateB.constMap g) = rB g :=
  haveI := ReaderTateB.isIso_constMap g
  IsIso.inv_eq_of_hom_inv_id (constMap_rB g)

end

end UnivTateBConst
