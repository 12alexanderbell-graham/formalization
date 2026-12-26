import Closure.TateAPullB
import Closure.TateAGmSec

/-!
# `GmEq`: the comparison `alpha γ` at `𝔾_m` is reader B's `gmMap` (run 2026-12-26T1427Z)

Piece (a6) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A): one of the two
equations `TateAPullB.phi_pull` and `psi_pull` rest on. By the adjunction `pull h ⊣ push h` and the sheafification
adjunction it becomes a statement about presheaves of units (`TateAGmSec.toSheafify_gmIso_inv` at both ends), and
there it is **`units_q`**: reader A's units presheaf along the projections `V ×_Y Y' ⟶ V` is reader B's `unitsMap`.
**`gmEq`** proves `TateAPullB.GmEq g g' γ` for every morphism `γ` of reader A's site, so **`phi_pull`** and
**`psi_pull`** here need only the unit equation `TateAPullB.UnitEq`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAGmEq

noncomputable section

variable {k : Type u} [Field k] {Y Y' : Scheme.{u}} (g : Y ⟶ ReaderTateA.SpecK k) (g' : Y' ⟶ ReaderTateA.SpecK k)
variable (γ : ReaderTateA.Xo g' ⟶ ReaderTateA.Xo g)

/-- **Reader A's units along the projections are reader B's `unitsMap`.** -/
theorem units_q (V : ReaderTateB.Et (ReaderTateA.Xo g).left) (x) :
    (ReaderTateA.GmPre k).map ((TateAAlpha.q γ).app V).op x = (ReaderTateB.unitsMap γ.left).app (op V) x := by
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  rfl

/-- `gmIso` after reader A's sheafified units is reader B's `toSheafify` (`toSheafify_gmIso_inv`, inverted). -/
lemma whisker_gmIso_hom :
    Functor.whiskerLeft (TateAAlpha.Φ g).op (toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)) ≫
        (TateAGm.gmIso g).hom.hom =
      toSheafify (ReaderTateB.J (ReaderTateA.Xo g).left) (ReaderTateB.unitsPresheaf (ReaderTateA.Xo g).left) := by
  rw [← TateAGmSec.toSheafify_gmIso_inv, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id]
  exact Category.comp_id _

/-- **`GmEq`: the comparison `alpha γ` at `𝔾_m` is reader B's `gmMap γ.left`.** -/
theorem gmEq : TateAPullB.GmEq g g' γ := by
  apply ((ReaderTateB.adj γ.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  erw [TateAAlpha.homEquiv_alpha]
  rw [ReaderTateB.gmMap, Equiv.apply_symm_apply, ← Iso.eq_inv_comp]
  refine ((sheafificationAdjunction _ _).homEquiv _ _).injective ?_
  erw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  refine NatTrans.ext (funext fun V => ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, sheafificationAdjunction_unit_app]
  have a1 := NatTrans.congr_app (TateAGmSec.toSheafify_gmIso_inv g) V
  have a2 := NatTrans.congr_app (whisker_gmIso_hom g') ((ReaderTateB.siteMap γ.left).op.obj V)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at a1 a2
  erw [Functor.map_comp, Functor.map_comp]
  simp only [NatTrans.comp_app]
  erw [← Category.assoc, a1]
  have b : ((TateAAlpha.beta γ).app (ReaderTateA.Gm k)).hom.app V =
      (ReaderTateA.Gm k).obj.map ((TateAAlpha.q γ).app (unop V)).op := rfl
  have c := (toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)).naturality ((TateAAlpha.q γ).app (unop V)).op
  have d : ((sheafToPresheaf _ _).map ((TateAAlpha.beta γ).app (ReaderTateA.Gm k) ≫
      (ReaderTateB.push γ.left).map (TateAGm.gmIso g').hom)).app V =
      (ReaderTateA.Gm k).obj.map ((TateAAlpha.q γ).app (unop V)).op ≫
        (TateAGm.gmIso g').hom.hom.app ((ReaderTateB.siteMap γ.left).op.obj V) := rfl
  rw [d]
  symm
  calc _ = ((toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)).app ((TateAAlpha.Φ g).op.obj V) ≫
          (sheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)).map ((TateAAlpha.q γ).app (unop V)).op) ≫
          (TateAGm.gmIso g').hom.hom.app ((ReaderTateB.siteMap γ.left).op.obj V) := (Category.assoc _ _ _).symm
    _ = ((ReaderTateA.GmPre k).map ((TateAAlpha.q γ).app (unop V)).op ≫
          (toSheafify (ReaderTateA.J k) (ReaderTateA.GmPre k)).app
            ((TateAAlpha.Φ g').op.obj ((ReaderTateB.siteMap γ.left).op.obj V))) ≫
          (TateAGm.gmIso g').hom.hom.app ((ReaderTateB.siteMap γ.left).op.obj V) :=
        congrArg (fun z => z ≫ (TateAGm.gmIso g').hom.hom.app ((ReaderTateB.siteMap γ.left).op.obj V)) c.symm
    _ = (ReaderTateA.GmPre k).map ((TateAAlpha.q γ).app (unop V)).op ≫
          (toSheafify (ReaderTateB.J (ReaderTateA.Xo g').left)
            (ReaderTateB.unitsPresheaf (ReaderTateA.Xo g').left)).app ((ReaderTateB.siteMap γ.left).op.obj V) := by
        rw [Category.assoc, a2]
    _ = _ := by
        congr 1

/-- **Reader A's `pull γ` on `Pic` is reader B's `pullH γ.left (gmMap γ.left)`**, given only the unit equation. -/
theorem phi_pull (hc : TateAPullB.UnitEq g g' γ)
    (x : ReaderTateA.HH k (ReaderTateA.Gm k) 1 (ReaderTateA.Xo g)) :
    TateANatB.phi g' (ReaderTateA.pull γ (ReaderTateA.Gm k) 1 x) =
      ReaderTateB.pullH γ.left (ReaderTateB.gmMap γ.left) 1 (TateANatB.phi g x) :=
  TateAPullB.phi_pull g g' γ hc (gmEq g g' γ) x

/-- **Reader A's `pull γ` on `H²(·, μ_{ℓⁿ})` is reader B's `pullH γ.left (muMap γ.left (ℓ ^ n))`**, given only the
unit equation. -/
theorem psi_pull (hc : TateAPullB.UnitEq g g' γ) (ℓ n : ℕ)
    (x : ReaderTateA.HH k (ReaderTateA.mu k ℓ n) 2 (ReaderTateA.Xo g)) :
    TateANatB.psi g' ℓ n (ReaderTateA.pull γ (ReaderTateA.mu k ℓ n) 2 x) =
      ReaderTateB.pullH γ.left (ReaderTateB.muMap γ.left (ℓ ^ n)) 2 (TateANatB.psi g ℓ n x) :=
  TateAPullB.psi_pull g g' γ hc (gmEq g g' γ) ℓ n x

end

end TateAGmEq

#print axioms TateAGmEq.units_q
#print axioms TateAGmEq.whisker_gmIso_hom
#print axioms TateAGmEq.gmEq
#print axioms TateAGmEq.phi_pull
#print axioms TateAGmEq.psi_pull
