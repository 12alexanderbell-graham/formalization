import Closure.TateAPull
import Closure.TateAAlpha

/-!
# Reader A's pullback on `Pic` and on the levels `H²(·, μ_{ℓⁿ})` is reader B's, given two equations
(run 2026-12-26T1427Z)

Piece (a6) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface, blind reader A). For a morphism
`γ : Xo g' ⟶ Xo g` of reader A's site, with `TateAAlpha.alpha γ` as the comparison of transported sheaves:

* **`hhB_pull_beta`**: `TateAPull.hhB_pull` with `alpha γ`, its unit equation stated through `beta γ`;
* **`mu_compat`**: the comparison at `μ_{ℓⁿ}` is reader B's `muMap`, as soon as the one at `𝔾_m` is reader B's
  `gmMap` (`hgm`);
* **`phi_pull`**: reader A's `pull γ` on `Pic` is reader B's `pullH γ.left (gmMap γ.left)` (the map of `picBar`);
* **`psi_pull`**: reader A's `pull γ` on `H²(·, μ_{ℓⁿ})` is reader B's `pullH γ.left (muMap γ.left (ℓ ^ n))`
  (the map of `galLevel`).

Both rest on exactly two equations of morphisms of sheaves on reader B's site of `Y'`: the unit equation `hc` (maps
out of `ℤ_{Y'}`) and `hgm` (maps out of `γ.left^* 𝔾_m`). Proving them is the rest of a6.
-/

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency false

namespace TateAPullB

noncomputable section

variable {k : Type u} [Field k] {Y Y' : Scheme.{u}} (g : Y ⟶ ReaderTateA.SpecK k) (g' : Y' ⟶ ReaderTateA.SpecK k)
variable (γ : ReaderTateA.Xo g' ⟶ ReaderTateA.Xo g)

/-- The unit equation of `TateAPull.hhB_pull` for `alpha γ`, through `beta γ`. -/
abbrev UnitEq : Prop :=
  ReaderTateB.constMap γ.left ≫ ((ReaderTateB.adj γ.left).homEquiv _ _).symm
      (TateAPull.unitB g ≫ (TateAAlpha.beta γ).app ((ReaderTateA.zFun k).obj (ReaderTateA.Xo g))) =
    TateAPull.unitB g' ≫ (TateAGm.bFun g').map ((ReaderTateA.zFun k).map γ)

/-- The comparison at `𝔾_m` is reader B's `gmMap`. -/
abbrev GmEq : Prop :=
  (ReaderTateB.pull γ.left).map (TateAGm.gmIso g).hom ≫ ReaderTateB.gmMap γ.left =
    (TateAAlpha.alpha γ).app (ReaderTateA.Gm k) ≫ (TateAGm.gmIso g').hom

/-- **Reader A's pullback is reader B's `pullH` along `alpha γ`**, given the unit equation. -/
theorem hhB_pull_beta (hc : UnitEq g g' γ) (F : ReaderTateA.Ab k) (n : ℕ)
    (x : ReaderTateA.HH k F n (ReaderTateA.Xo g)) :
    TateAB.hhB g' F n (ReaderTateA.pull γ F n x) =
      ReaderTateB.pullH γ.left ((TateAAlpha.alpha γ).app F) n (TateAB.hhB g F n x) := by
  refine TateAPull.hhB_pull g g' γ (TateAAlpha.alpha γ) ?_ F n x
  rw [TateAAlpha.alpha_app, ← Adjunction.homEquiv_naturality_left_symm]
  exact hc

/-- **The comparison at `μ_{ℓⁿ}` is reader B's `muMap`**, given the one at `𝔾_m`. -/
theorem mu_compat (hgm : GmEq g g' γ) (ℓ n : ℕ) :
    (ReaderTateB.pull γ.left).map (TateAGm.muIso g ℓ n).hom ≫ ReaderTateB.muMap γ.left (ℓ ^ n) =
      (TateAAlpha.alpha γ).app (ReaderTateA.mu k ℓ n) ≫ (TateAGm.muIso g' ℓ n).hom := by
  refine (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (ReaderTateB.Gm (ReaderTateA.Xo g').left)))).1 ?_
  rw [Category.assoc, ReaderTateB.muMap_ι, ← Category.assoc, ← Functor.map_comp, TateANatB.muIso_hom_ι,
    Functor.map_comp, Category.assoc, hgm, Category.assoc, TateANatB.muIso_hom_ι, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact ((TateAAlpha.alpha γ).naturality (kernel.ι (ReaderTateA.kum k ℓ n)))

/-- **Reader A's `pull γ` on `Pic` is reader B's `pullH γ.left (gmMap γ.left)`.** -/
theorem phi_pull (hc : UnitEq g g' γ) (hgm : GmEq g g' γ)
    (x : ReaderTateA.HH k (ReaderTateA.Gm k) 1 (ReaderTateA.Xo g)) :
    TateANatB.phi g' (ReaderTateA.pull γ (ReaderTateA.Gm k) 1 x) =
      ReaderTateB.pullH γ.left (ReaderTateB.gmMap γ.left) 1 (TateANatB.phi g x) := by
  have key := ReaderTateB.pullH_natural γ.left ((TateAAlpha.alpha γ).app (ReaderTateA.Gm k))
    (ReaderTateB.gmMap γ.left) (TateAGm.gmIso g).hom (TateAGm.gmIso g').hom hgm 1 (TateAB.hhB g _ 1 x)
  simp only [Sheaf.H.map, Ext.postcomp, AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply] at key
  simp only [TateANatB.phi, AddEquiv.trans_apply, ExtTransport.postIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [hhB_pull_beta g g' γ hc]
  exact key.symm

/-- **Reader A's `pull γ` on `H²(·, μ_{ℓⁿ})` is reader B's `pullH γ.left (muMap γ.left (ℓ ^ n))`.** -/
theorem psi_pull (hc : UnitEq g g' γ) (hgm : GmEq g g' γ) (ℓ n : ℕ)
    (x : ReaderTateA.HH k (ReaderTateA.mu k ℓ n) 2 (ReaderTateA.Xo g)) :
    TateANatB.psi g' ℓ n (ReaderTateA.pull γ (ReaderTateA.mu k ℓ n) 2 x) =
      ReaderTateB.pullH γ.left (ReaderTateB.muMap γ.left (ℓ ^ n)) 2 (TateANatB.psi g ℓ n x) := by
  have key := ReaderTateB.pullH_natural γ.left ((TateAAlpha.alpha γ).app (ReaderTateA.mu k ℓ n))
    (ReaderTateB.muMap γ.left (ℓ ^ n)) (TateAGm.muIso g ℓ n).hom (TateAGm.muIso g' ℓ n).hom
    (mu_compat g g' γ hgm ℓ n) 2 (TateAB.hhB g _ 2 x)
  simp only [Sheaf.H.map, Ext.postcomp, AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply] at key
  simp only [TateANatB.psi, AddEquiv.trans_apply, ExtTransport.postIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [hhB_pull_beta g g' γ hc]
  exact key.symm

end

end TateAPullB

#print axioms TateAPullB.hhB_pull_beta
#print axioms TateAPullB.mu_compat
#print axioms TateAPullB.phi_pull
#print axioms TateAPullB.psi_pull
