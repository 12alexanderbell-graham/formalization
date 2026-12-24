import Closure.FFBSDGalArrow
import Closure.FFBSDGalExt

/-!
# Restriction of Galois classes along `Spec L → Spec k` in OpenAI's étale cohomology

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, piece P4's main step (`../ROUTE.md`). General tool, OpenAI's sites,
any characteristic: `k → L` fields, `Ω`, `Ω'` algebraic closures, `ι : Ω →ₐ[k] Ω'`, `dec ι` the decomposition map,
`A` on `Spec k`, `A'` on `Spec L`, and any sheaf map `u` from the pullback of `A` to `A'` (OpenAI's restriction
`Base.resH1` is `(A.etPull _ _).H 1`, an `Arrow.ofHom` of this form).

* `arrow_ext_y`: arrows into a sheaf on `Spec L` agree once they agree at `pt L Ω'`;
* `alphaA u`: the stalk map at the base points (`u` at `pt L Ω'` after OpenAI's `pi ι`), equivariant along `dec`;
* `resC u c`: the restricted cocycle `τ ↦ alphaA (c (dec τ))`;
* **`H1_cls1`**: `(Arrow.ofHom base u).H 1 (cls1 c) = cls1 (resC u c)`: restriction of the class of a cocycle is the
  class of its restriction (OpenAI's `ShortExact.conn_arrow` for the map of extension sequences built with
  `FFBSDArrow.arrow`);
* **`H1_cls1_eq_zero`**: so the restricted class vanishes when the restricted cocycle is a coboundary.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
open FFBSDArrow

noncomputable section

namespace FFBSDLocal

universe w

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω'] (ι : Ω →ₐ[k] Ω')

/-- **Arrows into a sheaf on `Spec L` agree once they agree at `pt L Ω'`.** -/
theorem arrow_ext_y {T : Site} {M : AbSh.{1, w} T} {M' : AbSh.{1, w} (Edge.site L)} (u1 u2 : M.Arrow M')
    (hb : u1.base = u2.base) (hy : HEq (u1.app (Edge.pt L Ω')) (u2.app (Edge.pt L Ω'))) : u1 = u2 := by
  rcases u1 with ⟨b1, a1, m1⟩
  rcases u2 with ⟨b2, a2, m2⟩
  dsimp only at hb
  subst hb
  have hy' : a1 (Edge.pt L Ω') = a2 (Edge.pt L Ω') := eq_of_heq hy
  refine AbSh.Arrow.ext rfl fun p => heq_of_eq ?_
  ext x
  obtain ⟨x0, rfl⟩ := ((Edge.all_iso (Edge.path Ω' p)).act_bijective (b1.pullSheets M.sheets)).surjective x
  rw [← Site.Gen.act_map (Edge.path Ω' p) m1, ← Site.Gen.act_map (Edge.path Ω' p) m2, hy']

variable {A : AbSh.{1, w} (Edge.site k)} {A' : AbSh.{1, w} (Edge.site L)}
  (u : ((base k L).pullAb A).Hom A')

/-- The stalk map at the base points. -/
def alphaA : A.stalk (Edge.pt k Ω) →+ A'.stalk (Edge.pt L Ω') :=
  (u.app (Edge.pt L Ω')).comp ((FFBSDArrow.pi (L := L) ι).actAdd A.sheets)

lemma alphaA_apply (m : A.stalk (Edge.pt k Ω)) :
    alphaA ι u m = u.app (Edge.pt L Ω') ((FFBSDArrow.pi (L := L) ι).act A.sheets m) := rfl

theorem alphaA_equivariant (τ : Gal(Ω'/L)) (m : A.stalk (Edge.pt k Ω)) :
    alphaA ι u ((Edge.gen (FFBSDDec.dec ι τ)).act A.sheets m) = (Edge.gen τ).act A'.sheets (alphaA ι u m) := by
  rw [alphaA_apply, alphaA_apply, ← act_pull ι A τ m]
  exact (Site.Gen.act_map (Edge.gen τ) u.map _).symm

/-- **The restricted cocycle** `τ ↦ alphaA (c (dec τ))`. -/
def resC (c : FFBSDGal.Cocycle A Ω) : FFBSDGal.Cocycle A' Ω' where
  f τ := alphaA ι u (c.f (FFBSDDec.dec ι τ))
  lc := (c.lc.comp_continuous (FFBSDDec.dec_continuous ι)).comp _
  cond τ₁ τ₂ := by
    change alphaA ι u (c.f (FFBSDDec.dec ι (τ₁ * τ₂))) =
      alphaA ι u (c.f (FFBSDDec.dec ι τ₁)) + FFBSDGal.rho A' τ₁ (alphaA ι u (c.f (FFBSDDec.dec ι τ₂)))
    rw [map_mul, c.cond, map_add, FFBSDGal.rho_apply, FFBSDGal.rho_apply, alphaA_equivariant]

section cls

variable (c : FFBSDGal.Cocycle A Ω)

/-- The global extension sheaf of `c`. -/
abbrev E1 := FFBSDGal.E (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c) (FFBSDGal.phi2_lc c c)

/-- The local extension sheaf of the restricted cocycle. -/
abbrev E2 := FFBSDGal.E (FFBSDGal.phi2 (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_cocycles _ _)
  (FFBSDGal.phi2_lc _ _)

/-- `(m, n) ↦ (alphaA m, n)`. -/
def alphaE : (E1 c).stalk (Edge.pt k Ω) →+ (E2 ι u c).stalk (Edge.pt L Ω') :=
  AddMonoidHom.prodMap (alphaA ι u) (AddMonoidHom.id (ULift.{w} ℤ × ULift.{w} ℤ))

theorem alphaE_equivariant (τ : Gal(Ω'/L)) (x : (E1 c).stalk (Edge.pt k Ω)) :
    alphaE ι u c ((Edge.gen (FFBSDDec.dec ι τ)).act (E1 c).sheets x) =
      (Edge.gen τ).act (E2 ι u c).sheets (alphaE ι u c x) := by
  have h1 := FFBSDGal.realizeSh_act (Ω := Ω) (FFBSDGal.actE (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c))
    (FFBSDGal.actE_lc _ _ (FFBSDGal.phi2_lc c c)) (FFBSDDec.dec ι τ) x
  have h2 := FFBSDGal.realizeSh_act (Ω := Ω')
    (FFBSDGal.actE (FFBSDGal.phi2 (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_cocycles _ _))
    (FFBSDGal.actE_lc _ _ (FFBSDGal.phi2_lc _ _)) τ (alphaE ι u c x)
  refine (congrArg (alphaE ι u c) h1).trans (Eq.trans ?_ h2.symm)
  refine Prod.ext ?_ rfl
  change alphaA ι u (FFBSDGal.rho A _ x.1 + (x.2.1.down • c.f _ + x.2.2.down • c.f _)) =
    FFBSDGal.rho A' τ (alphaA ι u x.1) + (x.2.1.down • alphaA ι u (c.f (FFBSDDec.dec ι τ)) +
      x.2.2.down • alphaA ι u (c.f (FFBSDDec.dec ι τ)))
  rw [map_add, FFBSDGal.rho_apply, FFBSDGal.rho_apply, alphaA_equivariant, map_add, map_zsmul, map_zsmul]

/-- The arrow of extension sheaves. -/
def bArr : (E1 c).Arrow (E2 ι u c) := arrow ι (E1 c) (E2 ι u c) (alphaE ι u c) (alphaE_equivariant ι u c)

/-- The identity of `N` between the two constant sheaves' stalks. -/
def idC : (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).stalk (Edge.pt k Ω) →+
    (FFBSDGal.C (k := L) Ω' (ULift.{w} ℤ × ULift.{w} ℤ)).stalk (Edge.pt L Ω') where
  toFun n := n
  map_zero' := rfl
  map_add' _ _ := rfl

lemma hC (τ : Gal(Ω'/L)) (n : (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).stalk (Edge.pt k Ω)) :
    idC (k := k) (L := L) (Ω := Ω) (Ω' := Ω')
        ((Edge.gen (FFBSDDec.dec ι τ)).act (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).sheets n) =
      (Edge.gen τ).act (FFBSDGal.C (k := L) Ω' (ULift.{w} ℤ × ULift.{w} ℤ)).sheets (idC n) :=
  (FFBSDGal.C_fixed Ω n _).trans (FFBSDGal.C_fixed Ω' n τ).symm

variable (k L) in
/-- The arrow of the constant sheaves. -/
def cArr : (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).Arrow
    (FFBSDGal.C (k := L) Ω' (ULift.{w} ℤ × ULift.{w} ℤ)) :=
  arrow ι _ _ idC (hC ι)

theorem hf : (FFBSDGal.iE _ (FFBSDGal.phi2_cocycles (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_lc _ _)).arrow.comp
      (AbSh.Arrow.ofHom (base k L) u) =
    (bArr ι u c).comp (FFBSDGal.iE _ (FFBSDGal.phi2_cocycles c c) (FFBSDGal.phi2_lc c c)).arrow := by
  apply arrow_ext_y (Ω' := Ω')
  · show (base k L).comp (Geom.id _) = (Geom.id _).comp (base k L)
    rw [Geom.comp_id, Geom.id_comp]
  · refine heq_of_eq (AddMonoidHom.ext fun x => ?_)
    obtain ⟨m, rfl⟩ := (piEquiv ι A).surjective x
    change (FFBSDGal.iE (FFBSDGal.phi2 (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_cocycles _ _)
        (FFBSDGal.phi2_lc _ _)).app (Edge.pt L Ω') (u.app (Edge.pt L Ω') ((FFBSDArrow.pi ι).act A.sheets m)) =
      (bArr ι u c).app (Edge.pt L Ω') ((FFBSDGal.iE (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c)
        (FFBSDGal.phi2_lc c c)).app ((base k L).pt (Edge.pt L Ω')) ((FFBSDArrow.pi ι).act A.sheets m))
    have h1 := DFunLike.congr_fun (FFBSDGal.iE_app (FFBSDGal.phi2 (resC ι u c) (resC ι u c))
      (FFBSDGal.phi2_cocycles _ _) (FFBSDGal.phi2_lc _ _)) (alphaA ι u m)
    have h2 := (Site.Gen.act_map (FFBSDArrow.pi ι) (FFBSDGal.iE (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c)
        (FFBSDGal.phi2_lc c c)).map m).symm.trans
      (congrArg ((FFBSDArrow.pi (L := L) ι).act (E1 c).sheets) (DFunLike.congr_fun (FFBSDGal.iE_app (FFBSDGal.phi2 c c)
        (FFBSDGal.phi2_cocycles c c) (FFBSDGal.phi2_lc c c)) m))
    rw [← alphaA_apply] 
    refine h1.trans (Eq.trans ?_ (congrArg ((bArr ι u c).app (Edge.pt L Ω')) h2).symm)
    rw [bArr, arrow_app]
    rfl

theorem hg : (FFBSDGal.pE _ (FFBSDGal.phi2_cocycles (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_lc _ _)).arrow.comp
      (bArr ι u c) =
    (cArr k L ι).comp (FFBSDGal.pE _ (FFBSDGal.phi2_cocycles c c) (FFBSDGal.phi2_lc c c)).arrow := by
  apply arrow_ext_y (Ω' := Ω')
  · show (base k L).comp (Geom.id _) = (Geom.id _).comp (base k L)
    rw [Geom.comp_id, Geom.id_comp]
  · refine heq_of_eq (AddMonoidHom.ext fun x => ?_)
    obtain ⟨e, rfl⟩ := (piEquiv ι (E1 c)).surjective x
    change (FFBSDGal.pE (FFBSDGal.phi2 (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_cocycles _ _)
        (FFBSDGal.phi2_lc _ _)).app (Edge.pt L Ω') ((bArr ι u c).app (Edge.pt L Ω') ((FFBSDArrow.pi ι).act (E1 c).sheets e)) =
      (cArr k L ι).app (Edge.pt L Ω') ((FFBSDGal.pE (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c)
        (FFBSDGal.phi2_lc c c)).app ((base k L).pt (Edge.pt L Ω')) ((FFBSDArrow.pi ι).act (E1 c).sheets e))
    have h2 := (Site.Gen.act_map (FFBSDArrow.pi ι) (FFBSDGal.pE (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c)
        (FFBSDGal.phi2_lc c c)).map e).symm.trans
      (congrArg ((FFBSDArrow.pi (L := L) ι).act (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).sheets)
        (DFunLike.congr_fun (FFBSDGal.pE_app (FFBSDGal.phi2 c c) (FFBSDGal.phi2_cocycles c c)
          (FFBSDGal.phi2_lc c c)) e))
    refine Eq.trans ?_ (congrArg ((cArr k L ι).app (Edge.pt L Ω')) h2).symm
    rw [cArr, arrow_app, bArr, arrow_app]
    exact DFunLike.congr_fun (FFBSDGal.pE_app (FFBSDGal.phi2 (resC ι u c) (resC ι u c))
      (FFBSDGal.phi2_cocycles _ _) (FFBSDGal.phi2_lc _ _)) _

/-- **Restriction of the class of a cocycle is the class of the restricted cocycle.** -/
theorem H1_cls1 :
    (AbSh.Arrow.ofHom (base k L) u).H 1 (FFBSDGal.cls1 c) = FFBSDGal.cls1 (resC ι u c) := by
  have key := AbSh.ShortExact.conn_arrow (FFBSDGal.shortExact _ (FFBSDGal.phi2_cocycles c c) (FFBSDGal.phi2_lc c c))
    (FFBSDGal.shortExact _ (FFBSDGal.phi2_cocycles (resC ι u c) (resC ι u c)) (FFBSDGal.phi2_lc _ _))
    (AbSh.Arrow.ofHom (base k L) u) (bArr ι u c) (cArr k L ι) (hf ι u c) (hg ι u c) (i := 0) (j := 1) rfl
    ((FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ)).hZero (FFBSDGal.secN Ω (ULift.up 1, 0)))
  unfold FFBSDGal.cls1 FFBSDGal.cls
  rw [← key, AbSh.Arrow.H_hZero]
  congr 2
  apply Edge.Gen.sections_ext (Ω := Ω')
  rw [FFBSDGal.secN_app]
  change (cArr k L ι).app (Edge.pt L Ω')
    (FFBSDGal.secN Ω (ULift.up 1, 0) ((base k L).pt (Edge.pt L Ω')) ()) = _
  rw [← Site.Gen.act_map (FFBSDArrow.pi ι) (FFBSDGal.secN Ω (ULift.up 1, 0)).map ()]
  exact (arrow_app ι (FFBSDGal.C (k := k) Ω (ULift.{w} ℤ × ULift.{w} ℤ))
    (FFBSDGal.C (k := L) Ω' (ULift.{w} ℤ × ULift.{w} ℤ)) idC (hC ι)
    (FFBSDGal.secN Ω (ULift.up 1, 0) (Edge.pt k Ω) ())).trans (FFBSDGal.secN_app Ω _)

/-- **The restricted class vanishes when the restricted cocycle is a coboundary.** -/
theorem H1_cls1_eq_zero (h : ∃ m, ∀ τ, (resC ι u c).f τ = m - FFBSDGal.rho (Ω := Ω') A' τ m) :
    (AbSh.Arrow.ofHom (base k L) u).H 1 (FFBSDGal.cls1 c) = 0 := by
  rw [H1_cls1 ι u c]
  exact (FFBSDGal.cls1_eq_zero_iff _).mpr h

end cls

end FFBSDLocal
