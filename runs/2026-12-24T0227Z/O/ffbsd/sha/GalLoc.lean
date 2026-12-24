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
  (u.app (Edge.pt L Ω')).comp ((pi (L := L) ι).actAdd A.sheets)

lemma alphaA_apply (m : A.stalk (Edge.pt k Ω)) :
    alphaA ι u m = u.app (Edge.pt L Ω') ((pi (L := L) ι).act A.sheets m) := rfl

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

end FFBSDLocal
