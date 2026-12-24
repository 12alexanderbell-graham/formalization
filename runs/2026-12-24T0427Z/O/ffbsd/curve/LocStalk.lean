import Closure.FFBSDGalLoc
import Closure.FFBSDGalStalk

/-!
# P4-ii: OpenAI's restriction of stalks along `Spec L → Spec k`, as a ring map of strict localizations

Run 2026-12-24T0427Z, O176 FunctionFieldBSD. General tools (any `AGp G` over any field `k`, any field extension `L/k`):

* `act_val`: ANY generization `g` acts on the stalks of `G.et s` by precomposition with `Spec g.onO` (run 0227Z's
  `rho_val` was the case of `Edge.gen σ` on `G.et (𝟙 _)`);
* `alphaA_val`: OpenAI's restriction map at the base points (`FFBSDLocal.alphaA ι u` for `u` the pullback of OpenAI's
  `etPull`, which is `Base.resH1`) is precomposition with `Spec jO`, `jO = mapO ∘ (pi ι).onO : x.O → y.O`;
* `val_jO`: `y.val ∘ jO = ι ∘ x.val`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDLStalk

/-- **Any generization acts on `G.et s` by precomposition with `Spec` of its ring map.** -/
lemma act_val {X S : Scheme.{0}} [IsLocallyNoetherian S] (G : AGp S) (s : X ⟶ S) {x y : X.GeomPt}
    (g : (EtSite X).Gen x y) (m : G.pt (s.pt x.locPoint)) :
    (AGp.pt.val (g.act (G.et s).sheets m : G.pt (s.pt y.locPoint))).hom = Sp.map g.onO ≫ (AGp.pt.val m).hom := by
  obtain ⟨U, t, r, hr, rfl⟩ := (G.et s).sheets.exists_good (p := x) m
  rw [Site.Gen.act_good _ hr t]
  obtain ⟨b, hb⟩ := (G.et_good_iff s r).mp hr
  rw [hb, hb]
  change OverPoint.Lift.span (g.on t) ≫ b.hom = Sp.map g.onO ≫ (OverPoint.Lift.span t ≫ b.hom)
  rw [← Site.Gen.onLoc_span, Site.Gen.onLoc, Category.assoc]

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω'] (ι : Ω →ₐ[k] Ω')

/-- The ring map of strict localizations behind OpenAI's restriction at the base points. -/
def jO : (Edge.pt k Ω).O →+* (Edge.pt L Ω').O :=
  ((Edge.pt L Ω').mapO (FFBSDArrow.f k L)).comp (FFBSDArrow.pi (L := L) ι).onO

theorem val_jO (a : (Edge.pt k Ω).O) : (Edge.pt L Ω').val (jO ι a) = ι ((Edge.pt k Ω).val a) := by
  rw [jO, RingHom.comp_apply, OverPoint.val_mapO, FFBSDArrow.pi, Site.Gen.ofField_onO]
  rfl

variable (G : AGp (Sp k))

/-- OpenAI's `etPull` along `Spec L → Spec k`, as a sheaf map from the pullback (as in `Base.resH1`). -/
abbrev uPull : ((FFBSDArrow.base k L).pullAb (G.et (𝟙 _))).Hom (G.et (FFBSDArrow.f k L)) :=
  (G.etPull (FFBSDArrow.f k L) (Category.comp_id _)).hom

theorem ofHom_uPull : AbSh.Arrow.ofHom (FFBSDArrow.base k L) (uPull (k := k) (L := L) G) =
    G.etPull (FFBSDArrow.f k L) (Category.comp_id _) := rfl

/-- **OpenAI's restriction at the base points is precomposition with `Spec jO`.** -/
theorem alphaA_val (m : G.pt (Scheme.Hom.pt (𝟙 (Sp k)) (Edge.pt k Ω).locPoint)) :
    (AGp.pt.val (FFBSDLocal.alphaA ι (uPull (k := k) (L := L) G) m :
      G.pt ((FFBSDArrow.f k L).pt (Edge.pt L Ω').locPoint))).hom =
      Sp.map (jO ι) ≫ (AGp.pt.val m).hom := by
  rw [FFBSDLocal.alphaA_apply]
  change (AGp.pt.val (G.map _ _ ((FFBSDArrow.pi (L := L) ι).act (G.et (𝟙 _)).sheets m))).hom = _
  rw [AGp.val_map]
  change Sp.map _ ≫ (AGp.pt.val ((FFBSDArrow.pi (L := L) ι).act (G.et (𝟙 _)).sheets m)).hom = _
  rw [act_val, ← Category.assoc, ← Sp.map_comp]
  rfl

end FFBSDLStalk
