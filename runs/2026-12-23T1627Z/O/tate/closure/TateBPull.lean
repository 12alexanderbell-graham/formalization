import OAI.ArithmeticGeometry.FunctionField.EtaleCohomology
import Readings.TateB
import Closure.ExtTransport

/-!
# O176 TateDivisorsSurface, reader B: OpenAI's inverse image IS reader B's pullback (run 2026-12-23T1627Z)

Piece (c)(i) of the closure plan (`STATE.md` step 1, run 2026-12-23T1427Z). At universe 0.

OpenAI's frozen comparator quantifies over `T : Kummer P ℓ`, whose field `invImage f : InverseImage f` gives a functor
`star : EtSh Y ⥤ EtSh X` with an adjunction `star ⊣ (baseChange f).sheafPushforwardContinuous` (Mathlib's small étale
site). Reader B (`runs/2026-12-23T0627Z/O/tate/B/reading.lean`) pulls back with `ReaderTateB.pull g`, Mathlib's
`sheafPullback` along `siteMap g = down ⋙ baseChange g ⋙ up` on its universe-lifted site.

Proved here (Lean facts, standard axioms):
* `pushIso`: reader B's pushforward, carried to Mathlib's site by `congrU` (run 2026-12-23T1227Z's `ExtTransport`),
  IS OpenAI's pushforward (componentwise the identity: the two base changes agree definitionally);
* `starIso p : p.star ≅ pullB g` for EVERY `p : InverseImage g`: OpenAI's `star` is pinned up to a canonical
  isomorphism by its adjunction, and it is reader B's `pull g` carried to Mathlib's site;
* `homEquiv_starIso`: under this isomorphism the two adjunctions have the same transposes, so any datum OpenAI pins by
  `adj.homEquiv` (`InverseImage.onSections`, hence `Kummer.canonical`) is computed by reader B's adjunction.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open OAI.ArithmeticGeometry.FunctionField

namespace TateBPull

noncomputable section

variable {Y Z : Scheme.{0}} (g : Y ⟶ Z)

/-- Reader B's pushforward `g_*`, carried to Mathlib's small étale sites. -/
abbrev pushB : EtSh Y ⥤ EtSh Z :=
  (SheafHTransport.congrU Y).inverse ⋙ ReaderTateB.push g ⋙ (SheafHTransport.congrU Z).functor

/-- Reader B's pullback `g^*`, carried to Mathlib's small étale sites. -/
abbrev pullB : EtSh Z ⥤ EtSh Y :=
  (SheafHTransport.congrU Z).inverse ⋙ ReaderTateB.pull g ⋙ (SheafHTransport.congrU Y).functor

/-- The carried adjunction `pullB g ⊣ pushB g`. -/
def adjB : pullB g ⊣ pushB g :=
  ((SheafHTransport.congrU Z).symm.toAdjunction.comp (ReaderTateB.adj g)).comp
    (SheafHTransport.congrU Y).toAdjunction

section Cont

variable [(baseChange g).IsContinuous Z.smallEtaleTopology Y.smallEtaleTopology]

/-- **The two pushforwards agree**: reader B's, carried, is OpenAI's `(baseChange g).sheafPushforwardContinuous`. -/
def pushIso :
    pushB g ≅ (baseChange g).sheafPushforwardContinuous AddCommGrpCat.{1}
      Z.smallEtaleTopology Y.smallEtaleTopology :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Reader B's carried adjunction, with OpenAI's pushforward as right adjoint. -/
def adjT :
    pullB g ⊣ (baseChange g).sheafPushforwardContinuous AddCommGrpCat.{1}
      Z.smallEtaleTopology Y.smallEtaleTopology :=
  (adjB g).ofNatIsoRight (pushIso g)

/-- `adjT` has the transposes of `adjB` (the pushforward iso is componentwise the identity). -/
lemma adjT_homEquiv {A : EtSh Z} {B : EtSh Y} (a : (pullB g).obj A ⟶ B) :
    (adjT g).homEquiv A B a = (adjB g).homEquiv A B a ≫ (pushIso g).hom.app B := by
  simp only [adjT, Adjunction.homEquiv_ofNatIsoRight_apply]

end Cont

/-- **OpenAI's inverse image is reader B's pullback**: for every `p : InverseImage g`, `p.star ≅ pullB g`
(uniqueness of left adjoints). -/
def starIso {g : Y ⟶ Z} (p : InverseImage g) : p.star ≅ pullB g :=
  haveI := p.continuous
  p.adj.leftAdjointUniq (adjT g)

/-- Transposes agree: OpenAI's `adj.homEquiv` of `starIso ≫ a` is reader B's (carried) transpose of `a`. -/
lemma homEquiv_starIso {g : Y ⟶ Z} (p : InverseImage g) {A : EtSh Z} {B : EtSh Y}
    (a : (pullB g).obj A ⟶ B) :
    haveI := p.continuous
    p.adj.homEquiv A B ((starIso p).hom.app A ≫ a) = (adjT g).homEquiv A B a := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    starIso, Adjunction.unit_leftAdjointUniq_hom_app]

/-- The inverse form: OpenAI's transpose of any `b : p.star.obj A ⟶ B` is reader B's transpose of
`(starIso p).inv.app A ≫ b`. -/
lemma homEquiv_star {g : Y ⟶ Z} (p : InverseImage g) {A : EtSh Z} {B : EtSh Y}
    (b : p.star.obj A ⟶ B) :
    haveI := p.continuous
    p.adj.homEquiv A B b = (adjT g).homEquiv A B ((starIso p).inv.app A ≫ b) := by
  rw [← homEquiv_starIso, Iso.hom_inv_id_app_assoc]


end

end TateBPull
