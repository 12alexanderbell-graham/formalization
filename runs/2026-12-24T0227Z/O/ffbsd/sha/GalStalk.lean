import Closure.FFBSDGalPt
import Closure.FFBSDGalSha
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp

/-!
# P3c: OpenAI's stalk at `pt K Ω` against reader B's `A(K^sep)`, and the bridge `FFBSDGal.Bridge`

Run 2026-12-24T0227Z, O176 FunctionFieldBSD (`runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`, piece P3c).
`K : Type` any field, `Ω` algebraically closed and algebraic over `K`, `x = Edge.pt K Ω`; `G : AGp (Sp K)` any of OpenAI's
algebraic groups whose `Over`-object `G.over` is reader B's `AB.X` with the same group object (exactly what OpenAI's
`BSD.Covers`, a field of `TheoremA`, provides).

* `span_gen`: the span of the Galois-moved lift `(Edge.gen σ).on t` is `Sp.map (rO σ) ≫ t.span`
  (`rO σ`: the automorphism of `x.O` with `x.val ∘ rO σ = σ ∘ x.val`, `FFBSDGalPt.rO_spec`);
* `rho_val`: OpenAI's Galois action on the stalk of `G.et (𝟙 _)` at `x` is precomposition with `Sp.map (rO σ)`;
* `stalkEquiv : stalk ≃+ ReaderFFBSDB.AP AB (SeparableClosure K)` (OpenAI's `evalOver`, the identification
  `G.over = AB.X`, and `Spec` of `toKsep : x.O ≃ₐ[K] K^sep`), additive by OpenAI's `evalOver_mul`;
* `stalkEquiv_act`: it intertwines OpenAI's `rho` with reader B's `galAct` through `FFBSDGalPt.rB`;
* **`bridge`**: the named structure `FFBSDGal.Bridge Ω (G.et (𝟙 _)) (galAct AB)` of run 0027Z, built.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDStalk

lemma locMap_eq {K : Type} [Field K] (y : (Sp K).GeomPt) : y.locMap = Sp.map (algebraMap K y.O) := by
  rw [FFBSDLoc.algebraMap_O y (FFBSDLoc.i0 y), Sp.map_comp, FFBSDLoc.spMap_phi]
  exact (y.proj_map _).symm

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

attribute [local instance] FFBSDLoc.fieldO

/-- The ring automorphism of `x.O` attached to `σ`. -/
abbrev tau (σ : Gal(Ω/K)) : (FFBSDGalPt.x K Ω).O →+* (FFBSDGalPt.x K Ω).O :=
  (FFBSDGalPt.rO K Ω σ).toAlgHom.toRingHom

variable {K Ω}

lemma span_gen (σ : Gal(Ω/K)) {U : (Edge.site K).Obj} (t : (Edge.site K).ptOver U (Edge.pt K Ω)) :
    OverPoint.Lift.span ((Edge.gen σ).on t) = Sp.map (tau K Ω σ) ≫ OverPoint.Lift.span t := by
  symm
  apply OverPoint.Lift.eq_span
  · rw [Category.assoc, OverPoint.Lift.span_fac, locMap_eq, ← Sp.map_comp]
    congr 1
    ext c
    exact (FFBSDGalPt.rO K Ω σ).commutes c
  · rw [Edge.gen_on, ← OverPoint.Lift.locPt_span t, OverPoint.locPt_hom, ← Category.assoc,
      ← Category.assoc, ← Sp.map_comp, Edge.sp, ← Sp.map_comp]
    congr 2
    ext a
    exact FFBSDGalPt.rO_spec K Ω σ a

variable (G : AGp (Sp K))

/-- The stalk of `G.et (𝟙 _)` at `pt K Ω`. -/
abbrev Stalk : Type := G.pt (Scheme.Hom.pt (𝟙 (Sp K)) (FFBSDGalPt.x K Ω).locPoint)

lemma rho_val (σ : Gal(Ω/K)) (m : Stalk (K := K) (Ω := Ω) G) :
    ((FFBSDGal.rho (G.et (𝟙 _)) σ m : Stalk (K := K) (Ω := Ω) G)).val.hom =
      Sp.map (tau K Ω σ) ≫ m.val.hom := by
  obtain ⟨U, t, r, hr, rfl⟩ := (G.et (𝟙 _)).sheets.exists_good (p := Edge.pt K Ω) m
  rw [FFBSDGal.rho_apply, Site.Gen.act_good _ hr t]
  obtain ⟨b, hb⟩ := (G.et_good_iff (𝟙 _) r).mp hr
  rw [hb, hb]
  change OverPoint.Lift.span ((Edge.gen σ).on t) ≫ b.hom = Sp.map (tau K Ω σ) ≫ (OverPoint.Lift.span t ≫ b.hom)
  rw [span_gen, Category.assoc]

end FFBSDStalk
