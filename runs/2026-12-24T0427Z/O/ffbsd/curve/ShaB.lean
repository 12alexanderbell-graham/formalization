import Closure.FFBSDLocBridge
import Closure.FFBSDLanding
import Closure.FFBSDCurveLocal
import Closure.FFBSDGalSha
import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer

/-!
# O176 FunctionFieldBSD: reader B's Ш claim from OpenAI's frozen `TheoremA`, at universe 0

Run 2026-12-24T0427Z. Composes run 0027Z's `readerB_sha_finite_of_bridge`, run 0227Z's `FFBSDStalk.bridge` (P3) and
`FFBSDLocal.H1_cls1` (P4, general part) with this run's P4 pieces:

* `place_zero`: for reader B's cocycle `f`, locally trivial at `x` (reader B's own `LocallyTrivial`, any embedding
  `σ x`), OpenAI's restriction `Base.resH1` at the corresponding place of `FFBSDCurve.base D` kills its class. Route:
  `FFBSDCurve.psi` (reader B's `K_x` into OpenAI's `v.K`), `FFBSDLand.lift` (`K_x^sep` into OpenAI's local stalk ring
  `O = y.O`), an `ι : Ω → Ω'` chosen so that OpenAI's restriction map `J ι` IS `ψ' ∘ σ x` (`IsAlgClosed.lift`),
  `FFBSDLand.exists_conj`, `FFBSDLand.coboundary_of_locallyTrivial`, `FFBSDLStalk.land`;
* **`reading_ffbsd_sha_B`**: reader B's `Finite (Sha D A σ)` for every `D : CurveData.{0}`, abelian variety `A` and
  family of embeddings `σ`, from `TheoremA.functionBSD` (OpenAI's frozen theorem: `coverage` and `bsd … |>.sha`).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
open OAI.AlgebraicGeometry.FunctionFieldBSD

noncomputable section

namespace FFBSDShaB

attribute [local instance] FFBSDLoc.fieldO FFBSDLStalk.algKO

variable {D : ReaderFFBSDB.CurveData.{0}}

set_option maxHeartbeats 1600000 in
/-- **The local landing at one place.** -/
theorem place_zero (G : AGp (Sp D.K)) (AB : ReaderFFBSDB.AbelianVariety D.K) (he : G.over = AB.X)
    (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp)
    (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x) (x : D.Place)
    (f : ReaderFFBSDB.GK D → ReaderFFBSDB.AP AB (ReaderFFBSDB.Ksep D))
    (hf : FFBSDGal.IsCocycle' (fun g => ReaderFFBSDB.galAct AB g) f)
    (hlt : ReaderFFBSDB.LocallyTrivial D AB σ x f) :
    (G.etPull (Sp.map (FFBSDCurve.vOf D x).loc) (Category.comp_id _)).H 1
      ((FFBSDStalk.bridge (Ω := AlgebraicClosure D.K) G AB he hg).cls f hf) = 0 := by
  -- the local field and its algebraic closure
  let L := (FFBSDCurve.vOf D x).K
  letI : Algebra D.K L := (FFBSDCurve.vOf D x).loc.toAlgebra
  let Ω' := AlgebraicClosure L
  let y := Edge.pt L Ω'
  let O := y.O
  -- reader B's local field into `O`
  letI : Algebra (D.Kv x) L := (FFBSDCurve.psi x).toAlgebra
  letI : Algebra (D.Kv x) O := ((algebraMap L O).comp (FFBSDCurve.psi x)).toAlgebra
  haveI : IsScalarTower (D.Kv x) L O := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsSepClosed O := (FFBSDLoc.isSepClosure_O y).sep_closed
  haveI : IsScalarTower D.K (D.Kv x) O := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap L O (algebraMap D.K L c) = algebraMap L O (FFBSDCurve.psi x (algebraMap D.K (D.Kv x) c))
    rw [FFBSDCurve.psi_algebraMap]; rfl)
  let ψ0 : ReaderFFBSDB.Lx D x →ₐ[D.Kv x] O := FFBSDLand.lift (D.Kv x) O (ReaderFFBSDB.Lx D x)
  let ψ' : ReaderFFBSDB.Lx D x →ₐ[D.K] O := ψ0.restrictScalars D.K
  obtain ⟨m', hm'⟩ := FFBSDLand.coboundary_of_locallyTrivial D AB σ x f ψ' hlt
  -- the embedding `ι : Ω → Ω'` making OpenAI's restriction map `J ι` equal to `ψ' ∘ σ x`
  let Ω := AlgebraicClosure D.K
  let xO := (Edge.pt D.K Ω).O
  let e0 : xO →+* Ω' :=
    y.val.comp ((ψ'.comp (σ x)).toRingHom.comp (FFBSDGalPt.toKsep D.K Ω).toAlgHom.toRingHom)
  letI : Algebra xO Ω := (Edge.pt D.K Ω).val.toAlgebra
  letI : Algebra xO Ω' := e0.toAlgebra
  haveI : IsScalarTower D.K xO Ω := IsScalarTower.of_algebraMap_eq (fun c =>
    ((FFBSDGalPt.valK D.K Ω).commutes c).symm)
  haveI : Algebra.IsAlgebraic xO Ω := Algebra.IsAlgebraic.tower_top (K := D.K) xO
  have hyK : ∀ c : D.K, y.val (algebraMap D.K O c) = algebraMap D.K Ω' c := fun c => by
    rw [IsScalarTower.algebraMap_apply D.K L Ω']
    exact (FFBSDGalPt.valK L Ω').commutes (algebraMap D.K L c)
  haveI : IsScalarTower D.K xO Ω' := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap D.K Ω' c = y.val (ψ' (σ x (FFBSDGalPt.toKsep D.K Ω (algebraMap D.K xO c))))
    rw [AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes, hyK])
  let iota0 : Ω →ₐ[xO] Ω' := IsAlgClosed.lift
  let iota : Ω →ₐ[D.K] Ω' := iota0.restrictScalars D.K
  have hJ : FFBSDLStalk.J (L := L) iota = ψ'.comp (σ x) := by
    ext z
    apply y.val.injective
    rw [FFBSDLStalk.val_J]
    change iota0 ((Edge.pt D.K Ω).val ((FFBSDGalPt.toKsep D.K Ω).symm z)) = _
    have h1 := iota0.commutes ((FFBSDGalPt.toKsep D.K Ω).symm z)
    change iota0 ((Edge.pt D.K Ω).val ((FFBSDGalPt.toKsep D.K Ω).symm z)) =
      e0 ((FFBSDGalPt.toKsep D.K Ω).symm z) at h1
    rw [h1]
    change y.val (ψ' (σ x (FFBSDGalPt.toKsep D.K Ω ((FFBSDGalPt.toKsep D.K Ω).symm z)))) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine FFBSDLStalk.land (k := D.K) (L := L) (Ω := Ω) (Ω' := Ω') iota G AB he hg
    (Sp.map (FFBSDCurve.vOf D x).loc)
    (congrArg Sp.map (RingHom.algebraMap_toAlgebra (FFBSDCurve.vOf D x).loc).symm) f hf m' (fun τ => ?_)
  -- the restriction of OpenAI's local automorphism to reader B's `K_x^sep`
  obtain ⟨h, hh⟩ := FFBSDLand.exists_conj (Kx := D.Kv x) (F := L) (O' := O) (Lx := ReaderFFBSDB.Lx D x)
    (FFBSDGalPt.rO L Ω' τ)
  rw [FFBSDLand.ptMap_congr AB hJ]
  refine hm' ((FFBSDGalPt.rO L Ω' τ).restrictScalars D.K) h _ (fun z => hh z) (fun s => ?_)
  -- `ψ' ∘ σ x ∘ g = τ_O ∘ ψ' ∘ σ x` for `g = rB (dec ι τ)`
  have key : FFBSDLStalk.J (L := L) iota (FFBSDGalPt.rB D.K Ω (FFBSDDec.dec iota τ) s) =
      FFBSDGalPt.rO L Ω' τ (FFBSDLStalk.J (L := L) iota s) := by
    apply y.val.injective
    rw [FFBSDLStalk.val_J, FFBSDGalPt.rB_spec, FFBSDDec.dec_spec, FFBSDGalPt.rO_spec, FFBSDLStalk.val_J]
  rw [hJ] at key
  exact key

/-- **Reader B's Ш claim, at universe 0, from OpenAI's frozen `TheoremA`.** -/
theorem reading_ffbsd_sha_B :
    ∀ (D : ReaderFFBSDB.CurveData.{0}) (A : ReaderFFBSDB.AbelianVariety D.K)
      (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x), Finite (ReaderFFBSDB.Sha D A σ) := by
  intro D AB σ
  have := TheoremA.functionBSD
  have := AB.proper
  have := AB.geomInt
  obtain ⟨G, hG, he, hg⟩ := TheoremA.coverage (k := D.K) AB.X
  let S : AddSubgroup ((G.et (𝟙 (Sp D.K))).H 1) := (FFBSDCurve.base D).shaKer G
  have hS : Finite S := (TheoremA.bsd (FFBSDCurve.base D) G hG).sha
  refine FFBSDGal.readerB_sha_finite_of_bridge D AB σ (Ω := AlgebraicClosure D.K) (G.et (𝟙 _))
    (FFBSDStalk.bridge G AB he hg) S ?_
  intro f hf hlt
  refine (Base.mem_shaKer (FFBSDCurve.base D) G _).mpr fun v => ?_
  have h := place_zero G AB he hg σ (FFBSDCurve.places D v) f hf (hlt _)
  rw [show FFBSDCurve.vOf D (FFBSDCurve.places D v) = v from rfl] at h
  exact h

end FFBSDShaB
