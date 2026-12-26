import Readings.TateB
import Closure.FFUnivSpecULift
import Closure.FFUnivBaseULift
import Closure.FFUnivPullbackULift
import Closure.UnivAlgClosureLower

/-!
# O176 TateDivisorsSurface, reader B: `X_K̄` along the universe lift (run 2026-12-26T0227Z)

Piece 2 of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` ("Status after run 0027Z"). For the data
`UnivReaderLower.reader_lower` produces (`c : k₀ ≃+* k`, `f₀ : X₀ ⟶ Spec k₀`, `eX : L X₀ ≅ X` with
`L f₀ = eX.hom ≫ f ≫ (specLiftIso c).hom`) and any algebraic closure `K` of `k`:

* **`xbarIso`**: reader B's `Xbar f K ≅ L (Xbar f₀ k₀̄)` (`k₀̄ = AlgebraicClosure k₀`), from
  `FFUniv.preservesLimit_cospan` (the lift preserves pullbacks over an affine base), `pullback.map` of the cospan
  isomorphism `(eX⁻¹, specLiftIso (acK c K), specLiftIso c)` and `UnivSpecNat.specLiftIso_naturality`;
* `xbarIso_fst`: it is compatible with the first projections (reader B's cycle classes pull back along `fst`);
* **`xbarIso_conj`**: it intertwines reader B's Galois action `conj σ` with `conj (autLow c K σ)`.
-/

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

/-! ## Naturality of `specLiftIso` (copied verbatim from run 2026-12-25T0427Z's `Closure.FFUnivSpecNat`, whose
module imports reader A's abelian varieties and is not in this line's build; renamed into `UnivSpecNat`) -/

namespace UnivSpecNat

universe w v

open FFUniv CartesianMonoidalCategory

theorem specComp_naturality {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R =
      specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
  have hn : liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec =
      (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
        (LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) :=
    identityToΓSpec.naturality (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ))
  have hr : (globalIso.{w, v} R).hom ≫
      LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op =
      CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom := by
    ext r
    apply ULift.ext
    exact (congrArg (fun f => f.hom r.down) (Spec_Γ_naturality φ)).symm
  calc liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ specComp.{w, v} R
      = (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ) ≫ (liftSpec.{w, v} R).toΓSpec) ≫
          Spec.locallyRingedSpaceMap (globalIso.{w, v} R).hom := (Category.assoc _ _ _).symm
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap ((globalIso.{w, v} R).hom ≫
          LocallyRingedSpace.Γ.map (liftHom.{w, v} (Spec.locallyRingedSpaceMap φ)).op) := by
        rw [hn, Category.assoc, Spec.locallyRingedSpaceMap_comp]
    _ = (liftSpec.{w, v} S).toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.uliftFunctor.{w, v}.map φ ≫ (globalIso.{w, v} S).hom) := by rw [hr]
    _ = specComp.{w, v} S ≫ Spec.locallyRingedSpaceMap (CommRingCat.uliftFunctor.{w, v}.map φ) := by
        rw [Spec.locallyRingedSpaceMap_comp, ← Category.assoc]; rfl

/-- **`schemeLift (Spec R) ≅ Spec (ULift R)` is natural in `R`.** -/
theorem schemeSpecIso_naturality {R S : CommRingCat.{v}} (φ : R ⟶ S) :
    schemeLift.{w, v}.map (Spec.map φ) ≫ (schemeSpecIso.{w, v} R).hom =
      (schemeSpecIso.{w, v} S).hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map φ) :=
  Scheme.Hom.ext' (specComp_naturality.{w, v} φ)

/-- **`specLiftIso` is natural along compatible ring isomorphisms.** -/
theorem specLiftIso_naturality {R₀ S₀ : Type v} {R S : Type (max v w)} [CommRing R₀] [CommRing S₀] [CommRing R]
    [CommRing S] (e : R₀ ≃+* R) (e' : S₀ ≃+* S) (φ₀ : R₀ →+* S₀) (φ : R →+* S)
    (h : φ.comp e.toRingHom = e'.toRingHom.comp φ₀) :
    Spec.map (CommRingCat.ofHom φ) ≫ (specLiftIso.{w, v} e).hom =
      (specLiftIso.{w, v} e').hom ≫ schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) := by
  have hn := schemeSpecIso_naturality.{w, v} (CommRingCat.ofHom φ₀)
  have hn' : (schemeSpecIso.{w, v} (CommRingCat.of S₀)).inv ≫
      schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) =
      Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀)) ≫
        (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀) ≫
      ((ULift.ringEquiv.{v, w} (R := S₀)).trans e').toCommRingCatIso.hom =
      ((ULift.ringEquiv.{v, w} (R := R₀)).trans e).toCommRingCatIso.hom ≫ CommRingCat.ofHom φ := by
    ext r
    exact (congrArg (fun f => f r.down) h).symm
  let iR := ((ULift.ringEquiv.{v, w} (R := R₀)).trans e).toCommRingCatIso
  let iS := ((ULift.ringEquiv.{v, w} (R := S₀)).trans e').toCommRingCatIso
  calc Spec.map (CommRingCat.ofHom φ) ≫ (specLiftIso.{w, v} e).hom
      = Spec.map (iR.hom ≫ CommRingCat.ofHom φ) ≫ (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by
        rw [Spec.map_comp]; exact (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀) ≫ iS.hom) ≫
          (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv := by rw [hr]; rfl
    _ = Spec.map iS.hom ≫ Spec.map (CommRingCat.uliftFunctor.{w, v}.map (CommRingCat.ofHom φ₀)) ≫
          (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv :=
        (congrArg (fun k => k ≫ (schemeSpecIso.{w, v} (CommRingCat.of R₀)).inv) (Spec.map_comp _ _)).trans
          (Category.assoc _ _ _)
    _ = Spec.map iS.hom ≫ (schemeSpecIso.{w, v} (CommRingCat.of S₀)).inv ≫
          schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) :=
        congrArg (fun k => Spec.map iS.hom ≫ k) hn'.symm
    _ = (specLiftIso.{w, v} e').hom ≫ schemeLift.{w, v}.map (Spec.map (CommRingCat.ofHom φ₀)) := by
        exact (Category.assoc _ _ _).symm

end UnivSpecNat

namespace UnivXbarLift

noncomputable section

variable {k₀ : Type} [Field k₀] {k : Type u} [Field k] (c : k₀ ≃+* k)
  {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (eX : FFUniv.schemeLift.{u, 0}.obj X₀ ≅ X)
  (h : FFUniv.schemeLift.{u, 0}.map f₀ = eX.hom ≫ f ≫ (FFUniv.specLiftIso.{u, 0} c).hom)
  (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]

/-- The square of fields `k₀ → k₀̄`, `k → K` along `c` and `acK c K`. -/
theorem ring_square : (algebraMap k K).comp c.toRingHom =
    (UnivAlgClosureLower.acK c K).toRingHom.comp (algebraMap k₀ (AlgebraicClosure k₀)) :=
  RingHom.ext fun a => (UnivAlgClosureLower.acK_alg c K a).symm

theorem eq_snd : Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ (FFUniv.specLiftIso.{u, 0} c).hom =
    (FFUniv.specLiftIso.{u, 0} (UnivAlgClosureLower.acK c K)).hom ≫
      FFUniv.schemeLift.{u, 0}.map (Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀)))) :=
  UnivSpecNat.specLiftIso_naturality.{u, 0} c (UnivAlgClosureLower.acK c K) _ _ (ring_square c K)

include h in
theorem eq_fst : f ≫ (FFUniv.specLiftIso.{u, 0} c).hom = eX.inv ≫ FFUniv.schemeLift.{u, 0}.map f₀ := by
  rw [h, Iso.inv_hom_id_assoc]

/-- The cospan comparison, into the pullback of the lifted cospan. -/
def xbarMap : ReaderTateB.Xbar f K ⟶
    pullback (FFUniv.schemeLift.{u, 0}.map f₀)
      (FFUniv.schemeLift.{u, 0}.map (Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀))))) :=
  pullback.map _ _ _ _ eX.inv (FFUniv.specLiftIso.{u, 0} (UnivAlgClosureLower.acK c K)).hom
    (FFUniv.specLiftIso.{u, 0} c).hom (eq_fst c f₀ f eX h) (eq_snd c K)

instance isIso_xbarMap : IsIso (xbarMap c f₀ f eX h K) := by
  unfold xbarMap
  infer_instance

/-- **Reader B's `X_K̄` along the universe lift.** -/
def xbarIso : ReaderTateB.Xbar f K ≅ FFUniv.schemeLift.{u, 0}.obj (ReaderTateB.Xbar f₀ (AlgebraicClosure k₀)) :=
  asIso (xbarMap c f₀ f eX h K) ≪≫ (PreservesPullback.iso FFUniv.schemeLift.{u, 0} _ _).symm

theorem xbarIso_hom_iso : (xbarIso c f₀ f eX h K).hom ≫ (PreservesPullback.iso FFUniv.schemeLift.{u, 0} _ _).hom =
    xbarMap c f₀ f eX h K := by
  rw [xbarIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `xbarIso` over the first projections. -/
theorem xbarIso_fst : (xbarIso c f₀ f eX h K).hom ≫ FFUniv.schemeLift.{u, 0}.map (pullback.fst _ _) =
    pullback.fst _ _ ≫ eX.inv := by
  rw [← PreservesPullback.iso_hom_fst, ← Category.assoc, xbarIso_hom_iso, xbarMap, pullback.lift_fst]

/-- `xbarIso` over the second projections. -/
theorem xbarIso_snd : (xbarIso c f₀ f eX h K).hom ≫ FFUniv.schemeLift.{u, 0}.map (pullback.snd _ _) =
    pullback.snd _ _ ≫ (FFUniv.specLiftIso.{u, 0} (UnivAlgClosureLower.acK c K)).hom := by
  rw [← PreservesPullback.iso_hom_snd, ← Category.assoc, xbarIso_hom_iso, xbarMap, pullback.lift_snd]

/-- The square of fields for `σ` and `autLow c K σ`. -/
theorem aut_square (σ : K ≃ₐ[k] K) : (σ : K →+* K).comp (UnivAlgClosureLower.acK c K).toRingHom =
    (UnivAlgClosureLower.acK c K).toRingHom.comp
      ((UnivAlgClosureLower.autLow c K σ : AlgebraicClosure k₀ ≃ₐ[k₀] AlgebraicClosure k₀) :
        AlgebraicClosure k₀ →+* AlgebraicClosure k₀) := by
  ext x
  change σ (UnivAlgClosureLower.acK c K x) =
    UnivAlgClosureLower.acK c K ((UnivAlgClosureLower.acK c K).symm (σ (UnivAlgClosureLower.acK c K x)))
  rw [RingEquiv.apply_symm_apply]

/-- **`xbarIso` intertwines reader B's Galois actions** (`σ` on `X_K`, `autLow c K σ` on `X₀,k₀̄`). -/
theorem xbarIso_conj (σ : K ≃ₐ[k] K) :
    (xbarIso c f₀ f eX h K).hom ≫
        FFUniv.schemeLift.{u, 0}.map (ReaderTateB.conj f₀ (AlgebraicClosure k₀) (UnivAlgClosureLower.autLow c K σ)) =
      ReaderTateB.conj f K σ ≫ (xbarIso c f₀ f eX h K).hom := by
  apply (cancel_mono (PreservesPullback.iso FFUniv.schemeLift.{u, 0} f₀
    (Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀))))).hom).1
  apply pullback.hom_ext
  · simp only [Category.assoc, PreservesPullback.iso_hom_fst]
    rw [← Functor.map_comp, ReaderTateB.conj, pullback.lift_fst, xbarIso_fst]
    rw [← Category.assoc (ReaderTateB.conj f K σ), ReaderTateB.conj, pullback.lift_fst]
  · simp only [Category.assoc, PreservesPullback.iso_hom_snd]
    rw [← Functor.map_comp, ReaderTateB.conj, pullback.lift_snd, Functor.map_comp, ← Category.assoc,
      xbarIso_snd, Category.assoc]
    have hn := UnivSpecNat.specLiftIso_naturality.{u, 0} (UnivAlgClosureLower.acK c K) (UnivAlgClosureLower.acK c K)
      _ _ (aut_square c K σ)
    rw [← hn, ← Category.assoc, ← Category.assoc (ReaderTateB.conj f K σ), ReaderTateB.conj, pullback.lift_snd,
      Category.assoc]

end

end UnivXbarLift

#print axioms UnivXbarLift.xbarIso
#print axioms UnivXbarLift.xbarIso_fst
#print axioms UnivXbarLift.xbarIso_conj
