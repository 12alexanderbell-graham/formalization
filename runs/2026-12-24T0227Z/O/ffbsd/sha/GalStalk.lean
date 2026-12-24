import Closure.FFBSDGalPt
import Closure.FFBSDGalSha
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp

/-!
# P3c: OpenAI's stalk at `pt K Ω` against reader B's `A(K^sep)`, and the bridge `FFBSDGal.Bridge`

Run 2026-12-24T0227Z, O176 FunctionFieldBSD (`runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`, piece P3c). General tool
(any `AGp G` over any field `K` whose `Over`-object is a reader's abelian variety):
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

section Equiv

variable {G}

lemma symm_left (m : Stalk (K := K) (Ω := Ω) G) :
    ((G.evalOver _).symm m).left = m.val.hom := by
  have h := AGp.evalOver_val G ((G.evalOver _).symm m)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma symm_add (m m' : Stalk (K := K) (Ω := Ω) G) :
    (G.evalOver _).symm (m + m') = (G.evalOver _).symm m * (G.evalOver _).symm m' := by
  apply (G.evalOver _).injective
  rw [AGp.evalOver_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
lemma comp_eqToHom_mul {Y X X' : Over (Sp K)} [gX : GrpObj X] [gX' : GrpObj X'] (he : X = X')
    (hg : (he ▸ gX : GrpObj X') = gX') (f g : Y ⟶ X) :
    (f * g) ≫ eqToHom he = (f ≫ eqToHom he) * (g ≫ eqToHom he) := by
  subst he; subst hg; simp

omit [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
lemma sp_id (A : Type) [CommRing A] : Sp.map (RingHom.id A) = 𝟙 _ := by
  simp [Sp.map]

variable (K Ω) in
/-- `Spec K^sep → Spec x.O` over `Spec K`. -/
def phiO : ReaderFFBSDB.specOver K (SeparableClosure K) ⟶
    Over.mk (Scheme.Hom.pt (𝟙 (Sp K)) (FFBSDGalPt.x K Ω).locPoint).hom :=
  Over.homMk (Sp.map (FFBSDGalPt.toKsep K Ω).toAlgHom.toRingHom) (by
    change Sp.map _ ≫ ((FFBSDGalPt.x K Ω).locMap ≫ 𝟙 _) = Sp.map (algebraMap K (SeparableClosure K))
    rw [Category.comp_id, locMap_eq, ← Sp.map_comp]
    congr 1
    ext c
    simp)

variable (K Ω) in
/-- `Spec x.O → Spec K^sep` over `Spec K`. -/
def psiO : Over.mk (Scheme.Hom.pt (𝟙 (Sp K)) (FFBSDGalPt.x K Ω).locPoint).hom ⟶
    ReaderFFBSDB.specOver K (SeparableClosure K) :=
  Over.homMk (Sp.map (FFBSDGalPt.toKsep K Ω).symm.toAlgHom.toRingHom) (by
    change Sp.map _ ≫ Sp.map (algebraMap K (SeparableClosure K)) = (FFBSDGalPt.x K Ω).locMap ≫ 𝟙 _
    rw [Category.comp_id, locMap_eq, ← Sp.map_comp]
    congr 1
    ext c
    exact (FFBSDGalPt.toKsep K Ω).symm.commutes c)

omit [Algebra.IsAlgebraic K Ω] in
lemma phi_psi : phiO K Ω ≫ psiO K Ω = 𝟙 _ := by
  ext1
  change Sp.map _ ≫ Sp.map _ = 𝟙 _
  rw [← Sp.map_comp, ← sp_id]
  congr 1
  ext a
  simp

omit [Algebra.IsAlgebraic K Ω] in
lemma psi_phi : psiO K Ω ≫ phiO K Ω = 𝟙 _ := by
  ext1
  change Sp.map _ ≫ Sp.map _ = 𝟙 _
  rw [← Sp.map_comp, ← sp_id]
  congr 1
  ext a
  exact (FFBSDGalPt.toKsep K Ω).symm_apply_apply a

variable (G) (AB : ReaderFFBSDB.AbelianVariety K) (he : G.over = AB.X)
  (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp)

/-- **OpenAI's stalk at `pt K Ω` is reader B's `A(K^sep)`.** -/
def stalkEquiv : Stalk (K := K) (Ω := Ω) G ≃+ ReaderFFBSDB.AP AB (SeparableClosure K) where
  toFun m := Additive.ofMul (phiO K Ω ≫ ((G.evalOver _).symm m ≫ eqToHom he))
  invFun P := G.evalOver _ (psiO K Ω ≫ (P.toMul ≫ eqToHom he.symm))
  left_inv m := by
    simp only [toMul_ofMul, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, psi_phi, Category.id_comp, Equiv.apply_symm_apply]
  right_inv P := by
    simp only [Equiv.symm_apply_apply, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, phi_psi, Category.id_comp, ofMul_toMul]
  map_add' m m' := by
    rw [symm_add, comp_eqToHom_mul he hg, MonObj.comp_mul]
    rfl

/-- **The stalk identification intertwines OpenAI's Galois action with reader B's.** -/
theorem stalkEquiv_act (σ : Gal(Ω/K)) (m : Stalk (K := K) (Ω := Ω) G) :
    stalkEquiv G AB he hg (FFBSDGal.rho (G.et (𝟙 _)) σ m) =
      ReaderFFBSDB.galAct AB (FFBSDGalPt.rB K Ω σ) (stalkEquiv G AB he hg m) := by
  change Additive.ofMul (phiO K Ω ≫ ((G.evalOver _).symm (FFBSDGal.rho (G.et (𝟙 _)) σ m) ≫ eqToHom he)) =
    Additive.ofMul (ReaderFFBSDB.specMap (FFBSDGalPt.rB K Ω σ).toAlgHom ≫
      (phiO K Ω ≫ ((G.evalOver _).symm m ≫ eqToHom he)))
  congr 1
  simp only [← Category.assoc]
  congr 1
  ext1
  change Sp.map _ ≫ ((G.evalOver _).symm (FFBSDGal.rho (G.et (𝟙 _)) σ m)).left =
    (Sp.map (FFBSDGalPt.rB K Ω σ).toAlgHom.toRingHom ≫ Sp.map _) ≫ ((G.evalOver _).symm m).left
  rw [symm_left, symm_left, rho_val]
  have h : Sp.map (FFBSDGalPt.toKsep K Ω).toAlgHom.toRingHom ≫ Sp.map (tau K Ω σ) =
      Sp.map (FFBSDGalPt.rB K Ω σ).toAlgHom.toRingHom ≫ Sp.map (FFBSDGalPt.toKsep K Ω).toAlgHom.toRingHom := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    congr 1
    ext a
    exact congrArg Subtype.val (FFBSDGalPt.rB_toKsep K Ω σ a).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (AGp.pt.val m).hom) h)

/-- **The named bridge of run 0027Z (piece P3), built** for OpenAI's `G.et (𝟙 _)` and reader B's `A(K^sep)`. -/
def bridge : FFBSDGal.Bridge (k := K) Ω (G.et (𝟙 _))
    (fun g : SeparableClosure K ≃ₐ[K] SeparableClosure K => ReaderFFBSDB.galAct AB g) where
  r := FFBSDGalPt.rB K Ω
  r_cont := FFBSDGalPt.rB_continuous K Ω
  e := stalkEquiv G AB he hg
  e_act := stalkEquiv_act G AB he hg

end Equiv

end FFBSDStalk
