import Closure.FFBSDLocStalk

/-!
# P4-ii: OpenAI's local stalk is reader B's `A(O_y)`, and the local landing in OpenAI's `H¹`

Run 2026-12-24T0427Z, O176 FunctionFieldBSD. General tools: `k → L` fields, `G : AGp (Sp k)` whose `Over`-object is
reader B's `AB.X` with the same group law, `y = Edge.pt L Ω'`, `O = y.O` (a separable closure of `L`) as a `k`-algebra.

* `gen_onO`: `Edge.gen τ` acts on `y.O` by `FFBSDGalPt.rO L Ω' τ`;
* `EY : G.pt s ≃+ ReaderFFBSDB.AP AB O`, `s = (f k L).pt y.locPoint` (OpenAI's stalk at `y` of `G.et (f k L)`);
* `EY_alpha`: `EY (alphaA iota u (e⁻¹ P)) = ptMap AB (J iota) P`, `J iota = jO ∘ toKsep⁻¹ : K^sep → O` (`u` OpenAI's `etPull`);
* `EY_rho`: `EY (ρ τ M) = ptMap AB (rO τ) (EY M)`;
* **`land`**: if `τ ↦ ptMap (J iota) (f (rB (dec iota τ)))` is a coboundary `ptMap (rO τ) m' − m'` in reader B's `A(O)`, OpenAI's
  restriction (`etPull` along `Spec L → Spec k`, i.e. `Base.resH1`) of the class of reader B's cocycle `f` is zero.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDLStalk

attribute [local instance] FFBSDLoc.fieldO

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω']

omit [Algebra.IsAlgebraic k Ω] in
/-- `gen τ` acts on `y.O` by `rO τ`. -/
theorem gen_onO (τ : Gal(Ω'/L)) :
    (Edge.gen τ).onO = (FFBSDGalPt.rO L Ω' τ).toAlgHom.toRingHom := by
  ext a
  apply (Edge.pt L Ω').val.injective
  rw [Edge.gen, Site.Gen.ofField_onO]
  exact (FFBSDGalPt.rO_spec L Ω' τ a).symm

variable (k L Ω') in
/-- `y.O` as a `k`-algebra, through `L`. -/
abbrev algKO : Algebra k (Edge.pt L Ω').O := ((algebraMap L (Edge.pt L Ω').O).comp (algebraMap k L)).toAlgebra

attribute [local instance] algKO

instance : IsScalarTower k L (Edge.pt L Ω').O := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable (iota : Ω →ₐ[k] Ω')

omit [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] in
/-- `jO` as a `k`-algebra map. -/
def jOk : (Edge.pt k Ω).O →ₐ[k] (Edge.pt L Ω').O :=
  { jO iota with
    commutes' := fun c => by
      apply (Edge.pt L Ω').val.injective
      change (Edge.pt L Ω').val (jO iota (algebraMap k _ c)) = (Edge.pt L Ω').val (algebraMap L _ (algebraMap k L c))
      rw [val_jO]
      have h1 := (FFBSDGalPt.valK k Ω).commutes c
      have h2 := (FFBSDGalPt.valK L Ω').commutes (algebraMap k L c)
      change (Edge.pt k Ω).val (algebraMap k _ c) = algebraMap k Ω c at h1
      change (Edge.pt L Ω').val (algebraMap L _ (algebraMap k L c)) = algebraMap L Ω' (algebraMap k L c) at h2
      rw [h1, h2, iota.commutes, IsScalarTower.algebraMap_apply k L Ω'] }

/-- `J iota : K^sep → O`, OpenAI's restriction map read through `toKsep`. -/
def J : SeparableClosure k →ₐ[k] (Edge.pt L Ω').O :=
  (jOk iota).comp (FFBSDGalPt.toKsep k Ω).symm.toAlgHom

theorem val_J (z : SeparableClosure k) :
    (Edge.pt L Ω').val (J (L := L) iota z) = iota (FFBSDGalPt.ιB k Ω z) := by
  change (Edge.pt L Ω').val (jO iota _) = _
  rw [val_jO]; rfl

variable (k L Ω') in
/-- The point of `Sp k` under OpenAI's stalk at `y` of `G.et (f k L)`. -/
abbrev sY : (Sp k).pt (Edge.pt L Ω').O := Scheme.Hom.pt (FFBSDArrow.f k L) (Edge.pt L Ω').locPoint

omit [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] [IsScalarTower k L Ω']
  [Algebra k Ω'] in
lemma sY_hom : (sY k L Ω').hom = Sp.map (algebraMap k (Edge.pt L Ω').O) := by
  change (Edge.pt L Ω').locMap ≫ FFBSDArrow.f k L = _
  rw [FFBSDStalk.locMap_eq, ← Sp.map_comp]
  rfl

variable (k L Ω') in
/-- `Spec O` over `Spec k`, reader B's way, into OpenAI's. -/
def phiY : ReaderFFBSDB.specOver k (Edge.pt L Ω').O ⟶ Over.mk (sY k L Ω').hom :=
  Over.homMk (𝟙 _) (by rw [Category.id_comp, sY_hom]; rfl)

variable (k L Ω') in
def psiY : Over.mk (sY k L Ω').hom ⟶ ReaderFFBSDB.specOver k (Edge.pt L Ω').O :=
  Over.homMk (𝟙 _) (by rw [Category.id_comp, sY_hom]; rfl)

omit [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] [IsScalarTower k L Ω']
  [Algebra k Ω'] in
lemma phiY_psiY : phiY k L Ω' ≫ psiY k L Ω' = 𝟙 _ := by
  ext1; exact Category.id_comp _

omit [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] [IsScalarTower k L Ω']
  [Algebra k Ω'] in
lemma psiY_phiY : psiY k L Ω' ≫ phiY k L Ω' = 𝟙 _ := by
  ext1; exact Category.id_comp _

section EY

variable (G : AGp (Sp k))

omit [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] in
lemma symm_left' {R : Type} [CommRing R] {s : (Sp k).pt R} (m : G.pt s) :
    ((G.evalOver s).symm m).left = (AGp.pt.val m).hom := by
  have h := AGp.evalOver_val G ((G.evalOver s).symm m)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

omit [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] in
lemma symm_add' {R : Type} [CommRing R] {s : (Sp k).pt R} (m m' : G.pt s) :
    (G.evalOver s).symm (m + m') = (G.evalOver s).symm m * (G.evalOver s).symm m' := by
  apply (G.evalOver s).injective
  rw [AGp.evalOver_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable (AB : ReaderFFBSDB.AbelianVariety k) (he : G.over = AB.X)
  (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp)

/-- **OpenAI's stalk at `y` of `G.et (f k L)` is reader B's `A(O)`.** -/
def EY : G.pt (sY k L Ω') ≃+ ReaderFFBSDB.AP AB (Edge.pt L Ω').O where
  toFun m := Additive.ofMul (phiY k L Ω' ≫ ((G.evalOver _).symm m ≫ eqToHom he))
  invFun P := G.evalOver _ (psiY k L Ω' ≫ (P.toMul ≫ eqToHom he.symm))
  left_inv m := by
    simp only [toMul_ofMul, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, psiY_phiY, Category.id_comp, Equiv.apply_symm_apply]
  right_inv P := by
    simp only [Equiv.symm_apply_apply, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, phiY_psiY, Category.id_comp, ofMul_toMul]
  map_add' m m' := by
    rw [symm_add', FFBSDStalk.comp_eqToHom_mul he hg, MonObj.comp_mul]
    rfl

/-- **OpenAI's restriction at the base points, read in reader B's points: `ptMap (J iota)`.** -/
theorem EY_alpha (P : ReaderFFBSDB.AP AB (SeparableClosure k)) :
    EY G AB he hg (FFBSDLocal.alphaA iota (uPull (k := k) (L := L) G) ((FFBSDStalk.stalkEquiv G AB he hg).symm P)) =
      ReaderFFBSDB.ptMap AB (J (L := L) iota) P := by
  set M0 := (FFBSDStalk.stalkEquiv (Ω := Ω) G AB he hg).symm P
  conv_rhs => rw [← (FFBSDStalk.stalkEquiv (Ω := Ω) G AB he hg).apply_symm_apply P]
  change Additive.ofMul (phiY k L Ω' ≫ ((G.evalOver _).symm (FFBSDLocal.alphaA iota (uPull G) M0) ≫ eqToHom he)) =
    Additive.ofMul (ReaderFFBSDB.specMap (J (L := L) iota) ≫
      (FFBSDStalk.phiO k Ω ≫ ((G.evalOver _).symm M0 ≫ eqToHom he)))
  congr 1
  simp only [← Category.assoc]
  congr 1
  ext1
  change 𝟙 _ ≫ ((G.evalOver _).symm (FFBSDLocal.alphaA iota (uPull G) M0)).left =
    (Sp.map (J (L := L) iota).toRingHom ≫ Sp.map (FFBSDGalPt.toKsep k Ω).toAlgHom.toRingHom) ≫
      ((G.evalOver _).symm M0).left
  rw [symm_left', symm_left', alphaA_val]
  refine (Category.id_comp _).trans ?_
  rw [← Sp.map_comp]
  congr 2
  ext a
  change jO iota a = jO iota ((FFBSDGalPt.toKsep k Ω).symm ((FFBSDGalPt.toKsep k Ω) a))
  rw [AlgEquiv.symm_apply_apply]

/-- **OpenAI's local Galois action, read in reader B's points: `ptMap (rO τ)`.** -/
theorem EY_rho (τ : Gal(Ω'/L)) (M : G.pt (sY k L Ω')) :
    EY G AB he hg (FFBSDGal.rho (Ω := Ω') (G.et (FFBSDArrow.f k L)) τ M) =
      ReaderFFBSDB.ptMap AB ((FFBSDGalPt.rO L Ω' τ).toAlgHom.restrictScalars k) (EY G AB he hg M) := by
  change Additive.ofMul (phiY k L Ω' ≫ ((G.evalOver _).symm (FFBSDGal.rho (Ω := Ω') (G.et (FFBSDArrow.f k L)) τ M) ≫
      eqToHom he)) =
    Additive.ofMul (ReaderFFBSDB.specMap ((FFBSDGalPt.rO L Ω' τ).toAlgHom.restrictScalars k) ≫
      (phiY k L Ω' ≫ ((G.evalOver _).symm M ≫ eqToHom he)))
  congr 1
  simp only [← Category.assoc]
  congr 1
  ext1
  change 𝟙 _ ≫ ((G.evalOver _).symm (FFBSDGal.rho (Ω := Ω') (G.et (FFBSDArrow.f k L)) τ M)).left =
    (Sp.map ((FFBSDGalPt.rO L Ω' τ).toAlgHom.restrictScalars k).toRingHom ≫ 𝟙 _) ≫ ((G.evalOver _).symm M).left
  rw [symm_left', symm_left', FFBSDGal.rho_apply, act_val, gen_onO]
  refine (Category.id_comp _).trans ?_
  rw [Category.comp_id]
  rfl

/-- **The local landing**: a reader coboundary in `A(O)` after `ptMap (J iota)` kills OpenAI's restricted class. -/
theorem land (φ : Sp L ⟶ Sp k) (hφ : φ = FFBSDArrow.f k L)
    (f : (SeparableClosure k ≃ₐ[k] SeparableClosure k) → ReaderFFBSDB.AP AB (SeparableClosure k))
    (hf : FFBSDGal.IsCocycle' (fun g => ReaderFFBSDB.galAct AB g) f)
    (m' : ReaderFFBSDB.AP AB (Edge.pt L Ω').O)
    (hm : ∀ τ : Gal(Ω'/L), ReaderFFBSDB.ptMap AB (J (L := L) iota) (f (FFBSDGalPt.rB k Ω (FFBSDDec.dec iota τ))) =
      ReaderFFBSDB.ptMap AB ((FFBSDGalPt.rO L Ω' τ).toAlgHom.restrictScalars k) m' - m') :
    (G.etPull φ (Category.comp_id _)).H 1 ((FFBSDStalk.bridge (Ω := Ω) G AB he hg).cls f hf) = 0 := by
  subst hφ
  rw [← ofHom_uPull]
  refine FFBSDLocal.H1_cls1_eq_zero iota (uPull G) _ ⟨-(EY G AB he hg).symm m', fun τ => ?_⟩
  apply (EY G AB he hg).injective
  change EY G AB he hg (FFBSDLocal.alphaA iota (uPull G)
      ((FFBSDStalk.stalkEquiv (Ω := Ω) G AB he hg).symm (f (FFBSDGalPt.rB k Ω (FFBSDDec.dec iota τ))))) =
    EY G AB he hg (-(EY G AB he hg).symm m' -
      FFBSDGal.rho (Ω := Ω') (G.et (FFBSDArrow.f k L)) τ (-(EY G AB he hg).symm m'))
  rw [EY_alpha, hm, map_sub, map_neg, map_neg, map_neg, EY_rho, AddEquiv.apply_symm_apply]
  abel

end EY

end FFBSDLStalk
