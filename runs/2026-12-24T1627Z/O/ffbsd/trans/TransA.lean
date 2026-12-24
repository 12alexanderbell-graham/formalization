import Readings.FFBSDA
import Readings.FFBSDB

/-!
# Reader A's abelian varieties and points move along a ring isomorphism of fields (row O176, general tool)

Run 2026-12-24T1627Z, first piece of (vi)'s transport (`runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`): for a ring
isomorphism `e : L ≃+* K`, reader A's abelian variety `A` over `K` gives reader B's abelian variety **`avB e A`** over
`L` (`Over.map` along the isomorphism `Spec K ≅ Spec L`, a monoidal equivalence, so the group law is Mathlib's
`Functor.grpObjObj`), and for every `L`-algebra `M` and `φ : K → M` with `φ ∘ e = algebraMap L M`, reader A's points
`A(M)` along `φ` are reader B's `avB e A (M)` as groups (**`ptsEquiv`**, Mathlib's `FullyFaithful.homMulEquiv`),
naturally in `M` (**`ptsEquiv_push`**: reader A's `push` is reader B's `ptMap`).
-/

namespace FFBSDTransA

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory
open scoped Obj

universe u

variable {L K : Type u} [Field L] [Field K] (e : L ≃+* K)

/-- `Spec K → Spec L` along `e`. -/
noncomputable abbrev sf : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom e.toRingHom)

instance : IsIso (sf e) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (RingEquiv.toCommRingCatIso e).isIso_hom
  exact inferInstance

/-- `K`-schemes as `L`-schemes along `e`. -/
noncomputable abbrev Fn : Over (Spec (CommRingCat.of K)) ⥤ Over (Spec (CommRingCat.of L)) := Over.map (sf e)

noncomputable instance : (Fn e).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

noncomputable def hF : (Fn e).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _

/-- **Reader A's abelian variety over `K` as reader B's abelian variety over `L`.** -/
noncomputable def avB (A : ReaderFFBSDA.AbelianVariety K) : ReaderFFBSDB.AbelianVariety L where
  X := (Fn e).obj A.X
  grp := Functor.grpObjObj
  proper := by
    change IsProper (A.X.hom ≫ sf e)
    infer_instance
  geomInt := by
    change GeometricallyIntegral (A.X.hom ≫ sf e)
    have : MorphismProperty.RespectsIso @GeometricallyIntegral :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact MorphismProperty.RespectsIso.postcomp @GeometricallyIntegral (sf e) A.X.hom inferInstance

/-- Precomposition with an isomorphism, as a `MulEquiv` of `Hom` monoids. -/
def precompEquiv {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y M : C} [MonObj M] (i : Y ≅ X) :
    (X ⟶ M) ≃* (Y ⟶ M) where
  toFun g := i.hom ≫ g
  invFun g := i.inv ≫ g
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := MonObj.comp_mul _ _ _

variable {M : Type u} [CommRing M] [Algebra L M]

theorem hobj (φ : K →+* M) (hφ : φ.comp e.toRingHom = algebraMap L M) :
    (Fn e).obj (ReaderFFBSDA.ptsObj φ) = ReaderFFBSDB.specOver L M := by
  change Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ sf e) = Over.mk _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]

/-- **Reader A's points along `φ` are reader B's points of `avB e A`** (as groups). -/
noncomputable def ptsEquiv (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M)
    (hφ : φ.comp e.toRingHom = algebraMap L M) :
    ReaderFFBSDA.PtsAdd A φ ≃+ ReaderFFBSDB.AP (avB e A) M :=
  MulEquiv.toAdditive (((hF e).homMulEquiv (X := ReaderFFBSDA.ptsObj φ) (M := A.X)).trans
    (precompEquiv (eqToIso (hobj e φ hφ).symm)))

theorem ptsEquiv_apply (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M)
    (hφ : φ.comp e.toRingHom = algebraMap L M) (P : ReaderFFBSDA.PtsAdd A φ) :
    (ptsEquiv e A φ hφ P).toMul = eqToHom (hobj e φ hφ).symm ≫ (Fn e).map P.toMul := rfl

variable {M' : Type u} [CommRing M'] [Algebra L M']

theorem eqToHom_ptsMap (φ : K →+* M) (ψ : K →+* M') (hφ : φ.comp e.toRingHom = algebraMap L M)
    (hψ : ψ.comp e.toRingHom = algebraMap L M') (σ : M →ₐ[L] M') (hh : σ.toRingHom.comp φ = ψ) :
    eqToHom (hobj e ψ hψ).symm ≫ (Fn e).map (ReaderFFBSDA.ptsMap φ ψ σ.toRingHom hh) =
      ReaderFFBSDB.specMap σ ≫ eqToHom (hobj e φ hφ).symm := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

theorem push_toMul (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M) (ψ : K →+* M') (h : M →+* M')
    (hh : h.comp φ = ψ) (P : ReaderFFBSDA.PtsAdd A φ) :
    (ReaderFFBSDA.push A φ ψ h hh P).toMul = ReaderFFBSDA.ptsMap φ ψ h hh ≫ P.toMul := rfl

theorem ptMap_avB_toMul (A : ReaderFFBSDA.AbelianVariety K) (σ : M →ₐ[L] M') (Q : ReaderFFBSDB.AP (avB e A) M) :
    (ReaderFFBSDB.ptMap (avB e A) σ Q).toMul =
      (ReaderFFBSDB.specMap σ ≫ (Q.toMul : ReaderFFBSDB.specOver L M ⟶ (Fn e).obj A.X) :
        ReaderFFBSDB.specOver L M' ⟶ (Fn e).obj A.X) := rfl

/-- **`ptsEquiv` is natural**: reader A's `push` along an `L`-algebra map is reader B's `ptMap`. -/
theorem ptsEquiv_push (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M) (ψ : K →+* M')
    (hφ : φ.comp e.toRingHom = algebraMap L M) (hψ : ψ.comp e.toRingHom = algebraMap L M')
    (σ : M →ₐ[L] M') (hh : σ.toRingHom.comp φ = ψ) (P : ReaderFFBSDA.PtsAdd A φ) :
    ptsEquiv e A ψ hψ (ReaderFFBSDA.push A φ ψ σ.toRingHom hh P) =
      ReaderFFBSDB.ptMap (avB e A) σ (ptsEquiv e A φ hφ P) := by
  apply Additive.toMul.injective
  rw [ptsEquiv_apply, push_toMul, ptMap_avB_toMul, ptsEquiv_apply, Functor.map_comp, ← Category.assoc,
    eqToHom_ptsMap e φ ψ hφ hψ σ hh, Category.assoc]

/-! ### Separable closures and Galois groups along `e` -/

/-- `K^sep` as an `L`-algebra along `e`. -/
noncomputable abbrev algKs : Algebra L (ReaderFFBSDA.Ks K) :=
  ((algebraMap K (ReaderFFBSDA.Ks K)).comp e.toRingHom).toAlgebra

theorem isSepClosure_Ks : letI := algKs e; IsSepClosure L (ReaderFFBSDA.Ks K) := by
  letI := algKs e
  refine ⟨inferInstance, ?_⟩
  exact Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl _) (by ext; simp [RingHom.algebraMap_toAlgebra])

/-- **`K^sep ≅ L^sep` over `e`.** -/
noncomputable def ksEquiv : letI := algKs e; ReaderFFBSDA.Ks K ≃ₐ[L] SeparableClosure L :=
  letI := algKs e
  haveI := isSepClosure_Ks e
  IsSepClosure.equiv L (ReaderFFBSDA.Ks K) (SeparableClosure L)

theorem ksEquiv_alg (a : K) :
    ksEquiv e (algebraMap K (ReaderFFBSDA.Ks K) a) = algebraMap L (SeparableClosure L) (e.symm a) := by
  letI := algKs e
  have h : algebraMap K (ReaderFFBSDA.Ks K) a = algebraMap L (ReaderFFBSDA.Ks K) (e.symm a) := by
    simp [RingHom.algebraMap_toAlgebra]
  rw [h, AlgEquiv.commutes]

/-- A `K`-automorphism of `K^sep` is `L`-linear for `algKs`. -/
noncomputable def galL (σ : ReaderFFBSDA.GalK K) : letI := algKs e; ReaderFFBSDA.Ks K ≃ₐ[L] ReaderFFBSDA.Ks K :=
  letI := algKs e
  { σ.toRingEquiv with
    commutes' := fun a => by
      change σ (algebraMap K (ReaderFFBSDA.Ks K) (e a)) = algebraMap K (ReaderFFBSDA.Ks K) (e a)
      exact σ.commutes _ }

/-- **`Gal(K^sep/K) ≅ Gal(L^sep/L)` along `ksEquiv`.** -/
noncomputable def galEquiv : ReaderFFBSDA.GalK K ≃* (SeparableClosure L ≃ₐ[L] SeparableClosure L) where
  toFun σ := letI := algKs e; (ksEquiv e).symm.trans ((galL e σ).trans (ksEquiv e))
  invFun τ := letI := algKs e
    { ((ksEquiv e).trans (τ.trans (ksEquiv e).symm)).toRingEquiv with
      commutes' := fun a => by
        change (ksEquiv e).symm (τ (ksEquiv e (algebraMap K (ReaderFFBSDA.Ks K) a))) = _
        rw [ksEquiv_alg, AlgEquiv.commutes, ← ksEquiv_alg, AlgEquiv.symm_apply_apply] }
  left_inv σ := by ext x; simp [galL]
  right_inv τ := by ext x; simp [galL]
  map_mul' σ τ := by ext x; simp [galL]

theorem galEquiv_apply (σ : ReaderFFBSDA.GalK K) (x : ReaderFFBSDA.Ks K) :
    galEquiv e σ (ksEquiv e x) = ksEquiv e (σ x) := by
  simp [galEquiv, galL]

/-! ### Functoriality of reader A's points -/

section Push
variable {M₁ M₂ M₃ : Type u} [CommRing M₁] [CommRing M₂] [CommRing M₃]

theorem ptsMap_comp (φ : K →+* M₁) (ψ : K →+* M₂) (χ : K →+* M₃) (h : M₁ →+* M₂) (h' : M₂ →+* M₃)
    (hh : h.comp φ = ψ) (hh' : h'.comp ψ = χ) :
    ReaderFFBSDA.ptsMap φ χ (h'.comp h) (by rw [RingHom.comp_assoc, hh, hh']) =
      ReaderFFBSDA.ptsMap ψ χ h' hh' ≫ ReaderFFBSDA.ptsMap φ ψ h hh := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change Spec.map (CommRingCat.ofHom (h'.comp h)) = Spec.map (CommRingCat.ofHom h') ≫ Spec.map (CommRingCat.ofHom h)
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem push_comp (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M₁) (ψ : K →+* M₂) (χ : K →+* M₃)
    (h : M₁ →+* M₂) (h' : M₂ →+* M₃) (hh : h.comp φ = ψ) (hh' : h'.comp ψ = χ) (P : ReaderFFBSDA.PtsAdd A φ) :
    ReaderFFBSDA.push A ψ χ h' hh' (ReaderFFBSDA.push A φ ψ h hh P) =
      ReaderFFBSDA.push A φ χ (h'.comp h) (by rw [RingHom.comp_assoc, hh, hh']) P := by
  apply Additive.toMul.injective
  rw [push_toMul, push_toMul, push_toMul, ptsMap_comp φ ψ χ h h' hh hh', Category.assoc]

theorem push_id (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M₁) (h : M₁ →+* M₁) (hid : h = RingHom.id M₁)
    (hh : h.comp φ = φ) (P : ReaderFFBSDA.PtsAdd A φ) : ReaderFFBSDA.push A φ φ h hh P = P := by
  subst hid
  apply Additive.toMul.injective
  rw [push_toMul]
  have : ReaderFFBSDA.ptsMap φ φ (RingHom.id M₁) hh = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id M₁)) = 𝟙 _
    exact Spec.map_id _
  rw [this, Category.id_comp]

/-- **Reader A's points along an isomorphism of `K`-algebras** (`push` and its inverse). -/
noncomputable def pushEquiv (A : ReaderFFBSDA.AbelianVariety K) (φ : K →+* M₁) (ψ : K →+* M₂) (j : M₁ ≃+* M₂)
    (hh : j.toRingHom.comp φ = ψ) : ReaderFFBSDA.PtsAdd A φ ≃+ ReaderFFBSDA.PtsAdd A ψ where
  toFun := ReaderFFBSDA.push A φ ψ j.toRingHom hh
  invFun := ReaderFFBSDA.push A ψ φ j.symm.toRingHom (by rw [← hh]; ext; simp)
  left_inv P := by
    rw [push_comp]
    exact push_id A φ _ (by ext; simp) _ P
  right_inv P := by
    rw [push_comp]
    exact push_id A ψ _ (by ext; simp) _ P
  map_add' := map_add _

end Push

/-! ### Global points with their Galois action -/

/-- `K → L^sep` through `K^sep` and `ksEquiv`. -/
noncomputable abbrev phiS : K →+* SeparableClosure L :=
  letI := algKs e
  (ksEquiv e).toRingEquiv.toRingHom.comp (algebraMap K (ReaderFFBSDA.Ks K))

theorem phiS_comp : (phiS e).comp e.toRingHom = algebraMap L (SeparableClosure L) := by
  ext a
  have := ksEquiv_alg e (e a)
  rw [RingEquiv.symm_apply_apply] at this
  exact congrArg Subtype.val this

/-- **Reader A's `A(K^sep)` is reader B's `avB e A (L^sep)`.** -/
noncomputable def globalEquiv (A : ReaderFFBSDA.AbelianVariety K) :
    ReaderFFBSDA.MKs A ≃+ ReaderFFBSDB.AP (avB e A) (SeparableClosure L) :=
  letI := algKs e
  (pushEquiv A (algebraMap K (ReaderFFBSDA.Ks K)) (phiS e) (ksEquiv e).toRingEquiv rfl).trans
    (ptsEquiv e A (phiS e) (phiS_comp e))

theorem globalEquiv_apply (A : ReaderFFBSDA.AbelianVariety K) (P : ReaderFFBSDA.MKs A) :
    letI := algKs e
    globalEquiv e A P = ptsEquiv e A (phiS e) (phiS_comp e)
      (ReaderFFBSDA.push A (algebraMap K (ReaderFFBSDA.Ks K)) (phiS e) (ksEquiv e).toRingEquiv.toRingHom rfl P) :=
  rfl

theorem push_congr (A : ReaderFFBSDA.AbelianVariety K) {M₁ M₂ : Type u} [CommRing M₁] [CommRing M₂]
    (φ : K →+* M₁) (ψ : K →+* M₂) (h₁ h₂ : M₁ →+* M₂) (h : h₁ = h₂) (hh₁ : h₁.comp φ = ψ) (hh₂ : h₂.comp φ = ψ)
    (P : ReaderFFBSDA.PtsAdd A φ) : ReaderFFBSDA.push A φ ψ h₁ hh₁ P = ReaderFFBSDA.push A φ ψ h₂ hh₂ P := by
  subst h; rfl

theorem galPts_eq (A : ReaderFFBSDA.AbelianVariety K) (σ : ReaderFFBSDA.GalK K) (P : ReaderFFBSDA.MKs A) :
    ReaderFFBSDA.galPts A σ P = ReaderFFBSDA.push A _ _ σ.toRingHom (RingHom.ext fun x => σ.commutes x) P := rfl

theorem galAct_eq (A : ReaderFFBSDB.AbelianVariety L) (g : SeparableClosure L ≃ₐ[L] SeparableClosure L)
    (Q : ReaderFFBSDB.AP A (SeparableClosure L)) : ReaderFFBSDB.galAct A g Q = ReaderFFBSDB.ptMap A g.toAlgHom Q :=
  rfl

/-- **The Galois actions agree**: `globalEquiv (σ • P) = galEquiv σ • globalEquiv P`. -/
theorem globalEquiv_gal (A : ReaderFFBSDA.AbelianVariety K) (σ : ReaderFFBSDA.GalK K)
    (P : ReaderFFBSDA.MKs A) :
    globalEquiv e A (ReaderFFBSDA.galPts A σ P) =
      ReaderFFBSDB.galAct (avB e A) (galEquiv e σ) (globalEquiv e A P) := by
  letI := algKs e
  have hσ : ((galEquiv e σ).toAlgHom.toRingHom).comp (phiS e) = phiS e := by
    ext a
    refine congrArg Subtype.val ?_
    change galEquiv e σ (ksEquiv e (algebraMap K _ a)) = ksEquiv e (algebraMap K _ a)
    rw [galEquiv_apply, σ.commutes]
  rw [globalEquiv_apply, globalEquiv_apply, galPts_eq, galAct_eq,
    ← ptsEquiv_push e A (phiS e) (phiS e) (phiS_comp e) (phiS_comp e) (galEquiv e σ).toAlgHom hσ,
    push_comp, push_comp]
  congr 1
  refine push_congr A _ _ _ _ ?_ _ _ P
  ext x
  exact congrArg Subtype.val (galEquiv_apply e σ x).symm

end FFBSDTransA
