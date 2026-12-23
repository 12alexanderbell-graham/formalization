import Mathlib

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace ReaderTateB

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct

noncomputable section

/-! ## The small étale site, with morphisms lifted so that it is a small category in `u+1` -/

/-- The small étale site of `Y` (objects: schemes étale over `Y`), with hom-sets lifted to `u+1`. -/
abbrev Et (Y : Scheme.{u}) : Type (u + 1) := ULiftHom.{u + 1} Y.Etale

abbrev down (Y : Scheme.{u}) : Et Y ⥤ Y.Etale := ULiftHom.equiv.inverse
abbrev up (Y : Scheme.{u}) : Y.Etale ⥤ Et Y := ULiftHom.equiv.functor

/-- The étale topology on `Et Y`. -/
abbrev J (Y : Scheme.{u}) : GrothendieckTopology (Et Y) :=
  (down Y).inducedTopology Y.smallEtaleTopology

/-- Abelian sheaves on the small étale site of `Y`. -/
abbrev Sh (Y : Scheme.{u}) := Sheaf (J Y) AddCommGrpCat.{u + 1}

example (Y : Scheme.{u}) : HasSheafify (J Y) AddCommGrpCat.{u + 1} := inferInstance
example (Y : Scheme.{u}) : IsGrothendieckAbelian.{u + 1} (Sh Y) := inferInstance
example (Y : Scheme.{u}) : HasExt.{u + 1} (Sh Y) := inferInstance

/-- Étale cohomology `Hⁿ(Y_et, F)`. -/
abbrev Hn (Y : Scheme.{u}) (F : Sh Y) (n : ℕ) : Type (u + 1) := Sheaf.H.{u + 1} F n

/-! ## The sheaf 𝔾_m -/

/-- `U ↦ Γ(U, 𝒪_U)^×`, written additively. -/
def unitsPresheaf (Y : Scheme.{u}) : (Et Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (down Y).op ⋙ (Scheme.Etale.forget Y ⋙ Over.forget Y).op ⋙ Scheme.Γ ⋙
    forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    commGroupAddCommGroupEquivalence.functor ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- `𝔾_m`: the sheafification of the units presheaf. -/
def Gm (Y : Scheme.{u}) : Sh Y := (presheafToSheaf (J Y) _).obj (unitsPresheaf Y)

/-- `μ_N`: the kernel of `N` on `𝔾_m`. -/
def mu (Y : Scheme.{u}) (N : ℕ) : Sh Y := kernel (N • 𝟙 (Gm Y))

/-! ## Pullback along a morphism of schemes -/

section Pullback

variable {Y Z : Scheme.{u}} (g : Y ⟶ Z)

/-- Base change of étale `Z`-schemes along `g`. -/
abbrev baseChange : Z.Etale ⥤ Y.Etale := MorphismProperty.Over.pullback @Etale.{u} ⊤ g

def siteMap : Et Z ⥤ Et Y := down Z ⋙ baseChange g ⋙ up Y

instance : PreservesFiniteLimits (baseChange g) := by
  have e : baseChange g ⋙ Scheme.Etale.forget Y ≅
      Scheme.Etale.forget Z ⋙ CategoryTheory.Over.pullback g :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro A B f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : PreservesFiniteLimits (baseChange g ⋙ Scheme.Etale.forget Y) :=
    preservesFiniteLimits_of_natIso e.symm
  have : ReflectsFiniteLimits (Scheme.Etale.forget Y) := ⟨fun _ => inferInstance⟩
  exact preservesFiniteLimits_of_reflects_of_preserves (baseChange g) (Scheme.Etale.forget Y)

instance : PreservesFiniteLimits (siteMap g) := by
  unfold siteMap
  have := comp_preservesFiniteLimits (baseChange g) (up Y)
  exact comp_preservesFiniteLimits (down Z) (baseChange g ⋙ up Y)

instance : RepresentablyFlat (siteMap g) := by
  have : HasFiniteLimits (Et Z) :=
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence (down Z)⟩
  exact flat_of_preservesFiniteLimits _

lemma mem_smallEtale (X : Scheme.{u}) (U : X.Etale) (R : Sieve U) :
    R ∈ X.smallEtaleTopology U ↔
      ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U) (v : V.left), R f ∧ f.left v = x := by
  have e := Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    (P := @Etale.{u}) (Q := @Etale.{u}) X le_rfl
  have key := Scheme.mem_toGrothendieck_smallPretopology (P := @Etale.{u}) (Q := @Etale.{u})
    (S := X) U R
  rw [← e] at key
  refine Iff.trans key ?_
  constructor
  · intro h x
    obtain ⟨V, f, v, hR, -, hv⟩ := h x
    exact ⟨V, f, v, hR, hv⟩
  · intro h x
    obtain ⟨V, f, v, hR, hv⟩ := h x
    exact ⟨V, f, v, hR, inferInstanceAs (Etale f.left), hv⟩

lemma mem_J (X : Scheme.{u}) (U : Et X) (R : Sieve U) :
    R ∈ J X U ↔ ∀ x : ((down X).obj U).left, ∃ (V : Et X) (f : V ⟶ U)
      (v : ((down X).obj V).left), R f ∧ ((down X).map f).left v = x := by
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, mem_smallEtale]
  constructor
  · intro h x
    obtain ⟨V, f, v, ⟨W, a, b, ha, hf⟩, hv⟩ := h x
    refine ⟨W, a, b.left v, ha, ?_⟩
    rw [← hv, hf]
    rfl
  · intro h x
    obtain ⟨V, f, v, hR, hv⟩ := h x
    exact ⟨_, _, v, Sieve.image_mem_functorPushforward _ _ hR, hv⟩

lemma coverPreserving_siteMap : CoverPreserving (J Z) (J Y) (siteMap g) where
  cover_preserve {U S} hS := by
    rw [mem_J] at hS ⊢
    intro x
    let A : Z.Etale := (down Z).obj U
    let x' : ↥(pullback (C := Scheme.{u}) A.hom g) := x
    obtain ⟨V, f, v, hR, hv⟩ := hS (pullback.fst A.hom g x')
    let B : Z.Etale := (down Z).obj V
    let h : B ⟶ A := (down Z).map f
    have hw : h.left ≫ A.hom = B.hom := CategoryTheory.Over.w ((Scheme.Etale.forget Z).map h)
    let m : pullback B.hom g ⟶ pullback A.hom g := ((down Y).map ((siteMap g).map f)).left
    have m1 : m ≫ pullback.fst A.hom g = pullback.fst B.hom g ≫ h.left :=
      pullback.lift_fst _ _ _
    have m2 : m ≫ pullback.snd A.hom g = pullback.snd B.hom g := pullback.lift_snd _ _ _
    have big : IsPullback (m ≫ pullback.snd A.hom g) (pullback.fst B.hom g) g
        (h.left ≫ A.hom) := by
      rw [m2, hw]
      exact (IsPullback.of_hasPullback B.hom g).flip
    have sq : IsPullback m (pullback.fst B.hom g) (pullback.fst A.hom g) h.left :=
      IsPullback.of_right big m1 (IsPullback.of_hasPullback A.hom g).flip
    obtain ⟨w, hw1, -⟩ := Scheme.exists_preimage_of_isPullback sq x' v hv.symm
    exact ⟨(siteMap g).obj V, (siteMap g).map f, w,
      Sieve.image_mem_functorPushforward _ _ hR, hw1⟩

instance : (siteMap g).IsContinuous (J Z) (J Y) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
    (coverPreserving_siteMap g)

/-- `g_*` on étale sheaves. -/
abbrev push : Sh Y ⥤ Sh Z := (siteMap g).sheafPushforwardContinuous _ (J Z) (J Y)
/-- `g^*` on étale sheaves, left adjoint to `push g`. -/
abbrev pull : Sh Z ⥤ Sh Y := (siteMap g).sheafPullback _ (J Z) (J Y)
abbrev adj : pull g ⊣ push g := (siteMap g).sheafAdjunctionContinuous _ (J Z) (J Y)

instance : PreservesFiniteLimits (pull g) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits (siteMap g) AddCommGrpCat.{u + 1}
    (J Z) (J Y)
instance : PreservesFiniteColimits (pull g) :=
  have := (adj g).leftAdjoint_preservesColimits
  inferInstance
instance : (push g).Additive where
  map_add := rfl
instance : (pull g).Additive := (adj g).left_adjoint_additive

/-- The constant sheaf `ℤ`. -/
abbrev ZZ (X : Scheme.{u}) : Sh X :=
  (constantSheaf (J X) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

def topObj (X : Scheme.{u}) : Et X := (up X).obj (Scheme.Etale.mk (𝟙 X))

def isTerminalTop (X : Scheme.{u}) : IsTerminal (topObj X) := by
  have h : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
    IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial)
      (fun V m => by
        apply MorphismProperty.Over.Hom.ext
        have := CategoryTheory.Over.w ((Scheme.Etale.forget X).map m)
        exact (Category.comp_id _).symm.trans this)
  exact h.isTerminalObj (up X)

/-- The comparison `ℤ_Y → g^* ℤ_Z`: the adjoint of the image of the global section `1`. -/
def constMap : ZZ Y ⟶ (pull g).obj (ZZ Z) :=
  let η : ZZ Z ⟶ (push g).obj ((pull g).obj (ZZ Z)) := (adj g).unit.app (ZZ Z)
  let s := (constantSheafAdj (J Z) AddCommGrpCat.{u + 1} (isTerminalTop Z)).homEquiv _ _ η
  have ht : IsTerminal ((siteMap g).obj (topObj Z)) :=
    (isTerminalTop Z).isTerminalObj (siteMap g)
  ((constantSheafAdj (J Y) AddCommGrpCat.{u + 1} (isTerminalTop Y)).homEquiv _ _).symm
    (s ≫ ((pull g).obj (ZZ Z)).obj.map (ht.from (topObj Y)).op)

/-- Sanity check: the comparison `ℤ_Y → g^* ℤ_Z` is an isomorphism (so `pullH` below is not
degenerate through it). -/
lemma isIso_constMap : IsIso (constMap g) := by
  let aZ := constantSheafAdj (J Z) AddCommGrpCat.{u + 1} (isTerminalTop Z)
  let aY := constantSheafAdj (J Y) AddCommGrpCat.{u + 1} (isTerminalTop Y)
  let ht : IsTerminal ((siteMap g).obj (topObj Z)) :=
    (isTerminalTop Z).isTerminalObj (siteMap g)
  let a : topObj Y ⟶ (siteMap g).obj (topObj Z) := ht.from _
  let b : (siteMap g).obj (topObj Z) ⟶ topObj Y := (isTerminalTop Y).from _
  have ab : a ≫ b = 𝟙 _ := (isTerminalTop Y).hom_ext _ _
  have ba : b ≫ a = 𝟙 _ := ht.hom_ext _ _
  let u := aY.homEquiv _ _ (𝟙 (ZZ Y))
  let r : (pull g).obj (ZZ Z) ⟶ ZZ Y :=
    ((adj g).homEquiv _ _).symm ((aZ.homEquiv _ _).symm (u ≫ (ZZ Y).obj.map b.op))
  let s := aZ.homEquiv _ _ ((adj g).unit.app (ZZ Z))
  have hc : aY.homEquiv _ _ (constMap g) = s ≫ ((pull g).obj (ZZ Z)).obj.map a.op :=
    by
    have hc' : constMap g = (aY.homEquiv _ _).symm
        (s ≫ ((pull g).obj (ZZ Z)).obj.map a.op) := rfl
    rw [hc', Equiv.apply_symm_apply]
  have hr : aZ.homEquiv _ _ ((adj g).homEquiv _ _ r) = u ≫ (ZZ Y).obj.map b.op := by
    simp only [r, Equiv.apply_symm_apply]
    rfl
  have hs : s ≫ r.hom.app (op ((siteMap g).obj (topObj Z))) = u ≫ (ZZ Y).obj.map b.op := by
    rw [← hr]
    exact (aZ.homEquiv_naturality_right _ _).symm.trans
      (congrArg _ ((adj g).homEquiv_unit _ _ r).symm)
  refine ⟨r, ?_, ?_⟩
  · apply (aY.homEquiv _ _).injective
    refine (aY.homEquiv_naturality_right _ _).trans ?_
    rw [hc]
    change (s ≫ ((pull g).obj (ZZ Z)).obj.map a.op) ≫ r.hom.app (op (topObj Y)) = u
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (s ≫ ·) (r.hom.naturality a.op)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ZZ Y).obj.map a.op) hs).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp, ← op_comp, ab, op_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  · apply ((adj g).homEquiv _ _).injective
    apply (aZ.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right]
    refine (aZ.homEquiv_naturality_right _ _).trans ?_
    rw [hr]
    change (u ≫ (ZZ Y).obj.map b.op) ≫ (constMap g).hom.app (op ((siteMap g).obj (topObj Z))) = s
    have h1 : u ≫ (constMap g).hom.app (op (topObj Y))
        = s ≫ ((pull g).obj (ZZ Z)).obj.map a.op :=
      ((aY.homEquiv_naturality_right (𝟙 _) (constMap g)).symm.trans
        (congrArg _ (Category.id_comp _))).trans hc
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (u ≫ ·) ((constMap g).hom.naturality b.op)).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ((pull g).obj (ZZ Z)).obj.map b.op) h1).trans ?_)
    have e : ((pull g).obj (ZZ Z)).obj.map a.op ≫ ((pull g).obj (ZZ Z)).obj.map b.op = 𝟙 _ := by
      rw [← Functor.map_comp, ← op_comp, ba, op_id, CategoryTheory.Functor.map_id]
    exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) e).trans (Category.comp_id _))

/-- The map `Hⁿ(Z, G) → Hⁿ(Y, F)` induced by `g : Y ⟶ Z` and `φ : g^* G ⟶ F`. -/
def pullH {G : Sh Z} {F : Sh Y} (φ : (pull g).obj G ⟶ F) (n : ℕ) : Hn Z G n →+ Hn Y F n :=
  ((Abelian.Ext.mk₀ φ).postcomp (ZZ Y) (add_zero n)).comp
    (((Abelian.Ext.mk₀ (constMap g)).precomp ((pull g).obj G) (zero_add n)).comp
      ((pull g).mapExtAddHom (ZZ Z) G n))

/-- The units presheaf map `Γ(U)^× → Γ(U ×_Z Y)^×`. -/
def unitsMap : unitsPresheaf Z ⟶ (siteMap g).op ⋙ unitsPresheaf Y where
  app U := AddCommGrpCat.ofHom
    ((AddEquiv.ulift.symm.toAddMonoidHom.comp
      (MonoidHom.toAdditive (Units.map
        ((pullback.fst ((down Z).obj U.unop).hom g).appTop.hom.toMonoidHom)))).comp
      AddEquiv.ulift.toAddMonoidHom)
  naturality U V f := by
    ext x
    apply ULift.ext
    apply Additive.toMul.injective
    apply Units.ext
    have h : pullback.fst ((down Z).obj V.unop).hom g ≫ ((down Z).map f.unop).left =
        ((down Y).map ((siteMap g).map f.unop)).left ≫ pullback.fst ((down Z).obj U.unop).hom g := by
      exact (pullback.lift_fst _ _ _).symm
    have := congrArg (fun m => m.appTop) h
    simp only [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this _

/-- `g^* 𝔾_{m,Z} → 𝔾_{m,Y}`. -/
def gmMap : (pull g).obj (Gm Z) ⟶ Gm Y :=
  ((adj g).homEquiv _ _).symm
    (((sheafificationAdjunction (J Z) AddCommGrpCat.{u + 1}).homEquiv _ _).symm
      (unitsMap g ≫ Functor.whiskerLeft (siteMap g).op (toSheafify (J Y) (unitsPresheaf Y))))

/-- `g^* μ_{N,Z} → μ_{N,Y}`. -/
def muMap (N : ℕ) : (pull g).obj (mu Z N) ⟶ mu Y N :=
  kernel.lift _ ((pull g).map (kernel.ι _) ≫ gmMap g) (by
    have h : (N • 𝟙 (Gm Z) : Gm Z ⟶ Gm Z) = N • 𝟙 _ := rfl
    have h0 : (pull g).map (kernel.ι (N • 𝟙 (Gm Z))) ≫ (pull g).map (N • 𝟙 (Gm Z)) = 0 := by
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h0
    have h1 : N • (pull g).map (kernel.ι (N • 𝟙 (Gm Z))) = 0 := by
      rw [Preadditive.comp_nsmul, Category.comp_id] at h0
      exact h0
    have h2 : ((pull g).map (kernel.ι (N • 𝟙 (Gm Z))) ≫ gmMap g) ≫ (N • 𝟙 (Gm Y)) = 0 := by
      rw [Preadditive.comp_nsmul, Category.comp_id, ← Preadditive.nsmul_comp, h1, zero_comp]
    exact h2)

end Pullback

/-! ## The Kummer sequence -/

def kummer (Y : Scheme.{u}) (N : ℕ) : ShortComplex (Sh Y) :=
  ShortComplex.mk (kernel.ι (N • 𝟙 (Gm Y))) (N • 𝟙 (Gm Y)) (kernel.condition _)

/-- Over a field in which `N` is nonzero, `N : 𝔾_m → 𝔾_m` is an epimorphism of étale sheaves. -/
lemma epi_nsmul (Y : Scheme.{u}) (N : ℕ) (hN : ∀ V : Y.Etale, ∀ U : V.left.Opens,
    Nonempty U → IsUnit (N : Γ(V.left, U))) (hN0 : N ≠ 0) : Epi (N • 𝟙 (Gm Y)) := by
  let P := unitsPresheaf Y
  let m : P ⟶ P := N • 𝟙 P
  have hm : Presheaf.IsLocallySurjective (J Y) m := by
    refine ⟨fun {U} s => ?_⟩
    rw [mem_J]
    intro x
    let A : Y.Etale := (down Y).obj U
    obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
      (x := x) (U := ⊤) trivial
    let R : CommRingCat.{u} := Γ(A.left, W)
    let a : Rˣ := Units.map (A.left.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom.toMonoidHom
      (Additive.toMul (show ULift (Additive Γ(A.left, ⊤)ˣ) from s).down)
    have hu : IsUnit (N : R) := hN A W ⟨⟨x, hxW⟩⟩
    obtain ⟨c, hc⟩ := hu.exists_left_inv
    let f : Polynomial R := Polynomial.X ^ N - Polynomial.C (a : R)
    have fm : f.Monic := Polynomial.monic_X_pow_sub_C _ hN0
    let Q : StandardEtalePair R :=
      { f := f
        monic_f := fm
        g := 1
        cond := by
          refine ⟨Polynomial.C (c * ↑a⁻¹) * Polynomial.X, - Polynomial.C (↑a⁻¹ : R), 0, ?_⟩
          have hX : (Polynomial.X : Polynomial R) ^ (N - 1) * Polynomial.X = Polynomial.X ^ N :=
            pow_sub_one_mul hN0 _
          have h1 : Polynomial.C c * (N : Polynomial R) = 1 := by
            rw [← map_natCast Polynomial.C, ← map_mul, hc, map_one]
          have h2 : Polynomial.C (↑a⁻¹ : R) * Polynomial.C (a : R) = 1 := by
            rw [← map_mul, Units.inv_mul, map_one]
          simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_C, sub_zero, map_mul, map_natCast, pow_zero]
          linear_combination
            (Polynomial.C (↑a⁻¹ : R) * (Polynomial.X ^ (N - 1) * Polynomial.X)) * h1
            + h2 + Polynomial.C (↑a⁻¹ : R) * hX }
    let B : CommRingCat.{u} := CommRingCat.of Q.Ring
    let φ : R ⟶ B := CommRingCat.ofHom (algebraMap R Q.Ring)
    have hroot : (Q.X : Q.Ring) ^ N = algebraMap R Q.Ring a := by
      have := Q.hasMap_X.1
      simpa [Q, f, sub_eq_zero] using this
    have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R Q.Ring)) := by
      intro p
      have : Nontrivial R := nontrivial_of_ne (0 : R) 1 (fun h => p.isPrime.ne_top
        ((Ideal.eq_top_iff_one _).2 (by rw [← h]; exact zero_mem _)))
      have : Module.Free R (AdjoinRoot f) := fm.free_adjoinRoot
      have : Nontrivial (AdjoinRoot f) := by
        refine Module.nontrivial_of_finrank_pos (R := R) ?_
        rw [(AdjoinRoot.powerBasis' fm).finrank, AdjoinRoot.powerBasis'_dim,
          Polynomial.natDegree_X_pow_sub_C]
        exact Nat.pos_of_ne_zero hN0
      obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
        (A := R) (B := AdjoinRoot f) p
      have hg : IsUnit (AdjoinRoot.mk f Q.g) := by simp [Q]
      let e2 : Localization.Away (AdjoinRoot.mk f Q.g) ≃ₐ[AdjoinRoot f] AdjoinRoot f :=
        (IsLocalization.atUnit (AdjoinRoot f) (Localization.Away (AdjoinRoot.mk f Q.g))
          (AdjoinRoot.mk f Q.g) hg).symm
      let e : Q.Ring ≃ₐ[R] AdjoinRoot f := Q.equivAwayAdjoinRoot.trans (e2.restrictScalars R)
      refine ⟨PrimeSpectrum.comap e.toRingEquiv.toRingHom q, ?_⟩
      rw [← hq, ← PrimeSpectrum.comap_comp_apply]
      exact congrArg (fun ψ => PrimeSpectrum.comap ψ q)
        (show e.toRingEquiv.toRingHom.comp (algebraMap R Q.Ring) = algebraMap R (AdjoinRoot f)
          from e.toAlgHom.comp_algebraMap)
    have hφ : Etale (Spec.map φ) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale R Q.Ring)
    let j : Spec B ⟶ A.left := Spec.map φ ≫ hW.fromSpec
    have : Etale j := inferInstance
    let V : Y.Etale := Scheme.Etale.mk (j ≫ A.hom)
    let h : V ⟶ A := MorphismProperty.Over.homMk j (by rfl) trivial
    let V' : Et Y := (up Y).obj V
    let h' : V' ⟶ U := (up Y).map h
    obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum R, hW.fromSpec p = x := by
      have : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hxW
      exact this
    obtain ⟨q, hq⟩ := hsurj p
    have hjq : j q = x := by
      rw [← hp, ← hq]; rfl
    refine ⟨V', h', q, ?_, hjq⟩
    let r : Γ(Spec B, ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso B).inv.hom.toMonoidHom
        (IsUnit.unit (a := (Q.X : Q.Ring)) ((isUnit_pow_iff hN0).1
          (hroot ▸ a.isUnit.map (algebraMap R Q.Ring))))
    refine ⟨show ULift (Additive Γ(Spec B, ⊤)ˣ) from ULift.up (Additive.ofMul r), ?_⟩
    change N • (show ULift.{u+1} (Additive Γ(Spec B, ⊤)ˣ) from ULift.up (Additive.ofMul r)) =
      ULift.up (Additive.ofMul (Units.map j.appTop.hom.toMonoidHom
        (Additive.toMul (show ULift (Additive Γ(A.left, ⊤)ˣ) from s).down)))
    apply ULift.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [ULift.smul_down, toMul_nsmul, Units.val_pow_eq_pow_val]
    change (((Scheme.ΓSpecIso B).inv.hom (Q.X : Q.Ring)) ^ N) = j.appTop.hom _
    rw [← map_pow, hroot]
    have key : (A.left.presheaf.map (homOfLE le_top : W ⟶ ⊤).op) ≫ φ ≫ (Scheme.ΓSpecIso B).inv
        = j.appTop := by
      have h1 : hW.fromSpec.appTop = A.left.presheaf.map (homOfLE le_top : W ⟶ ⊤).op ≫
          (Scheme.ΓSpecIso R).inv := by
        refine (hW.fromSpec_app_of_le ⊤ le_top).trans ?_
        exact (congrArg (fun m => _ ≫ _ ≫ m) ((Spec R).presheaf.map_id _)).trans
          (by rw [Category.comp_id])
      rw [Scheme.ΓSpecIso_inv_naturality]
      simp only [j, Scheme.Hom.comp_appTop]
      rw [h1, Category.assoc]
    exact ConcreteCategory.congr_hom key _
  have : Sheaf.IsLocallySurjective ((presheafToSheaf (J Y) AddCommGrpCat.{u+1}).map m) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff (J Y) m).2 hm
  have e : (presheafToSheaf (J Y) AddCommGrpCat.{u+1}).map m = N • 𝟙 (Gm Y) := by
    simp only [m, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  rw [← e]
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u+1} _).1 this

/-- The Kummer sequence `0 → μ_N → 𝔾_m → 𝔾_m → 0` is short exact on a scheme over a field `K`
in which `N ≠ 0`. -/
lemma kummer_shortExact (Y : Scheme.{u}) (K : Type u) [Field K] (s : Y ⟶ Spec (.of K))
    (N : ℕ) (hN : (N : K) ≠ 0) : (kummer Y N).ShortExact := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : Mono (kummer Y N).f := inferInstanceAs (Mono (kernel.ι (N • 𝟙 (Gm Y))))
  have : Epi (kummer Y N).g := by
    refine epi_nsmul Y N (fun V U _ => ?_) hN0
    let φ : K →+* Γ(V.left, U) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (V.hom ≫ s).appLE ⊤ U le_top).hom
    have := (IsUnit.mk0 (N : K) hN).map φ
    rwa [map_natCast] at this
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

/-! ## Change of level `μ_{ℓ^{n+1}} → μ_{ℓ^n}` -/

def trans (Y : Scheme.{u}) (ℓ n : ℕ) : mu Y (ℓ ^ (n + 1)) ⟶ mu Y (ℓ ^ n) :=
  kernel.lift _ (ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y))) (by
    have h : ℓ ^ (n + 1) • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y)) = 0 := by
      have := kernel.condition (ℓ ^ (n + 1) • 𝟙 (Gm Y))
      rwa [Preadditive.comp_nsmul, Category.comp_id] at this
    rw [Preadditive.comp_nsmul, Category.comp_id]
    exact (smul_smul _ _ _).trans ((congrArg (· • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y)))
      (pow_succ ℓ n).symm).trans h))

lemma trans_ι (Y : Scheme.{u}) (ℓ n : ℕ) :
    trans Y ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm Y)) = ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y)) :=
  kernel.lift_ι _ _ _

lemma muMap_ι {Y Z : Scheme.{u}} (g : Y ⟶ Z) (N : ℕ) :
    muMap g N ≫ kernel.ι (N • 𝟙 (Gm Y)) = (pull g).map (kernel.ι (N • 𝟙 (Gm Z))) ≫ gmMap g :=
  kernel.lift_ι _ _ _

/-- `g^*` of the change of level is the change of level. -/
lemma muMap_trans {Y Z : Scheme.{u}} (g : Y ⟶ Z) (ℓ n : ℕ) :
    (pull g).map (trans Z ℓ n) ≫ muMap g (ℓ ^ n) = muMap g (ℓ ^ (n + 1)) ≫ trans Y ℓ n := by
  refine (cancel_mono (kernel.ι (ℓ ^ n • 𝟙 (Gm Y)))).1 ?_
  have h1 : (pull g).map (trans Z ℓ n) ≫ (pull g).map (kernel.ι (ℓ ^ n • 𝟙 (Gm Z)))
      = ℓ • (pull g).map (kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Z))) := by
    rw [← Functor.map_comp]
    exact (congrArg (pull g).map (trans_ι Z ℓ n)).trans (Functor.map_nsmul _)
  have s1 := (Category.assoc ((pull g).map (trans Z ℓ n)) (muMap g (ℓ ^ n))
    (kernel.ι (ℓ ^ n • 𝟙 (Gm Y)))).trans (congrArg ((pull g).map (trans Z ℓ n) ≫ ·) (muMap_ι g _))
  have s2 := s1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ gmMap g) h1))
  have s3 := s2.trans (Preadditive.nsmul_comp _ _ _)
  have s4 := s3.trans ((congrArg (ℓ • ·) (muMap_ι g _).symm).trans
    (Preadditive.comp_nsmul _ _ _).symm)
  exact s4.trans ((congrArg (muMap g (ℓ ^ (n + 1)) ≫ ·) (trans_ι Y ℓ n).symm).trans
    (Category.assoc _ _ _).symm)

/-- `pullH` is natural in the coefficient sheaves. -/
lemma pullH_natural {Y Z : Scheme.{u}} (g : Y ⟶ Z) {G G' : Sh Z} {F F' : Sh Y}
    (φ : (pull g).obj G ⟶ F) (φ' : (pull g).obj G' ⟶ F') (t : G ⟶ G') (t' : F ⟶ F')
    (h : (pull g).map t ≫ φ' = φ ≫ t') (n : ℕ) (x : Hn Z G n) :
    pullH g φ' n (Sheaf.H.map t n x) = Sheaf.H.map t' n (pullH g φ n x) := by
  change ((Abelian.Ext.mk₀ (constMap g)).comp
      ((x.comp (Abelian.Ext.mk₀ t) (add_zero n)).mapExactFunctor (pull g)) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ') (add_zero n)
    = (((Abelian.Ext.mk₀ (constMap g)).comp (x.mapExactFunctor (pull g)) (zero_add n)).comp
        (Abelian.Ext.mk₀ φ) (add_zero n)).comp (Abelian.Ext.mk₀ t') (add_zero n)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  simp only [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀]
  rw [h]

/-! ## `H²(X_k̄, ℤ_ℓ(1))` as an inverse limit -/

section Limit

variable (Y : Scheme.{u}) (ℓ : ℕ)

/-- `H²(Y_et, μ_{ℓ^n})`. -/
abbrev H2 (n : ℕ) : Type (u + 1) := Hn Y (mu Y (ℓ ^ n)) 2

lemma H2_torsion (n : ℕ) (x : H2 Y ℓ n) : ℓ ^ n • x = 0 := by
  let e : (mu Y (ℓ ^ n) ⟶ mu Y (ℓ ^ n)) →+ H2 Y ℓ n :=
    AddMonoidHom.mk' (fun f => Sheaf.H.map f 2 x) (fun f g => Sheaf.H.map_add_apply f g x)
  have h : ℓ ^ n • 𝟙 (mu Y (ℓ ^ n)) = 0 := by
    refine (cancel_mono (kernel.ι (ℓ ^ n • 𝟙 (Gm Y)))).1 ?_
    have := kernel.condition (ℓ ^ n • 𝟙 (Gm Y))
    rw [Preadditive.comp_nsmul, Category.comp_id] at this
    refine (Preadditive.nsmul_comp _ _ _).trans ?_
    exact ((congrArg (ℓ ^ n • ·) (Category.id_comp _)).trans this).trans zero_comp.symm
  have h1 : e (𝟙 _) = x := Sheaf.H.map_id_apply x
  calc ℓ ^ n • x = e (ℓ ^ n • 𝟙 _) := by rw [map_nsmul, h1]
    _ = 0 := by rw [h, map_zero]

instance (n : ℕ) : Module (ZMod (ℓ ^ n)) (H2 Y ℓ n) :=
  AddCommGroup.zmodModule (H2_torsion Y ℓ n)

variable [Fact ℓ.Prime]

instance (n : ℕ) : Module ℤ_[ℓ] (H2 Y ℓ n) :=
  Module.compHom (H2 Y ℓ n) (PadicInt.toZModPow (p := ℓ) n)

lemma smul_eq_val (n : ℕ) (z : ℤ_[ℓ]) (x : H2 Y ℓ n) :
    z • x = (PadicInt.toZModPow n z).val • x := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  change (PadicInt.toZModPow n z : ZMod (ℓ ^ n)) • x = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n z)]
  rw [Nat.cast_smul_eq_nsmul]

/-- `H²(Y, ℤ_ℓ(1)) = lim_n H²(Y, μ_{ℓ^n})`, a `ℤ_ℓ`-submodule of the product. -/
def Tl : Submodule ℤ_[ℓ] (∀ n, H2 Y ℓ n) where
  carrier := { a | ∀ n, Sheaf.H.map (trans Y ℓ n) 2 (a (n + 1)) = a n }
  zero_mem' n := map_zero _
  add_mem' ha hb n := by
    simp only [Pi.add_apply, map_add, ha n, hb n]
  smul_mem' z a ha n := by
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    simp only [Pi.smul_apply, smul_eq_val, map_nsmul, ha n]
    rw [← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n)), ← Nat.cast_smul_eq_nsmul (ZMod (ℓ ^ n))]
    congr 1
    rw [ZMod.natCast_zmod_val, ZMod.natCast_val]
    exact PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) z

end Limit

/-! ## Base change to `k̄`, Galois action, cycle class map -/

section Cycle

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]

/-- `X_k̄ = X ×_{Spec k} Spec K`. -/
abbrev Xbar : Scheme.{u} := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- The action of `σ ∈ Gal(K/k)` on `X_K` through the second factor. -/
def conj (σ : K ≃ₐ[k] K) : Xbar f K ⟶ Xbar f K :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K))) (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : (σ : K →+* K).comp (algebraMap k K) = algebraMap k K := by
        ext x; exact σ.commutes x
      rw [this]
      exact pullback.condition)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The action of `σ` on `H²(X_K, μ_{ℓⁿ})`: pullback along `conj σ`. -/
def galLevel (σ : K ≃ₐ[k] K) (n : ℕ) : H2 (Xbar f K) ℓ n →+ H2 (Xbar f K) ℓ n :=
  pullH (conj f K σ) (muMap (conj f K σ) (ℓ ^ n)) 2

lemma galLevel_trans (σ : K ≃ₐ[k] K) (n : ℕ) (a : H2 (Xbar f K) ℓ (n + 1)) :
    Sheaf.H.map (trans (Xbar f K) ℓ n) 2 (galLevel f K ℓ σ (n + 1) a) =
      galLevel f K ℓ σ n (Sheaf.H.map (trans (Xbar f K) ℓ n) 2 a) :=
  (pullH_natural (conj f K σ) (muMap (conj f K σ) (ℓ ^ (n + 1))) (muMap (conj f K σ) (ℓ ^ n))
    (trans (Xbar f K) ℓ n) (trans (Xbar f K) ℓ n) (muMap_trans (conj f K σ) ℓ n) 2 a).symm

lemma galLevel_smul (σ : K ≃ₐ[k] K) (n : ℕ) (z : ℤ_[ℓ]) (a : H2 (Xbar f K) ℓ n) :
    galLevel f K ℓ σ n (z • a) = z • galLevel f K ℓ σ n a := by
  rw [smul_eq_val, smul_eq_val, map_nsmul]

/-- `galLevel` as a `ℤ_ℓ`-linear map. -/
def galLin (σ : K ≃ₐ[k] K) (n : ℕ) : H2 (Xbar f K) ℓ n →ₗ[ℤ_[ℓ]] H2 (Xbar f K) ℓ n where
  toFun := galLevel f K ℓ σ n
  map_add' := map_add (galLevel f K ℓ σ n)
  map_smul' := galLevel_smul f K ℓ σ n

/-- The action on the product `∏ₙ H²(X_K, μ_{ℓⁿ})`. -/
def galPi (σ : K ≃ₐ[k] K) :
    (∀ n, H2 (Xbar f K) ℓ n) →ₗ[ℤ_[ℓ]] (∀ n, H2 (Xbar f K) ℓ n) :=
  LinearMap.pi fun n => (galLin f K ℓ σ n).comp (LinearMap.proj n)

lemma galPi_mem (σ : K ≃ₐ[k] K) (a : ∀ n, H2 (Xbar f K) ℓ n) (ha : a ∈ Tl (Xbar f K) ℓ) :
    galPi f K ℓ σ a ∈ Tl (Xbar f K) ℓ := fun n =>
  (galLevel_trans f K ℓ σ n (a (n + 1))).trans (congrArg (galLevel f K ℓ σ n) (ha n))

/-- The Galois action on `H²(X_K, ℤ_ℓ(1))`. -/
def gal (σ : K ≃ₐ[k] K) : Tl (Xbar f K) ℓ →ₗ[ℤ_[ℓ]] Tl (Xbar f K) ℓ :=
  (galPi f K ℓ σ).restrict (galPi_mem f K ℓ σ)

/-- `Pic(X) = H¹(X_et, 𝔾_m)`. -/
abbrev Pic (X : Scheme.{u}) : Type (u + 1) := Hn X (Gm X) 1

/-- Pullback `Pic(X) → Pic(X_K)`. -/
def picBar : Pic X →+ Pic (Xbar f K) :=
  pullH (pullback.fst f _) (gmMap (pullback.fst f _)) 1

variable (hℓ : (ℓ : k) ≠ 0)

include f hℓ in
lemma kummerBar (n : ℕ) : (kummer (Xbar f K) (ℓ ^ n)).ShortExact := by
  refine kummer_shortExact _ K (pullback.snd f _) _ ?_
  rw [Nat.cast_pow]
  refine pow_ne_zero _ ?_
  rw [← map_natCast (algebraMap k K)]
  exact (map_ne_zero _).2 hℓ

/-- The Kummer boundary `H¹(X_K, 𝔾_m) → H²(X_K, μ_{ℓ^n})`. -/
def delta (n : ℕ) : Pic (Xbar f K) →+ H2 (Xbar f K) ℓ n :=
  (kummerBar f K ℓ hℓ n).extClass.postcomp (ZZ (Xbar f K)) (rfl : 1 + 1 = 2)

lemma delta_trans (n : ℕ) (x : Pic (Xbar f K)) :
    Sheaf.H.map (trans (Xbar f K) ℓ n) 2 (delta f K ℓ hℓ (n + 1) x) = delta f K ℓ hℓ n x := by
  let Y := Xbar f K
  let φ : kummer Y (ℓ ^ (n + 1)) ⟶ kummer Y (ℓ ^ n) :=
    { τ₁ := trans Y ℓ n
      τ₂ := ℓ • 𝟙 (Gm Y)
      τ₃ := 𝟙 (Gm Y)
      comm₁₂ := by
        change trans Y ℓ n ≫ kernel.ι _ = kernel.ι _ ≫ (ℓ • 𝟙 (Gm Y))
        rw [trans_ι, Preadditive.comp_nsmul, Category.comp_id]
      comm₂₃ := by
        change (ℓ • 𝟙 (Gm Y)) ≫ (ℓ ^ n • 𝟙 (Gm Y)) = (ℓ ^ (n + 1) • 𝟙 (Gm Y)) ≫ 𝟙 (Gm Y)
        rw [Category.comp_id, Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_succ'] }
  have h := ShortComplex.ShortExact.extClass_naturality (kummerBar f K ℓ hℓ (n + 1))
    (kummerBar f K ℓ hℓ n) φ
  have h' : (kummerBar f K ℓ hℓ (n + 1)).extClass.comp (Abelian.Ext.mk₀ (trans Y ℓ n))
      (add_zero 1) = (kummerBar f K ℓ hℓ n).extClass :=
    h.trans (Abelian.Ext.mk₀_id_comp _)
  change (x.comp (kummerBar f K ℓ hℓ (n + 1)).extClass (rfl : 1 + 1 = 2)).comp
      (Abelian.Ext.mk₀ (trans Y ℓ n)) (add_zero 2)
    = x.comp (kummerBar f K ℓ hℓ n).extClass (rfl : 1 + 1 = 2)
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun e => x.comp e (rfl : 1 + 1 = 2)) h'

/-- The cycle class map `Pic(X) → H²(X_K, ℤ_ℓ(1))`. -/
def cl : Pic X →+ Tl (Xbar f K) ℓ :=
  AddMonoidHom.codRestrict
    (AddMonoidHom.pi fun n => (delta f K ℓ hℓ n).comp (picBar f K))
    (Tl (Xbar f K) ℓ) (fun L n => delta_trans f K ℓ hℓ n (picBar f K L))

/-- `Pic(X) ⊗ ℤ_ℓ → H²(X_K, ℤ_ℓ(1))`. -/
def clZ : ℤ_[ℓ] ⊗[ℤ] Pic X →ₗ[ℤ_[ℓ]] Tl (Xbar f K) ℓ :=
  LinearMap.liftBaseChange ℤ_[ℓ] (cl f K ℓ hℓ).toIntLinearMap

/-- `Pic(X) ⊗ ℚ_ℓ → H²(X_K, ℚ_ℓ(1)) = ℚ_ℓ ⊗_{ℤ_ℓ} H²(X_K, ℤ_ℓ(1))`. -/
def clQ : ℚ_[ℓ] ⊗[ℤ] Pic X →ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] Tl (Xbar f K) ℓ :=
  LinearMap.liftBaseChange ℚ_[ℓ]
    ((TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (Tl (Xbar f K) ℓ) 1).toAddMonoidHom.comp
      (cl f K ℓ hℓ)).toIntLinearMap

end Cycle

/-! ## Smooth projective surfaces and the two claims -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℙⁿ_k = Proj k[x₀, …, xₙ]`. -/
def PP (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The structure morphism `ℙⁿ_k → Spec k`. -/
def PPstr (k : Type u) [Field k] (n : ℕ) : PP k n ⟶ Spec (.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

/-- `f` is projective: it factors through a closed immersion into some `ℙⁿ_k` over `k`. -/
def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ PP k n), IsClosedImmersion i ∧ i ≫ PPstr k n = f

theorem reading_tate_rational
    (k : Type u) [Field k] [Finite k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (hf : IsProjectiveOver f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K] :
    Set.range (clQ f K ℓ hℓ) =
      { v | ∀ σ : K ≃ₐ[k] K, (gal f K ℓ σ).baseChange ℚ_[ℓ] v = v } :=
  sorry

theorem reading_tate_integral
    (k : Type u) [Field k] [Finite k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (hf : IsProjectiveOver f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K] :
    Set.range (clZ f K ℓ hℓ) = { a | ∀ σ : K ≃ₐ[k] K, gal f K ℓ σ a = a } :=
  sorry

end

end ReaderTateB

/-!
## Choices, and why the two claims are not trivially true

**Surface.** `f : X ⟶ Spec k` with `SmoothOfRelativeDimension 2 f` and `IsProjectiveOver f`: a closed
immersion `X ⟶ ℙⁿ_k = Proj k[x₀,…,xₙ]` over `k`. Mathlib has no projective morphisms, so this is
written by hand (properness follows and is not listed). "Dimension 2" is relative dimension 2, so `X`
is smooth of pure dimension 2. Geometric connectedness is NOT required: the textbook statement for a
disconnected or non-geometrically-connected `X` follows from the geometrically integral case (split
into components; Weil restriction of `H²` is an induced module), and leaving the hypothesis out covers
every smooth projective `X/k` of dimension 2. The empty scheme is admitted and is a trivial instance.

**Étale site.** Mathlib's `Scheme.smallEtaleTopology`, on the same category with hom-sets lifted to
`u+1` (`Et Y`), sheaves valued in `AddCommGrpCat.{u+1}`. The universe lift is there only so that the
pullback of sheaves (a left Kan extension over this large category) exists. Sheaf cohomology is
universe-independent mathematically; the file does not prove that comparison.

**Cohomology, `Pic`, `μ_N`.** `Hⁿ` is Mathlib's `Sheaf.H` (Ext from the constant sheaf `ℤ`).
`𝔾_m` is the sheafification of `U ↦ Γ(U,𝒪)^×` (that presheaf is already a sheaf, so nothing changes).
`Pic(X) = H¹(X_et, 𝔾_m)`; its comparison with invertible sheaves (Hilbert 90) is not formalized.
`μ_N = ker(N : 𝔾_m → 𝔾_m)`.

**Limit, twist, `⊗ℚ_ℓ`.** `Tl = H²(X_K, ℤ_ℓ(1))` is the submodule of compatible families in
`∏ₙ H²(X_K, μ_{ℓⁿ})` with transitions induced by `x ↦ x^ℓ`. The twist is in the coefficients
`μ_{ℓⁿ}`. `ℤ_ℓ` acts on level `n` through `PadicInt.toZModPow n` (`H2_torsion` is proved).
`H²(ℚ_ℓ(1)) = ℚ_ℓ ⊗_{ℤ_ℓ} Tl`.

**Galois action.** `σ ∈ Gal(K/k) = K ≃ₐ[k] K` gives `conj σ = (id_X, Spec σ)` on `X_K`; the action is
pullback along it (pull back sheaves, then `σ^*μ → μ`). Pullback reverses composition, which does not
matter for invariants. Invariants: `gal σ a = a` for all `σ` (in the rational case `id_{ℚ_ℓ} ⊗ gal σ`).

**Cycle class map.** Pull `L ∈ Pic X` back to `Pic X_K`, apply the Kummer boundary on `X_K`
(composition with the extension class of `0 → μ_{ℓⁿ} → 𝔾_m → 𝔾_m → 0`), take the family over `n`,
extend linearly. This equals "boundary on `X`, then pull back" by naturality of the boundary.
Exactness of the Kummer sequence is proved (`kummer_shortExact`), not assumed.

**Form of the claims.** `range c = invariants`: the inclusion `⊇` is surjectivity (the conjecture);
`⊆` is the standard fact that cycle classes are invariant, which the word "map into the invariants"
asserts. Both are part of the statement, both are under `sorry`.

**Quantifiers.** Every universe `u`, finite field `k : Type u`, `X`, `f` as above, prime `ℓ` with
`(ℓ : k) ≠ 0`, and every algebraic closure `K : Type u` of `k` (`IsAlgClosure k K`).

**Junk values.**
* `ℓ = char k` is excluded by `hℓ`; `ℓ` is prime through `Fact`.
* `K` is an algebraic closure, not an arbitrary extension.
* `cl`, `gal` both go through `pullH`. Were `pullH` zero by construction, `gal = 0` would make the
  invariants `{0}` and `cl = 0` would make both claims trivially true. It is not: `pullH` is Mathlib's
  map on `Ext` induced by the exact functor `g^*`, pre- and post-composed with `constMap` (proved an
  isomorphism, `isIso_constMap`) and the coefficient map induced by pulling back units. That `pullH`
  along the identity is the identity is NOT proved here.
* `Tl`, `Pic` are Ext groups of the actual sheaves in an abelian category with enough injectives
  (`HasExt` comes from Grothendieck abelianness), so they are not zero or subsingletons by a default.
* Not proved in this file: that the class of surfaces is nonempty (mathematically `ℙ²_k` belongs to it),
  that some `H²` is nonzero (mathematically `H²(ℙ²_K, ℤ_ℓ(1)) ≅ ℤ_ℓ`), and that `gal` is a group
  action (`gal 1 = id` is not proved).
-/
