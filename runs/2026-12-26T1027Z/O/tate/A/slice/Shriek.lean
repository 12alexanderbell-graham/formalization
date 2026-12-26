import Mathlib

/-!
# Extension by zero along a slice, and `Ext` from a representable (run 2026-12-26T1027Z)

A general tool, Mathlib only. Piece (a2) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176 TateDivisorsSurface,
blind reader A, who computes `Hⁿ(U, F)` as `Extⁿ(ℤ[h_U]^sh, F)` on the big étale site). For a site `(C, J)` and
`U : C`, with `j = Over.forget U : Over U ⥤ C`:

* `eFun U A : ((Over U)ᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A)`, the presheaf extension by zero, explicitly
  `(eFun P)(V) = ∐_{φ : V ⟶ U} P(V, φ)`, with **`eAdj : eFun U A ⊣ (whiskeringLeft _ _ A).obj j.op`**;
* **`eFun` preserves finite limits** when finite limits commute with coproducts of size `v` in `A` (AB4);
* `jShriek J U A := sheafToPresheaf ⋙ eFun ⋙ presheafToSheaf`, with **`jAdj : jShriek ⊣ J.overPullback A U`**,
  and both functors exact (`PreservesFiniteLimits`, `PreservesFiniteColimits`) for `A = AddCommGrpCat`;
* **`extShriekEquiv`**: `Ext (jShriek X) F n ≃+ Ext X (F.over U) n` (Mathlib's `Adjunction.extEquiv`).

This is the content of Mathlib's TODO in `Sites/SheafCohomology/Basic.lean` ("if `U : C`, define an isomorphism
`(F.cohomologyPresheaf n).obj (op U) ≃+ Sheaf.H (F.over U) n`"); the identification of `jShriek` of the constant
sheaf with the free sheaf on `yoneda U` is in `ShriekFree.lean`.
-/

open CategoryTheory Limits Opposite Abelian

universe w' w v u u'

set_option backward.isDefEq.respectTransparency false

namespace SliceShriek

noncomputable section

variable {C : Type u} [Category.{v} C] (U : C)

section Presheaf

variable {A : Type u'} [Category.{w} A] [HasCoproducts.{v} A]

/-- The index functor `φ ↦ (V, φ)` of the coproduct `∐_{φ : V ⟶ U} P(V, φ)`. -/
abbrev idx (V : C) : Discrete (V ⟶ U) ⥤ (Over U)ᵒᵖ := Discrete.functor (fun φ => op (Over.mk φ))

/-- The map `(V', g ≫ φ) ⟶ (V, φ)` over `U` given by `g`. -/
abbrev hm {V' V : C} (g : V' ⟶ V) (φ : V ⟶ U) : Over.mk (g ≫ φ) ⟶ Over.mk φ := Over.homMk g rfl

variable {U}

/-- `(eFun P)(V) = ∐_{φ : V ⟶ U} P(V, φ)`. -/
abbrev eOb (P : (Over U)ᵒᵖ ⥤ A) (V : C) : A := colimit (idx U V ⋙ P)

/-- The restriction maps of `eFun P` along `g : V' ⟶ V`. -/
def eMap (P : (Over U)ᵒᵖ ⥤ A) {V' V : C} (g : V' ⟶ V) : eOb P V ⟶ eOb P V' :=
  colimit.desc (idx U V ⋙ P)
    { pt := eOb P V'
      ι := Discrete.natTrans (fun φ => P.map (hm U g φ.as).op ≫ colimit.ι (idx U V' ⋙ P) ⟨g ≫ φ.as⟩) }

@[reassoc (attr := simp)]
lemma ι_eMap (P : (Over U)ᵒᵖ ⥤ A) {V' V : C} (g : V' ⟶ V) (φ : V ⟶ U) :
    colimit.ι (idx U V ⋙ P) ⟨φ⟩ ≫ eMap P g =
      P.map (hm U g φ).op ≫ colimit.ι (idx U V' ⋙ P) ⟨g ≫ φ⟩ := by
  simp [eMap]

/-- **The key identity**: any `k : (V', ψ) ⟶ (V, φ)` over `U` with underlying map `g` acts on the summand of `φ`
as `eMap g`. -/
lemma map_ι_eq (P : (Over U)ᵒᵖ ⥤ A) {V' V : C} (g : V' ⟶ V) (φ : V ⟶ U) (ψ : V' ⟶ U)
    (k : Over.mk ψ ⟶ Over.mk φ) (hk : k.left = g) :
    P.map k.op ≫ colimit.ι (idx U V' ⋙ P) ⟨ψ⟩ = colimit.ι (idx U V ⋙ P) ⟨φ⟩ ≫ eMap P g := by
  have h : ψ = g ≫ φ := by rw [← hk]; exact (Over.w k).symm
  subst h
  have hk' : k = hm U g φ := by ext; simpa using hk
  subst hk'
  rw [ι_eMap]

lemma eMap_id (P : (Over U)ᵒᵖ ⥤ A) (V : C) : eMap P (𝟙 V) = 𝟙 _ := by
  refine colimit.hom_ext (fun ⟨φ⟩ => ?_)
  rw [← map_ι_eq P (𝟙 V) φ φ (𝟙 _) rfl, Category.comp_id, op_id, P.map_id, Category.id_comp]

lemma eMap_comp (P : (Over U)ᵒᵖ ⥤ A) {V'' V' V : C} (g : V' ⟶ V) (h : V'' ⟶ V') :
    eMap P (h ≫ g) = eMap P g ≫ eMap P h := by
  refine colimit.hom_ext (fun ⟨φ⟩ => ?_)
  rw [ι_eMap_assoc, ← map_ι_eq P h (g ≫ φ) ((h ≫ g) ≫ φ) (Over.homMk h (by simp)) rfl,
    ← map_ι_eq P (h ≫ g) φ ((h ≫ g) ≫ φ) (hm U (h ≫ g) φ) rfl, ← Category.assoc, ← P.map_comp]
  rfl

/-- The presheaf `V ↦ ∐_{φ : V ⟶ U} P(V, φ)`. -/
@[simps]
def eObj (P : (Over U)ᵒᵖ ⥤ A) : Cᵒᵖ ⥤ A where
  obj V := eOb P V.unop
  map g := eMap P g.unop
  map_id V := eMap_id P V.unop
  map_comp g h := eMap_comp P g.unop h.unop


lemma eMap_nat {P Q : (Over U)ᵒᵖ ⥤ A} (α : P ⟶ Q) {V' V : C} (g : V' ⟶ V) :
    eMap P g ≫ colimMap (Functor.whiskerLeft (idx U V') α) =
      colimMap (Functor.whiskerLeft (idx U V) α) ≫ eMap Q g := by
  refine colimit.hom_ext (fun ⟨φ⟩ => ?_)
  rw [ι_eMap_assoc, ι_colimMap, ι_colimMap_assoc, ι_eMap, Functor.whiskerLeft_app, Functor.whiskerLeft_app,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (idx U V' ⋙ Q) ⟨g ≫ φ⟩) (α.naturality (hm U g φ).op)

variable (U A)

/-- **The presheaf extension by zero** along `Over.forget U`. -/
@[simps]
def eFun : ((Over U)ᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ A) where
  obj P := eObj P
  map α :=
    { app V := colimMap (Functor.whiskerLeft (idx U V.unop) α)
      naturality V V' g := eMap_nat α g.unop }
  map_id P := by
    ext V
    exact colimit.hom_ext (fun ⟨φ⟩ => by rw [ι_colimMap]; simp; exact (Category.comp_id _).symm)
  map_comp α β := by
    ext V
    exact colimit.hom_ext (fun ⟨φ⟩ => by
      rw [NatTrans.comp_app, ι_colimMap, ι_colimMap_assoc, ι_colimMap]; simp)

/-- Restriction of presheaves along `Over.forget U`. -/
abbrev res : (Cᵒᵖ ⥤ A) ⥤ ((Over U)ᵒᵖ ⥤ A) := (Functor.whiskeringLeft _ _ A).obj (Over.forget U).op

variable {U A}

/-- The bijection `(eFun P ⟶ Q) ≃ (P ⟶ res Q)`. -/
def eHomEquiv (P : (Over U)ᵒᵖ ⥤ A) (Q : Cᵒᵖ ⥤ A) : ((eFun U A).obj P ⟶ Q) ≃ (P ⟶ (res U A).obj Q) where
  toFun α :=
    { app W := colimit.ι (idx U W.unop.left ⋙ P) ⟨W.unop.hom⟩ ≫ α.app (op W.unop.left)
      naturality W W' f := by
        have := map_ι_eq P f.unop.left W.unop.hom W'.unop.hom f.unop rfl
        dsimp at this ⊢
        rw [← Category.assoc, this, Category.assoc, Category.assoc]
        exact congrArg (colimit.ι (idx U W.unop.left ⋙ P) ⟨W.unop.hom⟩ ≫ ·) (α.naturality f.unop.left.op) }
  invFun β :=
    { app V := colimit.desc (idx U V.unop ⋙ P)
        { pt := Q.obj V
          ι := Discrete.natTrans (fun φ => β.app (op (Over.mk φ.as))) }
      naturality V V' g := colimit.hom_ext (fun ⟨φ⟩ => by
        show colimit.ι _ _ ≫ eMap P g.unop ≫ _ = _
        rw [ι_eMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
        exact β.naturality (hm U g.unop φ).op) }
  left_inv α := by
    ext V
    exact colimit.hom_ext (fun ⟨φ⟩ => by simp)
  right_inv β := by
    ext W
    simp
    rfl

/-- **The adjunction `eFun U A ⊣ res U A`.** -/
def eAdj : eFun U A ⊣ res U A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := eHomEquiv
      homEquiv_naturality_left_symm f g := by
        ext V
        exact colimit.hom_ext (fun ⟨φ⟩ => by simp [eHomEquiv])
      homEquiv_naturality_right f g := by
        ext W
        simp [eHomEquiv] }

variable (U A)

/-- The functor `P ↦ ∐_{φ : V ⟶ U} P(V, φ)` for one `V`. -/
abbrev colimAt (V : C) : ((Over U)ᵒᵖ ⥤ A) ⥤ A := (Functor.whiskeringLeft _ _ A).obj (idx U V) ⋙ colim

/-- `eFun` followed by evaluation at `V` is `colimAt V`. -/
def evalIso (V : C) : eFun U A ⋙ (evaluation Cᵒᵖ A).obj (op V) ≅ colimAt U A V :=
  NatIso.ofComponents (fun P => Iso.refl _) (fun α => by simp)

/-- **`eFun` preserves finite limits** when coproducts indexed by the hom types of `C` are exact in `A`. -/
theorem preservesFiniteLimits_eFun [HasFiniteLimits A] [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) A] :
    PreservesFiniteLimits (eFun U A) := by
  apply preservesFiniteLimits_of_evaluation
  intro V
  have : PreservesFiniteLimits (colimAt U A V.unop) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (evalIso U A V.unop).symm

end Presheaf

section Sheaf

variable (J : GrothendieckTopology C) (A : Type u') [Category.{w} A] [HasCoproducts.{v} A] [HasWeakSheafify J A]

/-- **Extension by zero of sheaves** along `Over.forget U`: `jShriek X = (V ↦ ∐_{φ : V ⟶ U} X(V, φ))^sh`. -/
abbrev jShriek : Sheaf (J.over U) A ⥤ Sheaf J A :=
  sheafToPresheaf (J.over U) A ⋙ eFun U A ⋙ presheafToSheaf J A

/-- **`jShriek ⊣ restriction`** (the restriction is Mathlib's `J.overPullback A U`, `F ↦ F.over U`). -/
def jAdj : jShriek U J A ⊣ J.overPullback A U :=
  ((eAdj (U := U) (A := A)).comp (sheafificationAdjunction J A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (J.over U) A) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- `jShriek` preserves finite limits when `A`'s coproducts indexed by hom types are exact. -/
instance preservesFiniteLimits_jShriek [HasSheafify J A] [HasFiniteLimits A]
    [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) A] : PreservesFiniteLimits (jShriek U J A) := by
  have := preservesFiniteLimits_eFun U A
  have : PreservesFiniteLimits (eFun U A ⋙ presheafToSheaf J A) := comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits _ _

instance preservesFiniteColimits_jShriek : PreservesFiniteColimits (jShriek U J A) :=
  have : PreservesColimitsOfSize.{0, 0} (jShriek U J A) := (jAdj U J A).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- The restriction preserves colimits: it is also a left adjoint (`Over.forget U` is cocontinuous). -/
instance preservesFiniteColimits_overPullback
    [∀ F : (Over U)ᵒᵖ ⥤ A, (Over.forget U).op.HasPointwiseRightKanExtension F] :
    PreservesFiniteColimits (J.overPullback A U) :=
  have : PreservesColimitsOfSize.{0, 0} (J.overPullback A U) :=
    ((Over.forget U).sheafAdjunctionCocontinuous A (J.over U) J).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance preservesFiniteLimits_overPullback : PreservesFiniteLimits (J.overPullback A U) :=
  have : PreservesLimitsOfSize.{0, 0} (J.overPullback A U) := (jAdj U J A).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end Sheaf

section Ext

variable (J : GrothendieckTopology C) [HasCoproducts.{v} AddCommGrpCat.{w}]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ V : C, HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{w}]
  [∀ F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{w}, (Over.forget U).op.HasPointwiseRightKanExtension F]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf (J.over U) AddCommGrpCat.{w})]

instance : (J.overPullback AddCommGrpCat.{w} U).Additive where
  map_add := rfl

instance : (jShriek U J AddCommGrpCat.{w}).Additive := (jAdj U J _).left_adjoint_additive

/-- **`Ext` out of an extension by zero**: `Ext (jShriek X) F n ≃+ Ext X (F.over U) n`. -/
def extShriekEquiv (X : Sheaf (J.over U) AddCommGrpCat.{w}) (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Ext.{w'} ((jShriek U J _).obj X) F n ≃+ Ext.{w'} X (F.over U) n :=
  (jAdj U J AddCommGrpCat.{w}).extEquiv

end Ext

end

end SliceShriek
