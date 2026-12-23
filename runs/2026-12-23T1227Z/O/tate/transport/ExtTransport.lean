import Mathlib

/-!
# `Ext` and sheaf cohomology along an equivalence (run 2026-12-23T1227Z, target O row O176)

A general tool. Mathlib at OpenAI's pin (d13f23b) has `Adjunction.extEquiv` (`Ext/MapAdjunction.lean`) and
`Equivalence.sheafCongr` (`Sites/Equivalence.lean`) but no transport of `Ext` along an equivalence of abelian
categories and no transport of `Sheaf.H` along an equivalence of sites. Reader B of TateDivisorsSurface computes
étale cohomology on `ULiftHom.{u+1} Y.Etale` (induced topology), OpenAI's `EtID.H` on `Y.smallEtaleTopology`; this
module is the first piece of that comparison (`runs/2026-12-23T1227Z/O/tate/library/LIBRARY.md`, piece 5).

`ExtTransport.extEquiv e : Ext X Y n ≃+ Ext (e.functor.obj X) (e.functor.obj Y) n` for an equivalence `e` of
abelian categories, any `HasExt` universes on both sides.
-/

open CategoryTheory Limits Abelian

universe w₁ w₂

namespace ExtTransport

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w₁} C] [HasExt.{w₂} D]

/-- Postcomposition with (the `Ext⁰` class of) an isomorphism. -/
noncomputable def postIso {X Y Y' : C} (i : Y ≅ Y') (n : ℕ) : Ext.{w₁} X Y n ≃+ Ext.{w₁} X Y' n where
  toFun x := x.comp (Ext.mk₀ i.hom) (add_zero n)
  invFun x := x.comp (Ext.mk₀ i.inv) (add_zero n)
  left_inv x := by
    simp only
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp), Ext.mk₀_comp_mk₀, i.hom_inv_id,
      Ext.comp_mk₀_id]
  right_inv x := by
    simp only
    rw [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp), Ext.mk₀_comp_mk₀, i.inv_hom_id,
      Ext.comp_mk₀_id]
  map_add' x y := Ext.add_comp x y _ _

/-- `Ext` along an equivalence of abelian categories. -/
noncomputable def extEquiv (e : C ≌ D) {X Y : C} (n : ℕ) :
    Ext.{w₁} X Y n ≃+ Ext.{w₂} (e.functor.obj X) (e.functor.obj Y) n :=
  haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  haveI : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  (postIso (e.unitIso.app Y) n).trans (e.toAdjunction.extEquiv (X := X) (Y := e.functor.obj Y) (n := n)).symm

/-- Precomposition with (the `Ext⁰` class of) an isomorphism. -/
noncomputable def preIso {X X' Y : C} (i : X ≅ X') (n : ℕ) : Ext.{w₁} X Y n ≃+ Ext.{w₁} X' Y n where
  toFun x := (Ext.mk₀ i.inv).comp x (zero_add n)
  invFun x := (Ext.mk₀ i.hom).comp x (zero_add n)
  left_inv x := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by simp), Ext.mk₀_comp_mk₀, i.hom_inv_id,
      Ext.mk₀_id_comp]
  right_inv x := by
    simp only
    rw [← Ext.comp_assoc _ _ _ (add_zero 0) (zero_add n) (by simp), Ext.mk₀_comp_mk₀, i.inv_hom_id,
      Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ x y _

end ExtTransport

namespace SheafHTransport

universe v₁ v₂ u₁ u₂ w w'

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (e : C ≌ D)
  [e.inverse.IsDenseSubsite K J]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]

/-- The constant sheaf is carried to the constant sheaf: both are left adjoint to sections at a terminal object. -/
noncomputable def constIso {T : C} (hT : IsTerminal T) :
    constantSheaf J AddCommGrpCat.{w} ⋙ (e.sheafCongr J K AddCommGrpCat.{w}).functor ≅
      constantSheaf K AddCommGrpCat.{w} :=
  Adjunction.leftAdjointUniq ((constantSheafAdj J AddCommGrpCat.{w} hT).comp
      (e.sheafCongr J K AddCommGrpCat.{w}).toAdjunction)
    ((constantSheafAdj K AddCommGrpCat.{w} (hT.isTerminalObj e.functor)).ofNatIsoRight
      (NatIso.ofComponents (fun G => Iso.refl _) (by intros; rfl)))

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]

/-- Sheaf cohomology along an equivalence of sites (for `J` with a terminal object). -/
noncomputable def hEquiv {T : C} (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Sheaf.H.{w'} F n ≃+ Sheaf.H.{w'} ((e.sheafCongr J K AddCommGrpCat.{w}).functor.obj F) n :=
  (ExtTransport.extEquiv (e.sheafCongr J K AddCommGrpCat.{w}) n).trans
    (ExtTransport.preIso ((constIso J K e hT).app _) n)

end SheafHTransport

namespace ExtTransport

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w₁} C] [HasExt.{w₂} D]

/-- `extEquiv e` is `Ext.mapExactFunctor e.functor`. -/
lemma extEquiv_apply (e : C ≌ D) {X Y : C} (n : ℕ) (x : Ext.{w₁} X Y n) :
    haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    extEquiv e n x = x.mapExactFunctor e.functor := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  simp only [extEquiv, postIso, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Adjunction.extEquiv_symm_apply]
  rw [Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp),
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  simp [Ext.comp_mk₀_id]

/-- Naturality of `extEquiv` in the second variable. -/
lemma extEquiv_comp_mk₀ (e : C ≌ D) {X Y Y' : C} (n : ℕ) (x : Ext.{w₁} X Y n) (f : Y ⟶ Y') :
    extEquiv e n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (extEquiv e n x).comp (Ext.mk₀ (e.functor.map f)) (add_zero n) := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  rw [extEquiv_apply, extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- Naturality of `extEquiv` for the class of a short exact sequence (connecting maps). -/
lemma extEquiv_comp_extClass (e : C ≌ D) {X : C} {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (x : Ext.{w₁} X S.X₃ n) :
    haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    extEquiv e (n + 1) (x.comp hS.extClass rfl) =
      (extEquiv e n x).comp (hS.map_of_exact e.functor).extClass rfl := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  rw [extEquiv_apply, extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

end ExtTransport

namespace SheafHTransport

universe v₁ v₂ u₁ u₂ w w'

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D) (e : C ≌ D)
  [e.inverse.IsDenseSubsite K J]
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]

/-- **Naturality**: the transport of sheaf cohomology commutes with the maps induced by morphisms of sheaves. -/
lemma hEquiv_map {T : C} (hT : IsTerminal T) {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (n : ℕ)
    (x : Sheaf.H.{w'} F n) :
    hEquiv J K e hT G n (Sheaf.H.map f n x) =
      Sheaf.H.map ((e.sheafCongr J K AddCommGrpCat.{w}).functor.map f) n (hEquiv J K e hT F n x) := by
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply]
  simp only [hEquiv, AddEquiv.trans_apply, ExtTransport.preIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ExtTransport.extEquiv_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by simp)]

/-- **Naturality for connecting maps**: the transport of sheaf cohomology commutes with composition with the
`Ext¹` class of a short exact sequence of sheaves (the connecting map `Hⁿ(S.X₃) → Hⁿ⁺¹(S.X₁)`). -/
lemma hEquiv_comp_extClass {T : C} (hT : IsTerminal T) {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (n : ℕ) (x : Sheaf.H.{w'} S.X₃ n) :
    haveI : (e.sheafCongr J K AddCommGrpCat.{w}).functor.Additive :=
      Functor.additive_of_preserves_binary_products _
    hEquiv J K e hT S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (hEquiv J K e hT S.X₃ n x).comp (hS.map_of_exact (e.sheafCongr J K AddCommGrpCat.{w}).functor).extClass rfl := by
  simp only [hEquiv, AddEquiv.trans_apply, ExtTransport.preIso, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ExtTransport.extEquiv_comp_extClass, Ext.comp_assoc _ _ _ (zero_add n) rfl (by simp)]

end SheafHTransport

namespace SheafHTransport

open AlgebraicGeometry

universe u

variable (Y : Scheme.{u})

/-- Reader B's site (`runs/2026-12-23T0627Z/O/tate/B/reading.lean`, `ReaderTateB.Et`, `ReaderTateB.J`):
`Y.Etale` with hom-sets lifted to `u+1` and the topology induced along `ULiftHom.equiv.inverse`. -/
abbrev EtU : Type (u + 1) := ULiftHom.{u + 1} Y.Etale

abbrev JU : GrothendieckTopology (EtU Y) :=
  (ULiftHom.equiv.inverse : EtU Y ⥤ Y.Etale).inducedTopology Y.smallEtaleTopology

instance denseUp : (ULiftHom.equiv.symm : EtU Y ≌ Y.Etale).inverse.IsDenseSubsite Y.smallEtaleTopology (JU Y) :=
  (inferInstance : (ULiftHom.equiv : Y.Etale ≌ EtU Y).functor.IsDenseSubsite Y.smallEtaleTopology (JU Y))

/-- The sheaf categories of the two sites, equivalent. -/
noncomputable abbrev congrU : Sheaf (JU Y) AddCommGrpCat.{u + 1} ≌ Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (ULiftHom.equiv.symm : EtU Y ≌ Y.Etale).sheafCongr (JU Y) Y.smallEtaleTopology AddCommGrpCat.{u + 1}

instance grothendieckSmall : IsGrothendieckAbelian.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.of_equivalence (congrU Y)

/-- The terminal object `Y → Y` of reader B's site. -/
noncomputable def topU : EtU Y := (ULiftHom.equiv : Y.Etale ≌ EtU Y).functor.obj (Scheme.Etale.mk (𝟙 Y))

/-- `topU Y` is terminal (the proof of reader B's `isTerminalTop`, verbatim up to names). -/
noncomputable def isTerminalTopU : IsTerminal (topU Y) := by
  have h : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
    IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial)
      (fun V m => by
        apply MorphismProperty.Over.Hom.ext
        have := CategoryTheory.Over.w ((Scheme.Etale.forget Y).map m)
        exact (Category.comp_id _).symm.trans this)
  exact h.isTerminalObj (ULiftHom.equiv : Y.Etale ≌ EtU Y).functor

/-- **Étale cohomology on reader B's universe-lifted site is étale cohomology on Mathlib's small étale site**,
in every degree, for the transported sheaf. -/
noncomputable def hEquivU (F : Sheaf (JU Y) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{u + 1} F n ≃+ Sheaf.H.{u + 1} ((congrU Y).functor.obj F) n :=
  hEquiv (JU Y) Y.smallEtaleTopology (ULiftHom.equiv.symm : EtU Y ≌ Y.Etale) (isTerminalTopU Y) F n

/-- Naturality of `hEquivU`. -/
lemma hEquivU_map {F G : Sheaf (JU Y) AddCommGrpCat.{u + 1}} (f : F ⟶ G) (n : ℕ) (x : Sheaf.H.{u + 1} F n) :
    hEquivU Y G n (Sheaf.H.map f n x) = Sheaf.H.map ((congrU Y).functor.map f) n (hEquivU Y F n x) :=
  hEquiv_map (JU Y) Y.smallEtaleTopology (ULiftHom.equiv.symm : EtU Y ≌ Y.Etale) (isTerminalTopU Y) f n x

end SheafHTransport

