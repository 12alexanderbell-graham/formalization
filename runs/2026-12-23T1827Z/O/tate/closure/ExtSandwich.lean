import Mathlib

/-!
# Transporting a pullback on `Ext` along equivalences (run 2026-12-23T1827Z, general tool, Mathlib only)

For O176 TateDivisorsSurface reader B, STATE step 1(ii): OpenAI's `pullZ` (computed, level by level, with Mathlib's
small étale sites) against reader B's `pullH` (computed on its universe-lifted site). The comparison is formal and
holds in any abelian categories, so it is stated here once:

`A`, `B` abelian (reader B's sheaves on `Z` and on `Y`), `A'`, `B'` abelian (Mathlib's), equivalences
`eZ : A ≌ A'`, `eY : B ≌ B'`, an exact functor `P : A ⥤ B` (reader B's pullback) and `P' = eZ⁻¹ ⋙ P ⋙ eY` (the
carried pullback). An `Ext` class `y : Ext X W n` of `A` is carried to `A'` by `tr eZ iX iW y` (map it by `eZ`, then
compose with isomorphisms `iX : eZ X ≅ X'`, `iW : eZ W ≅ W'`). `pullExt c m y = mk₀ c ∘ P(y) ∘ mk₀ m` is the
pullback with coefficient maps `c : X₁ → P X` and `m : P W → W₁` (reader B's `pullH` with `c = constMap`).

* `sandwich_mapExactFunctor`, `sandwich_sandwich`: the normal form `mk₀ a ∘ x ∘ mk₀ b`;
* `mapExactFunctor_unit`: mapping by `eZ ⋙ eZ⁻¹` is conjugation by the unit;
* **`tr_pullExt`**: carrying `pullExt c m y` to `B'` is the carried pullback `P'` of the carried class, with the
  carried coefficient maps `kapT` and `cofT`.
-/

open CategoryTheory Limits Abelian

namespace ExtSandwich

universe w

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
  [HasExt.{w} A] [HasExt.{w} B] [HasExt.{w} A'] [HasExt.{w} B']

/-- The normal form `mk₀ a ∘ x ∘ mk₀ b` of an `Ext` class between two degree-zero maps. -/
noncomputable abbrev sw {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X₁ X Y Y₁ : C} {n : ℕ}
    (a : X₁ ⟶ X) (x : Ext.{w} X Y n) (b : Y ⟶ Y₁) : Ext.{w} X₁ Y₁ n :=
  (Ext.mk₀ a).comp (x.comp (Ext.mk₀ b) (add_zero n)) (zero_add n)

lemma sw_sw {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X₂ X₁ X Y Y₁ Y₂ : C} {n : ℕ}
    (a' : X₂ ⟶ X₁) (a : X₁ ⟶ X) (x : Ext.{w} X Y n) (b : Y ⟶ Y₁) (b' : Y₁ ⟶ Y₂) :
    sw a' (sw a x b) b' = sw (a' ≫ a) x (b ≫ b') := by
  simp only [sw]
  rw [← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]

lemma sw_id {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X Y : C} {n : ℕ} (x : Ext.{w} X Y n) :
    sw (𝟙 X) x (𝟙 Y) = x := by
  simp only [sw, Ext.comp_mk₀_id, Ext.mk₀_id_comp]

lemma sw_mapExactFunctor (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X₁ X Y Y₁ : A} {n : ℕ} (a : X₁ ⟶ X) (x : Ext.{w} X Y n) (b : Y ⟶ Y₁) :
    (sw a x b).mapExactFunctor F = sw (F.map a) (x.mapExactFunctor F) (F.map b) := by
  simp only [sw]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]

omit [HasExt.{w} A'] in
/-- Mapping by `e ⋙ e⁻¹` is conjugation by the unit of `e`. -/
lemma mapExactFunctor_unit (e : A ≌ A') {X Y : A} {n : ℕ} (x : Ext.{w} X Y n) :
    haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
    haveI : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
    x.mapExactFunctor (e.functor ⋙ e.inverse) = sw (e.unitIso.inv.app X) x (e.unitIso.hom.app Y) := by
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x e.unitIso.hom
  rw [Ext.id_mapExactFunctor] at h
  simp only [sw]
  rw [h, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp only [Functor.id_obj, Iso.inv_hom_id_app, Ext.mk₀_id_comp]

/-- Carrying an `Ext` class along an equivalence, then along isomorphisms of its two objects. -/
noncomputable def tr (e : A ≌ A') {X Y : A} {X' Y' : A'} (iX : e.functor.obj X ≅ X') (iY : e.functor.obj Y ≅ Y')
    {n : ℕ} (x : Ext.{w} X Y n) : Ext.{w} X' Y' n :=
  haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  sw iX.inv (x.mapExactFunctor e.functor) iY.hom

/-- The pullback of an `Ext` class with coefficient maps (reader B's `pullH`, in normal form). -/
noncomputable abbrev pullExt (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {X W : A} {X₁ W₁ : B} (c : X₁ ⟶ P.obj X) (m : P.obj W ⟶ W₁) {n : ℕ} (y : Ext.{w} X W n) : Ext.{w} X₁ W₁ n :=
  sw c (y.mapExactFunctor P) m

omit [HasExt.{w} A'] [HasExt.{w} B'] in
/-- **A boundary map commutes with a pullback**: for an exact `P`, short exact `S` (on `A`) and `S'` (on `B`) and a
map `φ : P(S) ⟶ S'`, pulling back `L ∘ δ_S` with coefficient `φ.τ₁` is pulling back `L` with coefficient `φ.τ₃`,
followed by `δ_{S'}`. -/
theorem pullExt_extClass (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {S : ShortComplex A} (hS : S.ShortExact) {S' : ShortComplex B} (hS' : S'.ShortExact) (φ : S.map P ⟶ S')
    {X₀ : A} {X₀' : B} (c : X₀' ⟶ P.obj X₀) {m : ℕ} (L : Ext.{w} X₀ S.X₃ m) :
    pullExt P c φ.τ₁ (L.comp hS.extClass rfl) = (pullExt P c φ.τ₃ L).comp hS'.extClass rfl := by
  have nat := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact P) hS' φ
  simp only [pullExt, sw]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero,
    nat, Ext.comp_assoc _ _ _ (zero_add m) rfl (by omega),
    Ext.comp_assoc_of_second_deg_zero]

lemma sw_congr {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {X₁ X Y Y₁ : C} {n : ℕ}
    {a a' : X₁ ⟶ X} (x : Ext.{w} X Y n) {b b' : Y ⟶ Y₁} (ha : a = a') (hb : b = b') :
    sw a x b = sw a' x b' := by
  rw [ha, hb]

variable (eZ : A ≌ A') (eY : B ≌ B') (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P]

variable {X W : A} {X₁ W₁ : B} {X' W' : A'} {X₁' W₁' : B'}
  (iX : eZ.functor.obj X ≅ X') (iW : eZ.functor.obj W ≅ W') (jX : eY.functor.obj X₁ ≅ X₁')
  (jW : eY.functor.obj W₁ ≅ W₁') (c : X₁ ⟶ P.obj X) (m : P.obj W ⟶ W₁)

/-- The carried first coefficient map (into the carried pullback `eZ⁻¹ ⋙ P ⋙ eY`). -/
abbrev kapT : X₁' ⟶ (eZ.inverse ⋙ P ⋙ eY.functor).obj X' :=
  jX.inv ≫ eY.functor.map (c ≫ P.map (eZ.unitIso.hom.app X)) ≫ (eZ.inverse ⋙ P ⋙ eY.functor).map iX.hom

/-- The carried second coefficient map. -/
abbrev cofT : (eZ.inverse ⋙ P ⋙ eY.functor).obj W' ⟶ W₁' :=
  (eZ.inverse ⋙ P ⋙ eY.functor).map iW.inv ≫ eY.functor.map (P.map (eZ.unitIso.inv.app W) ≫ m) ≫ jW.hom

/-- **The carried pullback of the carried class is the carried pullback**: for every `y : Ext X W n` of `A`,
pulling back `tr y` by `eZ⁻¹ ⋙ P ⋙ eY` with the carried coefficient maps is `tr` of reader B's pullback. -/
theorem tr_pullExt {n : ℕ} (y : Ext.{w} X W n) :
    haveI : eY.functor.Additive := Functor.additive_of_preserves_binary_products _
    haveI : eZ.inverse.Additive := Functor.additive_of_preserves_binary_products _
    pullExt (eZ.inverse ⋙ P ⋙ eY.functor) (kapT eZ eY P iX jX c) (cofT eZ eY P iW jW m) (tr eZ iX iW y) =
      tr eY jX jW (pullExt P c m y) := by
  have : eZ.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : eZ.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : eY.functor.Additive := Functor.additive_of_preserves_binary_products _
  unfold tr pullExt
  rw [sw_mapExactFunctor, sw_sw, sw_mapExactFunctor, sw_sw,
    Ext.comp_mapExactFunctor (F := eZ.inverse) (G := P ⋙ eY.functor),
    Ext.comp_mapExactFunctor (F := P) (G := eY.functor),
    ← Ext.comp_mapExactFunctor (F := eZ.functor) (G := eZ.inverse),
    mapExactFunctor_unit, sw_mapExactFunctor, sw_mapExactFunctor, sw_sw]
  refine sw_congr _ ?_ ?_
  · simp only [kapT, Functor.comp_map, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Iso.hom_inv_id_app, Functor.id_obj]
    erw [Category.id_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  · simp only [cofT, Functor.comp_map, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Iso.hom_inv_id_app, Functor.id_obj]

end ExtSandwich
