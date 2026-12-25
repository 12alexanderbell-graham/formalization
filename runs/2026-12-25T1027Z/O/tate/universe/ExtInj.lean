import Mathlib

/-!
# Injectives and `Ext` along a fully faithful exact functor with a separator in its image (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u1) of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md` (O176 TateDivisorsSurface,
reader B at every universe): reader B computes `Sheaf.H` in `Sheaf (J Y) AddCommGrpCat.{u+1}`, so its claims at
universe `u` and at universe `0` are about `Ext` groups in two different categories. Mathlib at the pin has
`Functor.mapExt_bijective_of_preservesInjectiveObjects` (a fully faithful exact functor that preserves injectives
induces bijections on every `Ext`), and `IsGrothendieckAbelian.generatingMonomorphisms_rlp` (in a Grothendieck abelian
category an object is injective as soon as it lifts along the subobjects of one separator), but no criterion for a
functor to preserve injectives. This module supplies it:

* **`preservesInjectiveObjects_of_separator`**: if `F : C ⥤ D` is fully faithful, `D` is Grothendieck abelian,
  `F.obj G` is a separator of `D`, and every subobject of `F.obj G` is the image of a morphism of `C` (up to
  isomorphism), then `F` preserves injective objects;
* **`mapExt_bijective_of_separator`**: under the same hypotheses, with `F` additive and exact and `C` with enough
  injectives, `F.mapExtAddHom X Y n : Ext X Y n →+ Ext (F X) (F Y) n` is bijective for every `n`;
* `extEquivOfSeparator`: that bijection as an `AddEquiv`.
-/

open CategoryTheory Limits MorphismProperty Abelian

universe w w₁ w₂ v₁ v₂ u₁ u₂

namespace UnivExtInj

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The hypothesis on subobjects: every subobject of `F.obj G` comes from a morphism of `C`. -/
def SubobjectsFrom (F : C ⥤ D) (G : C) : Prop :=
  ∀ A : Subobject (F.obj G), ∃ (A₀ : C) (m : A₀ ⟶ G) (e : F.obj A₀ ≅ (A : D)), F.map m = e.hom ≫ A.arrow

/-- The hypothesis is not vacuous: the identity functor satisfies it at every object. -/
lemma subobjectsFrom_id (G : C) : SubobjectsFrom (𝟭 C) G :=
  fun A => ⟨(A : C), A.arrow, Iso.refl _, by simp⟩

variable [Abelian C] [Abelian D]

omit [Abelian C] in
/-- **A fully faithful functor into a Grothendieck abelian category preserves injective objects** when its image
contains a separator `F.obj G` all of whose subobjects come from `C`. -/
theorem preservesInjectiveObjects_of_separator [IsGrothendieckAbelian.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    (G : C) (hG : IsSeparator (F.obj G)) (hsub : SubobjectsFrom F G) : F.PreservesInjectiveObjects := by
  constructor
  intro I hI
  rw [injective_iff_rlp_monomorphisms_zero, ← IsGrothendieckAbelian.generatingMonomorphisms_rlp hG]
  rintro _ _ _ ⟨A⟩
  obtain ⟨A₀, m, e, hm⟩ := hsub A
  have : Mono (F.map m) := by rw [hm]; infer_instance
  have : Mono m := F.mono_of_mono_map this
  refine ⟨fun {a b} sq => CommSq.HasLift.mk' ⟨F.map (Injective.factorThru (F.preimage (e.hom ≫ a)) m), ?_, ?_⟩⟩
  · rw [← cancel_epi e.hom, ← Category.assoc, ← hm, ← F.map_comp, Injective.comp_factorThru, F.map_preimage]
  · exact (isZero_zero D).eq_of_tgt _ _

/-- **`Ext` along such a functor**: every `F.mapExtAddHom X Y n` is bijective. -/
theorem mapExt_bijective_of_separator [IsGrothendieckAbelian.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [HasExt.{w₁} C] [HasExt.{w₂} D]
    [EnoughInjectives C] (G : C) (hG : IsSeparator (F.obj G)) (hsub : SubobjectsFrom F G) (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  have := preservesInjectiveObjects_of_separator F G hG hsub
  exact F.mapExt_bijective_of_preservesInjectiveObjects X Y n

/-- The bijection of `mapExt_bijective_of_separator` as an `AddEquiv`. -/
noncomputable def extEquivOfSeparator [IsGrothendieckAbelian.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [HasExt.{w₁} C] [HasExt.{w₂} D]
    [EnoughInjectives C] (G : C) (hG : IsSeparator (F.obj G)) (hsub : SubobjectsFrom F G) (X Y : C) (n : ℕ) :
    Ext.{w₁} X Y n ≃+ Ext.{w₂} (F.obj X) (F.obj Y) n :=
  AddEquiv.ofBijective (F.mapExtAddHom X Y n) (mapExt_bijective_of_separator F G hG hsub X Y n)

theorem extEquivOfSeparator_apply [IsGrothendieckAbelian.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [HasExt.{w₁} C] [HasExt.{w₂} D]
    [EnoughInjectives C] (G : C) (hG : IsSeparator (F.obj G)) (hsub : SubobjectsFrom F G) (X Y : C) (n : ℕ)
    (x : Ext.{w₁} X Y n) : extEquivOfSeparator F G hG hsub X Y n x = x.mapExactFunctor F := rfl

end UnivExtInj
