import Mathlib

/-!
# `sheafCompose J F` preserves the limits and colimits that `F` preserves (run 2026-12-25T1027Z)

A general tool, Mathlib only. Piece (u2a) of `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib at the pin proves
`sheafCompose J F` fully faithful for fully faithful `F` (`Sites/Whiskering.lean`) and that `F` commutes with
sheafification under `J.PreservesSheafification F` (`sheafComposeNatIso`), but not that `sheafCompose J F` preserves
limits or colimits. Here:

* `preservesColimit_comp_of` (general): if `L` preserves the colimit of `P` and `L ⋙ G` does, then `G` preserves the
  colimit of `P ⋙ L`;
* **`preservesColimitsOfShape_sheafCompose`**: if `F` preserves colimits of shape `K` and preserves sheafification,
  `sheafCompose J F` preserves colimits of shape `K` (colimits of sheaves are sheafified colimits of presheaves);
* **`preservesLimitsOfShape_sheafCompose`**: if `F` preserves limits of shape `K`, so does `sheafCompose J F` (limits
  of sheaves are computed on presheaves);
* `preservesFiniteLimits_sheafCompose`, `preservesFiniteColimits_sheafCompose`.

The use: `F = AddCommGrpCat.uliftFunctor` (preserves all limits and colimits), so the change of value universe on
abelian sheaves is exact, as `Functor.mapExt_bijective_of_preservesInjectiveObjects` needs.
-/

open CategoryTheory Limits

universe w v u

namespace UnivSheafCompose

section General

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E] {K : Type*} [Category* K]

/-- If `L` preserves the colimit of `P` and `L ⋙ G` does, then `G` preserves the colimit of `P ⋙ L`. -/
lemma preservesColimit_comp_of (P : K ⥤ C) (L : C ⥤ D) (G : D ⥤ E) [HasColimit P] [PreservesColimit P L]
    [PreservesColimit P (L ⋙ G)] : PreservesColimit (P ⋙ L) G :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L (colimit.isColimit P))
    (isColimitOfPreserves (L ⋙ G) (colimit.isColimit P))

end General

section Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A : Type*} [Category* A] {B : Type*} [Category* B]
  (F : A ⥤ B) [HasWeakSheafify J A] [HasWeakSheafify J B] [J.HasSheafCompose F] [J.PreservesSheafification F]
  (K : Type*) [Category* K]

/-- **`sheafCompose J F` preserves colimits of shape `K`** when `F` does and `F` preserves sheafification. -/
lemma preservesColimitsOfShape_sheafCompose [HasColimitsOfShape K A] [PreservesColimitsOfShape K F] :
    PreservesColimitsOfShape K (sheafCompose J F) := by
  constructor
  intro D
  let P := D ⋙ sheafToPresheaf J A
  have e : P ⋙ presheafToSheaf J A ≅ D :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (asIso (sheafificationAdjunction J A).counit) ≪≫
      D.rightUnitor
  have : PreservesColimit P (presheafToSheaf J A ⋙ sheafCompose J F) :=
    preservesColimit_of_natIso P
      (sheafComposeNatIso J F (sheafificationAdjunction J A) (sheafificationAdjunction J B))
  have := preservesColimit_comp_of P (presheafToSheaf J A) (sheafCompose J F)
  exact preservesColimit_of_iso_diagram _ e

omit [HasWeakSheafify J B] [J.PreservesSheafification F] in
/-- **`sheafCompose J F` preserves limits of shape `K`** when `F` does. -/
lemma preservesLimitsOfShape_sheafCompose [HasLimitsOfShape K A] [PreservesLimitsOfShape K F] :
    PreservesLimitsOfShape K (sheafCompose J F) := by
  have : PreservesLimitsOfShape K (sheafCompose J F ⋙ sheafToPresheaf J B) :=
    preservesLimitsOfShape_of_natIso (Iso.refl (sheafToPresheaf J A ⋙ (Functor.whiskeringRight _ _ _).obj F))
  exact preservesLimitsOfShape_of_reflects_of_preserves (sheafCompose J F) (sheafToPresheaf J B)

lemma preservesFiniteColimits_sheafCompose [HasFiniteColimits A] [PreservesFiniteColimits F] :
    PreservesFiniteColimits (sheafCompose J F) :=
  ⟨fun K _ _ => preservesColimitsOfShape_sheafCompose J F K⟩

omit [HasWeakSheafify J B] [J.PreservesSheafification F] in
lemma preservesFiniteLimits_sheafCompose [HasFiniteLimits A] [PreservesFiniteLimits F] :
    PreservesFiniteLimits (sheafCompose J F) :=
  ⟨fun K _ _ => preservesLimitsOfShape_sheafCompose J F K⟩

end Sheaf

end UnivSheafCompose
