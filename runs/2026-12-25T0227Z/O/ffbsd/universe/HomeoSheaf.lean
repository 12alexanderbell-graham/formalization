import Closure.FFUnivSchemeULift

/-!
# Sheaves and stalks along a homeomorphism between spaces of different universes (general tool)

Run 2026-12-25T0227Z, for the lowering half of piece (v2) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`.
Mathlib only. For `e : A ≃ₜ B` (`A : TopCat.{u}`, `B : TopCat.{u'}`): `homeoOpens e : Opens A ≌ Opens B` is a dense
subsite (so sheaves move along it), and the stalk at `a` of the pulled-back presheaf is the stalk at `e a`.
-/

universe u u' v' w'

open CategoryTheory Limits TopologicalSpace Opposite Topology

namespace FFUniv

variable {A : TopCat.{u}} {B : TopCat.{u'}} (e : A ≃ₜ B)

/-- Opens along a homeomorphism (`V ↦ e '' V`). -/
noncomputable def homeoOpens : Opens A ≌ Opens B := e.opensCongr.equivalence

theorem mem_homeoOpens (V : Opens A) (b : B) : b ∈ (homeoOpens e).functor.obj V ↔ e.symm b ∈ V := Iff.rfl

theorem mem_homeoOpens_inverse (W : Opens B) (a : A) : a ∈ (homeoOpens e).inverse.obj W ↔ e a ∈ W := Iff.rfl

theorem mem_homeoOpens_apply (V : Opens A) (a : A) : e a ∈ (homeoOpens e).functor.obj V ↔ a ∈ V := by
  rw [mem_homeoOpens, e.symm_apply_apply]

instance : (homeoOpens e).functor.IsDenseSubsite (Opens.grothendieckTopology A) (Opens.grothendieckTopology B) where
  functorPushforward_mem_iff {V S} := by
    simp only [Opens.mem_grothendieckTopology, Sieve.mem_functorPushforward_functor]
    constructor
    · intro H x hxV
      obtain ⟨W, f, hS, hxW⟩ := H (e x) ((mem_homeoOpens_apply e V x).mpr hxV)
      exact ⟨_, _, hS, (mem_homeoOpens_inverse e W x).mpr hxW⟩
    · intro H x hx
      obtain ⟨W, f, hS, hxW⟩ := H (e.symm x) hx
      refine ⟨_, (homeoOpens e).functor.map f, ?_, (mem_homeoOpens e W x).mpr hxW⟩
      convert S.downward_closed hS ((homeoOpens e).unitInv.app W) using 1

/-- **A sheaf on `B` pulls back to a sheaf on `A` along a homeomorphism.** -/
theorem isSheaf_homeo {C : Type v'} [Category.{w'} C] (G : TopCat.Presheaf C B) (h : G.IsSheaf) :
    TopCat.Presheaf.IsSheaf ((homeoOpens e).functor.op ⋙ G) :=
  (homeoOpens e).functor.op_comp_isSheaf (Opens.grothendieckTopology A) (Opens.grothendieckTopology B) ⟨_, h⟩

/-- Neighbourhoods of `a` are neighbourhoods of `e a`. -/
noncomputable def homeoNhds (a : A) : OpenNhds a ⥤ OpenNhds (e a) where
  obj U := ⟨(homeoOpens e).functor.obj U.1, (mem_homeoOpens_apply e U.1 a).mpr U.2⟩
  map f := (homeoOpens e).functor.map f

instance (a : A) : (homeoNhds e a).Full where
  map_surjective {U V} f := ⟨homOfLE (fun y hy => by
    have := (leOfHom f) ((mem_homeoOpens_apply e U.1 y).mpr hy)
    exact (mem_homeoOpens_apply e V.1 y).mp this), Subsingleton.elim _ _⟩

instance (a : A) : (homeoNhds e a).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance (a : A) : (homeoNhds e a).EssSurj where
  mem_essImage W := ⟨⟨(homeoOpens e).inverse.obj W.1, (mem_homeoOpens_inverse e W.1 a).mpr W.2⟩,
    ⟨⟨homOfLE (fun y hy => by
        have h1 := (mem_homeoOpens e ((homeoOpens e).inverse.obj W.1) y).mp hy
        have h2 := (mem_homeoOpens_inverse e W.1 _).mp h1
        rwa [e.apply_symm_apply] at h2),
      homOfLE (fun y hy => by
        refine (mem_homeoOpens e ((homeoOpens e).inverse.obj W.1) y).mpr ?_
        refine (mem_homeoOpens_inverse e W.1 _).mpr ?_
        rwa [e.apply_symm_apply]), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

instance (a : A) : (homeoNhds e a).IsEquivalence where

/-- **The stalk of the pulled-back presheaf at `a` is the stalk at `e a`** (as a colimit over the neighbourhoods
of `a`, since the two spaces may live in different universes). -/
noncomputable def homeoStalkIso {C : Type v'} [Category.{u'} C] [HasColimits C] (G : TopCat.Presheaf C B) (a : A)
    [HasColimitsOfShape (OpenNhds a)ᵒᵖ C] :
    colimit ((OpenNhds.inclusion a).op ⋙ (homeoOpens e).functor.op ⋙ G) ≅ G.stalk (e a) :=
  Functor.Final.colimitIso (homeoNhds e a).op ((OpenNhds.inclusion (e a)).op ⋙ G)

end FFUniv
