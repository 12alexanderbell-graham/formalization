import Closure.SliceShriekFree

/-!
# The small étale site in the big one: continuity and cocontinuity (run 2026-12-26T1027Z)

A general tool, Mathlib plus `Closure.SliceShriekFree`. Piece (a3) of `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md` (O176
TateDivisorsSurface, blind reader A): compare `Sheaf.H` on the big étale site of `X` with `Sheaf.H` on the small one.

* `isContinuous_restrictedTopology`: a fully faithful functor `G : C ⥤ D` that is locally cover dense for `K`,
  from a category with finite limits and preserving them, is continuous for `G.restrictedTopology K` and `K`
  (cover-preserving by Mathlib's `coverPreserving_restrictedTopology`, compatible-preserving because it is
  representably flat); it is cocontinuous by Mathlib's instance;
* at the étale sites: `Scheme.Etale.forget X : X.Etale ⥤ Over X` is continuous and cocontinuous for
  `X.smallEtaleTopology` and `Scheme.etaleTopology.over X` (`etale_isContinuous`, `etale_isCocontinuous`).

* `lanEvaluationIsoColim'`, `lan_preservesFiniteLimits_of_flat'`: Mathlib's statements for small categories, for
  categories of any size (filtered colimits exact in the values);
* so the restriction `res X` of abelian sheaves from the big to the small étale site and its left adjoint `ext X`
  are both exact, `ext X` sends the constant sheaf to the constant sheaf (`extConstIso`), and
  **`hSmallBig : Sheaf.H G n ≃+ Sheaf.H (res X G) n`**: étale cohomology of an abelian sheaf on the big étale site
  of `X` is étale cohomology of its restriction to the small étale site (Stacks 0757 for the big étale site of `X`).
-/

open CategoryTheory Limits AlgebraicGeometry

universe w v₁ v₂ u₁ u₂ u

set_option backward.isDefEq.respectTransparency.types false

namespace SmallBig

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D) (K : GrothendieckTopology D)

/-- **A finite-limit-preserving, locally cover dense, fully faithful functor is continuous for the restricted
topology.** -/
theorem isContinuous_restrictedTopology [G.Full] [G.Faithful] [G.LocallyCoverDense K] [HasFiniteLimits C]
    [PreservesFiniteLimits G] : G.IsContinuous (G.restrictedTopology K) K :=
  have := flat_of_preservesFiniteLimits G
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat K G)
    (G.coverPreserving_restrictedTopology K)

variable (X : Scheme.{u})

instance etale_locallyCoverDense : (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) :=
  inferInstanceAs ((MorphismProperty.Over.forget @Etale ⊤ X).LocallyCoverDense
    (X.overGrothendieckTopology @Etale))

/-- `X.Etale ⥤ Over X` is cocontinuous for the small and the big étale topology. -/
instance etale_isCocontinuous :
    (Scheme.Etale.forget X).IsCocontinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
  inferInstanceAs ((Scheme.Etale.forget X).IsCocontinuous
    ((Scheme.Etale.forget X).restrictedTopology (Scheme.etaleTopology.over X)) _)

/-- `X.Etale ⥤ Over X` is continuous for the small and the big étale topology. -/
instance etale_isContinuous :
    (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
  isContinuous_restrictedTopology (Scheme.Etale.forget X) (Scheme.etaleTopology.over X)

end SmallBig

/-! ## Left Kan extension along a representably flat functor, any universes -/

namespace SmallBig

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

universe v₃ u₃

variable (E : Type u₃) [Category.{v₃} E]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Mathlib's `lanEvaluationIsoColim` (stated there for small categories), for any universes: the evaluation of
`F.lan` at `X` is the colimit over the costructured arrows over `X`. The proof is Mathlib's, verbatim. -/
noncomputable def lanEvaluationIsoColim' (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ E) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

/-- The index categories of `F.op.lan` are filtered when `F` is representably flat. -/
theorem isFiltered_costructuredArrow_op (F : C ⥤ D) [RepresentablyFlat F] (K : Dᵒᵖ) :
    IsFiltered (CostructuredArrow F.op K) :=
  IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop K))

/-- **`F.op.lan` preserves finite limits** for a representably flat `F` between categories of any size, when the
(filtered) colimits over the costructured arrows are exact in `E`. -/
theorem lan_preservesFiniteLimits_of_flat' (F : C ⥤ D) [HasFiniteLimits E]
    [∀ K : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow F.op K) E]
    [∀ K : Dᵒᵖ, HasExactColimitsOfShape (CostructuredArrow F.op K) E] :
    PreservesFiniteLimits (F.op.lan : (Cᵒᵖ ⥤ E) ⥤ Dᵒᵖ ⥤ E) := by
  apply preservesFiniteLimits_of_evaluation
  intro K
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F.op K) ⋙ colim) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (lanEvaluationIsoColim' E F.op K).symm

end SmallBig

/-! ## The étale case -/

namespace SmallBig

variable (X : Scheme.{u})

/-- The restriction of sheaves from the big to the small étale site of `X`. -/
abbrev res : Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1} ⥤
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (Scheme.Etale.forget X).sheafPushforwardContinuous _ _ _

/-- Its left adjoint. -/
noncomputable abbrev ext : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
    Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1} :=
  (Scheme.Etale.forget X).sheafPullback _ _ _

instance (K : (Over X)ᵒᵖ) : HasExactColimitsOfShape (CostructuredArrow (Scheme.Etale.forget X).op K)
    AddCommGrpCat.{u + 1} := by
  have := flat_of_preservesFiniteLimits (Scheme.Etale.forget X)
  have := isFiltered_costructuredArrow_op (Scheme.Etale.forget X) K
  have := AB5OfSize_shrink.{u, u + 1, u + 1, u + 1} AddCommGrpCat.{u + 1}
  infer_instance

instance : PreservesFiniteLimits (ext X) := by
  have := lan_preservesFiniteLimits_of_flat' AddCommGrpCat.{u + 1} (Scheme.Etale.forget X)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

end SmallBig

namespace SmallBig

open SliceShriek

variable (X : Scheme.{u})

noncomputable abbrev adj : ext X ⊣ res X := (Scheme.Etale.forget X).sheafAdjunctionContinuous _ _ _

instance : PreservesFiniteLimits (res X) :=
  have : PreservesLimitsOfSize.{0, 0} (res X) := (adj X).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

instance : PreservesFiniteColimits (res X) :=
  have : PreservesColimitsOfSize.{0, 0} (res X) :=
    ((Scheme.Etale.forget X).sheafAdjunctionCocontinuous AddCommGrpCat.{u + 1} X.smallEtaleTopology
      (Scheme.etaleTopology.over X)).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : PreservesFiniteColimits (ext X) :=
  have : PreservesColimitsOfSize.{0, 0} (ext X) := (adj X).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : (res X).Additive where
  map_add := rfl

instance : (ext X).Additive := (adj X).left_adjoint_additive

/-- `X ⟶ X` is terminal among schemes étale over `X`. -/
noncomputable def isTerminalTop : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial)
    (fun V m => by
      apply MorphismProperty.Over.Hom.ext
      have := CategoryTheory.Over.w ((Scheme.Etale.forget X).map m)
      exact (Category.comp_id _).symm.trans this)

/-- `ext X` of a sheaf corepresenting sections at `T` corepresents sections at the image of `T`. -/
noncomputable def extHomEquiv {Y : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {T : X.Etale}
    {M : AddCommGrpCat.{u + 1}} (h : HomEquiv (secHom X.smallEtaleTopology T M) Y) :
    HomEquiv (secHom (Scheme.etaleTopology.over X) ((Scheme.Etale.forget X).obj T) M) ((ext X).obj Y) where
  e F := ((adj X).homEquiv Y F).trans (h.e ((res X).obj F))
  nat {F G} f a := by
    change h.e _ ((adj X).homEquiv Y G (a ≫ f)) = _
    rw [Adjunction.homEquiv_naturality_right, h.nat]
    rfl

/-- **`ext X` sends the constant sheaf to the constant sheaf.** -/
noncomputable def extConstIso (M : AddCommGrpCat.{u + 1}) :
    (ext X).obj ((constantSheaf X.smallEtaleTopology _).obj M) ≅
      (constantSheaf (Scheme.etaleTopology.over X) _).obj M :=
  isoOfHomEquiv (extHomEquiv X (constHomEquiv X.smallEtaleTopology (isTerminalTop X) M))
    (constHomEquiv (Scheme.etaleTopology.over X) Over.mkIdTerminal M)

variable {X}

section H

variable [HasExt.{w} (Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1})]
  [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

/-- **Étale cohomology on the big étale site of `X` is étale cohomology on the small one**, for the restriction:
`Sheaf.H G n ≃+ Sheaf.H ((res X).obj G) n`. -/
noncomputable def hSmallBig (G : Sheaf (Scheme.etaleTopology.over X) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{w} G n ≃+ Sheaf.H.{w} ((res X).obj G) n :=
  (extPreIso (extConstIso X (AddCommGrpCat.of (ULift.{u + 1} ℤ))) n).trans (adj X).extEquiv

end H

end SmallBig
