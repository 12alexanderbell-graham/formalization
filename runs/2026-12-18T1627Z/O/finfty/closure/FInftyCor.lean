import Mathlib
import OAI.GroupTheory.UniversalGroup.Main
import Readings.FInfty
import Closure.REWords
import Closure.FInftyRP

/-! # Target O, family O19 (a universal group of type F∞): Corollary 1.2 (run 2026-12-18T1627Z)

Corollary 1.2 of the manuscript: a finitely generated group embeds in the universal group `H` of Theorem 1.1 if
and only if it is recursively presented. OpenAI's frozen statement has no Lean counterpart of it (disclosed,
`docs/250.md`), and the 2026-11-27 adjudication filed it as resting on Higman's embedding theorem, "not in Lean".
OpenAI's own library proves Higman's embedding theorem for computably enumerated presentations
(`OAI.Higman.NormalWords.embeds_presentation`, found by this run's library search on the O-finfty build), and its
group `H` is built as a finitely presented group (`OAI.UniversalFInfinity.AscendingTorus.finitelyPresented`).

* `strong_main`: the library's construction gives `H : Type` of type F∞ (frozen `HasTypeFInfinity`), finitely
  presented, into which every finitely presented group embeds (the frozen theorem's proof term, re-run with the
  finite-presentation fact kept).
* `embeds_of_rp`: a recursively presented group (r.e. words on `Fin n`) embeds in a finitely presented group
  (enumeration `TargetO.REWords.re_enum`, renaming generators into `ℕ`, OpenAI's three-generator substitution
  `ThreePresentation.fromC`, then `embeds_presentation`).
* `rp_of_embeds_fp` (`Closure.FInftyRP`): a finitely generated group inside a finitely presented one is recursively
  presented (r.e. word problem, `Closure.REWords`).

Closed outright (coverage form, frozen statement as an unused hypothesis): reader A's bundled
`reading_thm_1_1_and_cor_1_2` and reader B's `reading_cor_1_2` (both: ∃ one `H` with Theorem 1.1 and Corollary 1.2).
Not closed: reader A's `reading_cor_1_2` and reader C's `reading_finfty_recursive`, which quantify over EVERY `H`
of type F∞ with the universal property. Their "if" direction is proved here for every such `H`
(`A_cor_if`, `C_cor_if`); their "only if" direction is proved for every such `H` that is finitely presented
(`A_cor_of_fp`, `C_cor_of_fp`). The residual is one classical fact: a group of type F∞ (π₁ of a CW complex with
finitely many cells in each dimension) is finitely presented; Mathlib at the pin has no van Kampen theorem for CW
complexes.
-/

set_option linter.unusedSectionVars false

namespace TargetO.FInftyCor

open TargetO.REWords TargetO.FInftyRP

/-! ## The library's group, with its finite presentation kept -/

/-- The library's universal group of type F∞ is finitely presented. -/
theorem strong_main : ∃ (H : Type) (_ : Group H), OAI.UniversalFInfinity.HasTypeFInfinity H ∧
    Group.IsFinitelyPresented H ∧
    ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G], ∃ φ : G →* H, Function.Injective φ := by
  obtain ⟨U, gU, fpU, i, hi⟩ := OAI.Higman.NormalWords.embeds_presentation
    OAI.UniversalFInfinity.RecursiveUniversalThree.enumerator
    (Primrec.to_comp OAI.UniversalFInfinity.RecursiveUniversalThree.enumerator_primrec)
  have hU : OAI.UniversalFInfinity.ConcreteEnvelopes.IsUniversal U := fun V _ _ => by
    obtain ⟨j, hj⟩ := OAI.UniversalFInfinity.RecursiveUniversalThree.universal (G := V)
    exact ⟨i.comp j, hi.comp hj⟩
  obtain ⟨k, hk, hk_inj⟩ := OAI.UniversalFInfinity.ConcreteEnvelopes.self_maps U hU
  letI : TopologicalSpace U := ⊥
  haveI : DiscreteTopology U := ⟨rfl⟩
  haveI : Fact (Function.Injective (k (Sum.inl OAI.UniversalFInfinity.ConcreteEnvelopes.P₂.identity))) :=
    ⟨hk_inj⟩
  let f := k (Sum.inl OAI.UniversalFInfinity.ConcreteEnvelopes.P₂.identity)
  letI : TopologicalSpace (OAI.UniversalFInfinity.AscendingTorus.Torus f) := ⊥
  haveI : DiscreteTopology (OAI.UniversalFInfinity.AscendingTorus.Torus f) := ⟨rfl⟩
  refine ⟨ULift.{0, 0} (OAI.UniversalFInfinity.AscendingTorus.Torus f), inferInstance,
    OAI.UniversalFInfinity.Brown.geometric_lifted_of_uniform
      (OAI.UniversalFInfinity.TorusGeometry.diagram_milnor_uniform_nullhomotopy k hk), ?_, ?_⟩
  · haveI := OAI.UniversalFInfinity.AscendingTorus.finitelyPresented f
    exact Group.IsFinitelyPresented.equiv MulEquiv.ulift.symm
  · intro G _ _
    obtain ⟨j, hj⟩ := OAI.UniversalFInfinity.RecursiveUniversalThree.universal (G := G)
    exact ⟨MulEquiv.ulift.symm.toMonoidHom.comp ((OAI.UniversalFInfinity.AscendingTorus.of f).comp (i.comp j)),
      (MulEquiv.injective _).comp ((OAI.UniversalFInfinity.AscendingTorus.of_injective f hk_inj).comp
        (hi.comp hj))⟩

/-! ## Higman: recursively presented groups embed in finitely presented ones -/

theorem normalClosure_insert_one {K : Type} [Group K] (s : Set K) :
    Subgroup.normalClosure (insert 1 s) = Subgroup.normalClosure s := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_mono (Set.subset_insert _ _))
  rintro x (rfl | hx)
  · exact one_mem _
  · exact Subgroup.subset_normalClosure hx

/-- general tool: a group presented by finitely many generators and an r.e. set of relator words embeds in a
finitely presented group (OpenAI's Higman embedding `embeds_presentation`). -/
theorem embeds_of_rp {n : ℕ} {W : Set (List (Fin n × Bool))} (hW : REPred fun w => w ∈ W) :
    ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (i : PresentedGroup (FreeGroup.mk '' W) →* K), Function.Injective i := by
  obtain ⟨e, he, hrange⟩ := re_enum hW []
  let ι : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let rels : Set (FreeGroup ℕ) := FreeGroup.map ι '' (FreeGroup.mk '' W)
  let r : ℕ → OAI.Higman.NormalWords.Raw := fun k =>
    OAI.UniversalFInfinity.RecursiveUniversalThree.substituteRaw ((e k).map fun x => (x.1.val, x.2))
  have hr : Computable r := by
    have h1 : Primrec fun x : Fin n × Bool => (x.1.val, x.2) :=
      Primrec.pair (Primrec.fin_val.comp Primrec.fst) Primrec.snd
    exact (OAI.UniversalFInfinity.RecursiveUniversalThree.substituteRaw_primrec.to_comp).comp
      ((Primrec.list_map Primrec.id (h1.comp Primrec.snd).to₂).to_comp.comp he)
  obtain ⟨K, gK, fpK, j, hj⟩ := OAI.Higman.NormalWords.embeds_presentation r hr
  have hmk : ∀ k, FreeGroup.mk (r k) =
      OAI.UniversalFInfinity.ThreePresentation.substitute (FreeGroup.map ι (FreeGroup.mk (e k))) := fun k => by
    simp only [r, OAI.UniversalFInfinity.RecursiveUniversalThree.mk_substituteRaw, FreeGroup.map.mk]
    rfl
  have hset : Set.range (fun k => FreeGroup.mk (r k)) =
      insert 1 (OAI.UniversalFInfinity.ThreePresentation.substitute '' rels) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      show FreeGroup.mk (r k) ∈ _
      rw [hmk]
      rcases (hrange (e k)).1 ⟨k, rfl⟩ with h | h
      · left; rw [h]; simp [← FreeGroup.one_eq_mk]
      · right; exact ⟨_, ⟨_, ⟨e k, h, rfl⟩, rfl⟩, rfl⟩
    · rintro (rfl | ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩)
      · obtain ⟨k, hk⟩ := (hrange []).2 (Or.inl rfl)
        exact ⟨k, by show FreeGroup.mk (r k) = _; rw [hmk, hk]; simp [← FreeGroup.one_eq_mk]⟩
      · obtain ⟨k, hk⟩ := (hrange w).2 (Or.inr hw)
        exact ⟨k, by show FreeGroup.mk (r k) = _; rw [hmk, hk]⟩
  have hnc : Subgroup.normalClosure (OAI.UniversalFInfinity.ThreePresentation.substitute '' rels) =
      Subgroup.normalClosure (Set.range fun k => FreeGroup.mk (r k)) := by
    rw [hset, normalClosure_insert_one]
  let f1 := OAI.UniversalFInfinity.RecursiveUniversal.rename ι (FreeGroup.mk '' W)
  let f2 := OAI.UniversalFInfinity.ThreePresentation.fromC rels
  let f3 : PresentedGroup (OAI.UniversalFInfinity.ThreePresentation.substitute '' rels) →*
      PresentedGroup (Set.range fun k => FreeGroup.mk (r k)) :=
    (QuotientGroup.quotientMulEquivOfEq hnc).toMonoidHom
  exact ⟨K, gK, fpK, j.comp (f3.comp (f2.comp f1)),
    hj.comp ((QuotientGroup.quotientMulEquivOfEq hnc).injective.comp
      ((OAI.UniversalFInfinity.ThreePresentation.fromC_injective rels).comp
        (OAI.UniversalFInfinity.RecursiveUniversal.rename_injective ι _)))⟩

/-- Mathlib's finite presentation gives readers A and C's own (finitely many relators on `Fin n`). -/
theorem fp_finset (K : Type) [Group K] [Group.IsFinitelyPresented K] :
    ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))), Nonempty (K ≃* PresentedGroup (R : Set (FreeGroup (Fin n)))) := by
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K)
  exact ⟨n, hs.toFinset, ⟨e.trans (by rw [Set.Finite.coe_toFinset])⟩⟩

/-! ## The readers' Corollary 1.2 -/

/-- Reader A's "only if" and "if" for an `H` that is finitely presented and universal in Mathlib's sense. -/
theorem A_iff (H : Type) [Group H] [Group.IsFinitelyPresented H]
    (huniv : ∀ (K : Type) [Group K], Group.IsFinitelyPresented K → ∃ φ : K →* H, Function.Injective φ)
    (G : Type) [Group G] [Group.FG G] : ReaderA.EmbedsIn G H ↔ ReaderA.RecursivelyPresented G := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨n, π, hπ⟩ := fg_surj G
    obtain ⟨S, hS, he⟩ := rp_iso_of_embeds_fp π hπ φ hφ
    exact ⟨n, S, hS, he⟩
  · rintro ⟨n, W, hW, ⟨e⟩⟩
    obtain ⟨K, gK, fpK, i, hi⟩ := embeds_of_rp hW
    obtain ⟨ψ, hψ⟩ := huniv K fpK
    exact ⟨ψ.comp (i.comp e.toMonoidHom), hψ.comp (hi.comp e.injective)⟩

/-- Reader B's "only if" and "if". -/
theorem B_iff (H : Type) [Group H] [Group.IsFinitelyPresented H]
    (huniv : ∀ (K : Type) [Group K], Group.IsFinitelyPresented K → ∃ φ : K →* H, Function.Injective φ)
    (G : Type) [Group G] [Group.FG G] :
    (∃ f : G →* H, Function.Injective f) ↔ ReaderB.RecursivelyPresented G := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨n, π, hπ⟩ := fg_surj G
    obtain ⟨S, hS, hk⟩ := rp_of_embeds_fp π φ hφ
    exact ⟨n, π, hπ, S, hS, hk⟩
  · rintro ⟨n, π, hπ, W, hW, hk⟩
    obtain ⟨K, gK, fpK, i, hi⟩ := embeds_of_rp hW
    obtain ⟨ψ, hψ⟩ := huniv K fpK
    let e : G ≃* PresentedGroup (FreeGroup.mk '' W) :=
      (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans (QuotientGroup.quotientMulEquivOfEq hk)
    exact ⟨ψ.comp (i.comp e.toMonoidHom), hψ.comp (hi.comp e.injective)⟩

/-- Reader A's bundled Theorem 1.1 + Corollary 1.2: closed outright. -/
theorem A_bundled : (type_of% @OAI.UniversalFInfinity.universal_group_of_type_FInfinity.{0}) →
    (type_of% @ReaderA.reading_thm_1_1_and_cor_1_2) := by
  intro _
  obtain ⟨H, gH, ⟨X, tX, t2, conn, cw, hfin, hπ, E, tE, cE, p, hsurj, hcov⟩, hfp, hemb⟩ := strong_main
  have huniv : ∀ (K : Type) [Group K], Group.IsFinitelyPresented K → ∃ φ : K →* H, Function.Injective φ :=
    fun K _ _ => hemb K
  refine ⟨H, gH, ⟨X, tX, t2, cw, hfin, conn, hπ, E, tE, p, hcov.continuous, hcov, hsurj, cE⟩, ?_, ?_⟩
  · intro G _ ⟨n, R, ⟨e⟩⟩
    have := Group.IsFinitelyPresented.equiv e.symm
    exact hemb G
  · intro G _ hG
    exact A_iff H huniv G

/-- Reader B's Corollary 1.2 (with its Theorem 1.1, one `H`): closed outright. -/
theorem B_cor : (type_of% @OAI.UniversalFInfinity.universal_group_of_type_FInfinity.{0}) →
    (type_of% @ReaderB.reading_cor_1_2) := by
  intro _
  obtain ⟨H, gH, ⟨X, tX, t2, conn, cw, hfin, hπ, E, tE, cE, p, hsurj, hcov⟩, hfp, hemb⟩ := strong_main
  have huniv : ∀ (K : Type) [Group K], Group.IsFinitelyPresented K → ∃ φ : K →* H, Function.Injective φ :=
    fun K _ _ => hemb K
  refine ⟨H, gH, ⟨X, tX, cw, conn, hfin, hπ, E, tE, p, hcov, cE⟩, ?_, ?_⟩
  · intro G _ hG
    exact hemb G
  · intro G _ hG
    exact B_iff H huniv G

/-! ## Readers A and C, every `H`: the "if" direction, and the residual -/

/-- Reader A's corollary, "if" direction, for every `H` with the reader's hypotheses. -/
theorem A_cor_if (H : Type) [Group H]
    (huniv : ∀ (G : Type) [Group G], ReaderA.FinitelyPresented G → ReaderA.EmbedsIn G H)
    (G : Type) [Group G] : ReaderA.RecursivelyPresented G → ReaderA.EmbedsIn G H := by
  rintro ⟨n, W, hW, ⟨e⟩⟩
  obtain ⟨K, gK, fpK, i, hi⟩ := embeds_of_rp hW
  obtain ⟨ψ, hψ⟩ := huniv K (fp_finset K)
  exact ⟨ψ.comp (i.comp e.toMonoidHom), hψ.comp (hi.comp e.injective)⟩

/-- Reader A's `reading_cor_1_2` for every `H` that is moreover finitely presented (residual: F∞ ⇒ f.p.). -/
theorem A_cor_of_fp (H : Type) [Group H] [Group.IsFinitelyPresented H] (hH : ReaderA.TypeFInfty H)
    (huniv : ∀ (G : Type) [Group G], ReaderA.FinitelyPresented G → ReaderA.EmbedsIn G H)
    (G : Type) [Group G] [Group.FG G] : ReaderA.EmbedsIn G H ↔ ReaderA.RecursivelyPresented G := by
  refine A_iff H (fun K _ hK => huniv K (fp_finset K)) G

/-- Reader C's corollary, "if" direction, for every `H` with the reader's hypotheses. -/
theorem C_cor_if (H : Type) [Group H]
    (huniv : ∀ (G : Type) [Group G], ReaderC.FInfty.IsFinitelyPresented G → ∃ f : G →* H, Function.Injective f)
    (G : Type) [Group G] : ReaderC.FInfty.IsRecursivelyPresented G → ∃ f : G →* H, Function.Injective f := by
  rintro ⟨n, W, hW, ⟨e⟩⟩
  obtain ⟨K, gK, fpK, i, hi⟩ := embeds_of_rp hW
  obtain ⟨ψ, hψ⟩ := huniv K (fp_finset K)
  exact ⟨ψ.comp (i.comp e.toMonoidHom), hψ.comp (hi.comp e.injective)⟩

/-- Reader C's `reading_finfty_recursive` for every `H` that is moreover finitely presented (same residual). -/
theorem C_cor_of_fp (H : Type) [Group H] [Group.IsFinitelyPresented H] (hH : ReaderC.FInfty.IsTypeFInfty H)
    (huniv : ∀ (G : Type) [Group G], ReaderC.FInfty.IsFinitelyPresented G →
      ∃ f : G →* H, Function.Injective f) :
    ∀ (G : Type) [Group G], ReaderC.FInfty.IsFinitelyGenerated G →
      ((∃ f : G →* H, Function.Injective f) ↔ ReaderC.FInfty.IsRecursivelyPresented G) := by
  intro G _ hG
  haveI : Group.FG G := ⟨hG⟩
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨n, π, hπ⟩ := fg_surj G
    obtain ⟨S, hS, he⟩ := rp_iso_of_embeds_fp π hπ φ hφ
    exact ⟨n, S, hS, he⟩
  · exact C_cor_if H huniv G

end TargetO.FInftyCor

#print axioms TargetO.FInftyCor.strong_main
#print axioms TargetO.FInftyCor.embeds_of_rp
#print axioms TargetO.FInftyCor.A_bundled
#print axioms TargetO.FInftyCor.B_cor
#print axioms TargetO.FInftyCor.A_cor_if
#print axioms TargetO.FInftyCor.A_cor_of_fp
#print axioms TargetO.FInftyCor.C_cor_if
#print axioms TargetO.FInftyCor.C_cor_of_fp
