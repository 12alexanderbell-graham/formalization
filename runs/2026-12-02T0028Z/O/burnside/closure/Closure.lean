import Readings.burnside
import ComparatorChallenges.PeriodicGroup

/-! # Target O, family O75 (scope document 247): an infinite finitely presented periodic group. Closures of the
three blind readings of PAPER 1's Theorem 1.1 (both sentences) against the frozen comparator statement
`OAI.SourceBurnside.thm_main` (run 2026-12-02T0028Z).

Bridge: each reader's Steinberg group `St_n(R)`, written from the text's presentation, is isomorphic to OpenAI's
`Steinberg n R` by `PresentedGroup.equivPresentedGroup` along an equivalence of generators, the image of OpenAI's
relator set being exactly the reader's (`relsA`, `relsB`, `relsC`); infinite, finitely presented and periodic transfer
along the isomorphism; the readers' finite-presentation notions follow from Mathlib's `Group.IsFinitelyPresented`.
PAPER 1's Corollary (property (T), nonamenability) and every claim of PAPER 2 (residual finiteness, 2-power orders,
the subgroup `G`) have no frozen statement: `validation/EXTERNAL_O.md`, row O75. -/

open OAI.SourceBurnside

namespace TargetO.Burnside

variable {n : ℕ} {R : Type}

def rootEquiv (n : ℕ) : Root n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun r := ⟨(r.row, r.col), r.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def genEquiv (n : ℕ) (R : Type) : Generator n R ≃ {p : Fin n × Fin n // p.1 ≠ p.2} × R :=
  Equiv.prodCongr (rootEquiv n) (Equiv.refl R)

@[simp] theorem map_letter (p : Root n) (a : R) :
    FreeGroup.map (genEquiv n R) (letter p a) = FreeGroup.of (⟨(p.row, p.col), p.ne⟩, a) := by
  simp [letter, genEquiv, rootEquiv]

/-! ## Transport along an isomorphism -/

theorem transport {G H : Type} [Group G] [Group H] (f : G ≃* H) (hinf : Infinite G)
    (hfp : Group.IsFinitelyPresented G) (hper : Periodic G) :
    Infinite H ∧ Group.IsFinitelyPresented H ∧ ∀ h : H, IsOfFinOrder h := by
  refine ⟨Infinite.of_injective f.symm.symm f.injective, Group.IsFinitelyPresented.equiv f, fun h => ?_⟩
  obtain ⟨m, hm, hgm⟩ := hper (f.symm h)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  have := congrArg f hgm
  simpa [map_pow] using this

theorem fp_finset {G : Type} [Group G] (h : Group.IsFinitelyPresented G) :
    ∃ (k : ℕ) (rels : Finset (FreeGroup (Fin k))),
      Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin k)))) := by
  obtain ⟨k, s, hs, ⟨e⟩⟩ := h.exists_mulEquiv_presentedGroup
  exact ⟨k, hs.toFinset, ⟨by rw [hs.coe_toFinset]; exact e⟩⟩

/-! ## Reader A -/

theorem relsA (n : ℕ) (R : Type) [Ring R] :
    FreeGroup.freeGroupCongr (genEquiv n R) '' {r | SteinbergRel n R r} = ReaderA.stRels n R := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases hw with
    | add p a b =>
      left; left
      exact ⟨p.row, p.col, p.ne, a, b, by simp [ReaderA.xw]⟩
    | commute p q h₁ h₂ a b =>
      left; right
      exact ⟨p.row, p.col, q.row, q.col, p.ne, q.ne, a, b, h₁, h₂,
        by simp [bracket, ReaderA.comm, ReaderA.xw]⟩
    | mul i j k hij hjk hik a b =>
      right
      exact ⟨i, j, k, hij, hjk, hik, a, b,
        by simp [bracket, ReaderA.comm, ReaderA.xw]⟩
  · rintro ((⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, a, b, hjk, hil, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩)
    · exact ⟨_, SteinbergRel.add ⟨i, j, h⟩ a b, by simp [ReaderA.xw]⟩
    · exact ⟨_, SteinbergRel.commute ⟨i, j, hij⟩ ⟨k, l, hkl⟩ hjk hil a b,
        by simp [bracket, ReaderA.comm, ReaderA.xw]⟩
    · exact ⟨_, SteinbergRel.mul i j k hij hjk hik a b,
        by simp [bracket, ReaderA.comm, ReaderA.xw]⟩

noncomputable def isoA (n : ℕ) (R : Type) [Ring R] : Steinberg n R ≃* ReaderA.St n R :=
  (PresentedGroup.equivPresentedGroup {r | SteinbergRel n R r} (genEquiv n R)).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure (relsA n R)))

theorem closure_A_first (hF : type_of% @thm_main) : type_of% @ReaderA.reading_paper1_thm_1_1_first := by
  obtain ⟨G, _, hinf, hfp, hper⟩ := hF.2
  obtain ⟨-, hfp', hper'⟩ := transport (MulEquiv.refl G) hinf hfp hper
  exact ⟨G, inferInstance, hinf, fp_finset hfp', hper'⟩

theorem closure_A_second (hF : type_of% @thm_main) : type_of% @ReaderA.reading_paper1_thm_1_1_second := by
  obtain ⟨R, _, _, hinf, hfp, hper⟩ := hF.1
  obtain ⟨hinf', hfp', hper'⟩ := transport (isoA 12 R) hinf hfp hper
  exact ⟨R, inferInstance, inferInstance, hinf', fp_finset hfp', hper'⟩

/-! ## Reader B -/

theorem relsB (n : ℕ) (R : Type) [Ring R] :
    FreeGroup.freeGroupCongr (genEquiv n R) '' {r | SteinbergRel n R r} = ReaderB.stRels n R := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases hw with
    | add p a b =>
      left; left
      exact ⟨p.row, p.col, p.ne, a, b, by simp [ReaderB.xg]⟩
    | commute p q h₁ h₂ a b =>
      left; right
      exact ⟨p.row, p.col, q.row, q.col, p.ne, q.ne, h₁, h₂, a, b, by simp [bracket, ReaderB.xg]⟩
    | mul i j k hij hjk hik a b =>
      right
      exact ⟨i, j, k, hij, hjk, hik, a, b, by simp [bracket, ReaderB.xg]⟩
  · rintro ((⟨i, j, h, a, b, rfl⟩ | ⟨i, j, k, l, hij, hkl, hjk, hil, a, b, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, a, b, rfl⟩)
    · exact ⟨_, SteinbergRel.add ⟨i, j, h⟩ a b, by simp [ReaderB.xg]⟩
    · exact ⟨_, SteinbergRel.commute ⟨i, j, hij⟩ ⟨k, l, hkl⟩ hjk hil a b, by simp [bracket, ReaderB.xg]⟩
    · exact ⟨_, SteinbergRel.mul i j k hij hjk hik a b, by simp [bracket, ReaderB.xg]⟩

noncomputable def isoB (n : ℕ) (R : Type) [Ring R] : Steinberg n R ≃* ReaderB.St n R :=
  (PresentedGroup.equivPresentedGroup {r | SteinbergRel n R r} (genEquiv n R)).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure (relsB n R)))

theorem fpB {G : Type} [Group G] (h : Group.IsFinitelyPresented G) : ReaderB.OrdinarilyFinitelyPresented G := by
  obtain ⟨k, rels, ⟨e⟩⟩ := fp_finset h
  exact ⟨Fin k, inferInstance, rels, ⟨e⟩⟩

theorem closure_B_first (hF : type_of% @thm_main) : type_of% @ReaderB.readingP1Theorem1_1_first := by
  obtain ⟨G, _, hinf, hfp, hper⟩ := hF.2
  obtain ⟨-, hfp', hper'⟩ := transport (MulEquiv.refl G) hinf hfp hper
  exact ⟨G, inferInstance, hinf, fpB hfp', hper'⟩

theorem closure_B_second (hF : type_of% @thm_main) : type_of% @ReaderB.readingP1Theorem1_1_second := by
  obtain ⟨R, _, _, hinf, hfp, hper⟩ := hF.1
  obtain ⟨hinf', hfp', hper'⟩ := transport (isoB 12 R) hinf hfp hper
  exact ⟨R, inferInstance, inferInstance, hinf', fpB hfp', hper'⟩

/-! ## Reader C (one theorem: PAPER 1's second sentence) -/

theorem xgenC {i j : Fin n} (h : i ≠ j) (a : R) [Ring R] :
    ReaderC.xgen n R i j a = FreeGroup.of (⟨(i, j), h⟩, a) := by
  simp [ReaderC.xgen, h]

theorem relsC (n : ℕ) (R : Type) [Ring R] :
    FreeGroup.freeGroupCongr (genEquiv n R) '' {r | SteinbergRel n R r} = ReaderC.StRels n R := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases hw with
    | add p a b =>
      left; left
      exact ⟨p.row, p.col, a, b, p.ne, by simp [xgenC p.ne]⟩
    | commute p q h₁ h₂ a b =>
      left; right
      exact ⟨p.row, p.col, q.row, q.col, a, b, p.ne, q.ne, h₁, h₂,
        by simp [bracket, ReaderC.comm, xgenC p.ne, xgenC q.ne]⟩
    | mul i j k hij hjk hik a b =>
      right
      exact ⟨i, j, k, a, b, hij, hjk, hik, by simp [bracket, ReaderC.comm, xgenC hij, xgenC hjk, xgenC hik]⟩
  · rintro ((⟨i, j, a, b, h, rfl⟩ | ⟨i, j, k, l, a, b, hij, hkl, hjk, hil, rfl⟩) |
      ⟨i, j, k, a, b, hij, hjk, hik, rfl⟩)
    · exact ⟨_, SteinbergRel.add ⟨i, j, h⟩ a b, by simp [xgenC h]⟩
    · exact ⟨_, SteinbergRel.commute ⟨i, j, hij⟩ ⟨k, l, hkl⟩ hjk hil a b,
        by simp [bracket, ReaderC.comm, xgenC hij, xgenC hkl]⟩
    · exact ⟨_, SteinbergRel.mul i j k hij hjk hik a b,
        by simp [bracket, ReaderC.comm, xgenC hij, xgenC hjk, xgenC hik]⟩

noncomputable def isoC (n : ℕ) (R : Type) [Ring R] : Steinberg n R ≃* ReaderC.Steinberg n R :=
  (PresentedGroup.equivPresentedGroup {r | SteinbergRel n R r} (genEquiv n R)).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure (relsC n R)))

theorem closure_C (hF : type_of% @thm_main) : type_of% @ReaderC.reading_O75_p1_thm11 := by
  obtain ⟨R, _, _, hinf, hfp, hper⟩ := hF.1
  obtain ⟨hinf', hfp', hper'⟩ := transport (isoC 12 R) hinf hfp hper
  exact ⟨R, inferInstance, inferInstance, hinf', hfp', hper'⟩

end TargetO.Burnside

#print axioms TargetO.Burnside.closure_A_first
#print axioms TargetO.Burnside.closure_A_second
#print axioms TargetO.Burnside.closure_B_first
#print axioms TargetO.Burnside.closure_B_second
#print axioms TargetO.Burnside.closure_C
