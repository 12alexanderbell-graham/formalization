import Readings.dixmier
import ComparatorChallenges.Dixmier

/-!
# Closure of the `dixmier` readings against `Dixmier` (separable witness, bound 101)

Frozen statement: `OAI.Dixmier.main_theorem_all_universes : MainTheorem.{u,v}` (file
`ComparatorChallenges/Dixmier.lean`, scope document 251, row "Separable nonunitarizable witnesses for
countable nonamenable groups"): a countable discrete nonamenable group has a separable witness with
`∀ g, ‖π g‖ ≤ 101`. This module is separate from `ClosureAll.lean` because both challenges declare
`OAI.Dixmier.Amenable`, `SimilarToUnitary`, … The bridges are copies of those in `ClosureAll.lean`.

## Links
No reading theorem is closed by this challenge alone in full: every reader states its separable
witness with the bound `1 + ε` for every `ε > 0` (the excerpt's "may be chosen separable" in the same
theorem). Those readings are CLOSED against `DixmierAllDiscrete` (`ClosureAll.lean`,
`closure_{A,B}_nonamenable_witness_separable`, `closure_C_separable_witness`).
From `Dixmier.lean` alone the cheapest consequence is proved: the readers' separable witness
statements for `ε ≥ 100`
(`closure_sep_A/B/C_witness_separable_eps_ge_100`). For `0 < ε < 100` the bound 101 does not give
`1 + ε`; no gap theorem is possible (the frozen statement is consistent with the reading), this is a
strength difference covered by the other challenge, disclosed in the scope document ("a separate
linked statement records a separable witness with uniform bound 101").
Hypotheses match: `amenable_iff_A/B/C` (no `sorry`) identify the frozen `Amenable` with each reader's
amenability, `similar_iff_isoSim`, `isoSim_iff_A/B/C` the non-similarity conclusions.
-/

namespace DixmierClosureSep

universe u v w

open scoped BoundedContinuousFunction

/-! ## Bridge 1: similarity to a unitary representation -/

section Similar

variable {G : Type u} [Group G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation by a unit of `H →L[ℂ] H` makes every `ρ g` isometric. -/
def IsoSim (ρ : G →* (H →L[ℂ] H)) : Prop :=
  ∃ S : (H →L[ℂ] H)ˣ, ∀ (g : G) (x : H),
    ‖((S : H →L[ℂ] H) * ρ g * ((S⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)) x‖ = ‖x‖

/-- The frozen `SimilarToUnitary` (an isomorphism `S : H ≃L[ℂ] H` with `S ρ(g) S⁻¹` isometric)
is conjugation by a unit making every `ρ g` isometric. -/
theorem similar_iff_isoSim (ρ : G →* (H →L[ℂ] H)) :
    OAI.Dixmier.SimilarToUnitary ρ ↔ IsoSim ρ := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℂ H |>.symm S, fun g x => hS g x⟩
  · rintro ⟨S, hS⟩
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℂ H S, fun g x => hS g x⟩

/-- An isometric unit of `H →L[ℂ] H` is unitary. -/
theorem mem_unitary_of_isometric (T : (H →L[ℂ] H)ˣ) (h : ∀ x, ‖(T : H →L[ℂ] H) x‖ = ‖x‖) :
    (T : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  refine IsUnit.mem_unitary_of_star_mul_self T.isUnit ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp h

/-- An isometric unit agrees with a linear isometry equivalence. -/
theorem isUnitaryOpB_of_isometric (T : (H →L[ℂ] H)ˣ) (h : ∀ x, ‖(T : H →L[ℂ] H) x‖ = ‖x‖) :
    ReaderB.IsUnitaryOp (T : H →L[ℂ] H) := by
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨(T : H →L[ℂ] H).toLinearMap, h⟩ ?_, fun x => rfl⟩
  intro y
  refine ⟨((T⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y, ?_⟩
  show ((T * T⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) y = y
  simp

theorem coeHom_comp_toHomUnits (ρ : G →* (H →L[ℂ] H)) :
    (Units.coeHom (H →L[ℂ] H)).comp ρ.toHomUnits = ρ :=
  MonoidHom.ext fun _ => rfl

theorem isoSim_iff_A (π : G →* (H →L[ℂ] H)ˣ) :
    IsoSim ((Units.coeHom (H →L[ℂ] H)).comp π) ↔ ReaderA.Dixmier.IsUnitarizable π := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, fun g => mem_unitary_of_isometric (S * π g * S⁻¹) (hS g)⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, fun g x => ContinuousLinearMap.norm_map_of_mem_unitary (hS g) x⟩

theorem isoSim_iff_B (π : G →* (H →L[ℂ] H)ˣ) :
    IsoSim ((Units.coeHom (H →L[ℂ] H)).comp π) ↔ ReaderB.Unitarizable π := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, fun g => isUnitaryOpB_of_isometric (S * π g * S⁻¹) (hS g)⟩
  · rintro ⟨S, hS⟩
    refine ⟨S, fun g x => ?_⟩
    obtain ⟨U, hU⟩ := hS g
    rw [← U.norm_map x, hU x]
    rfl

end Similar

theorem isoSim_iff_C {G : Type u} [Group G] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : G →* (H →L[ℂ] H)ˣ) :
    IsoSim ((Units.coeHom (H →L[ℂ] H)).comp π) ↔ ReaderC.IsSimilarToUnitary π := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, fun g => mem_unitary_of_isometric (S * π g * S⁻¹) (hS g)⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, fun g x => ContinuousLinearMap.norm_map_of_mem_unitary (hS g) x⟩


/-! ## Bridge 4: amenability (frozen: `G →ᵇ ℂ` on a discrete `G`; readers: `ℓ^∞(G)`) -/

section Amen

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]

noncomputable def bcfOfA : ReaderA.Dixmier.ellInfty G →ₗ[ℂ] (G →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f : G → ℂ)
    (Classical.choose (show ∃ C : ℝ, ∀ x, ‖(f : G → ℂ) x‖ ≤ C from f.2))
    (Classical.choose_spec (show ∃ C : ℝ, ∀ x, ‖(f : G → ℂ) x‖ ≤ C from f.2))
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

def aOfBcf : (G →ᵇ ℂ) →ₗ[ℂ] ReaderA.Dixmier.ellInfty G where
  toFun f := ⟨f, ‖f‖, fun x => f.norm_coe_le_norm x⟩
  map_add' f g := rfl
  map_smul' c f := rfl

noncomputable def bcfOfB : ReaderB.linfty G →ₗ[ℂ] (G →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (f : G → ℂ)
    (Classical.choose (show ∃ C : ℝ, ∀ x, ‖(f : G → ℂ) x‖ ≤ C from f.2))
    (Classical.choose_spec (show ∃ C : ℝ, ∀ x, ‖(f : G → ℂ) x‖ ≤ C from f.2))
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

def bOfBcf : (G →ᵇ ℂ) →ₗ[ℂ] ReaderB.linfty G where
  toFun f := ⟨f, ‖f‖, fun x => f.norm_coe_le_norm x⟩
  map_add' f g := rfl
  map_smul' c f := rfl

noncomputable def bcfOfC : ReaderC.LInf G →ₗ[ℂ] (G →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun x => f x) ‖f‖
    (fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

def cOfBcf : (G →ᵇ ℂ) →ₗ[ℂ] ReaderC.LInf G where
  toFun f := ⟨fun x => f x, memℓp_infty ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩
  map_add' f g := rfl
  map_smul' c f := rfl

theorem amenable_iff_A : OAI.Dixmier.Amenable G ↔ ReaderA.Dixmier.IsAmenableGroup G := by
  constructor
  · rintro ⟨m, h1, hpos, hinv⟩
    refine ⟨m ∘ₗ bcfOfA G, ?_, ?_, ?_⟩
    · intro f hf
      have := hpos (bcfOfA G f) (fun x => by
        have := Complex.nonneg_iff.1 (hf x); exact ⟨this.1, this.2.symm⟩)
      exact Complex.nonneg_iff.2 ⟨this.1, this.2.symm⟩
    · have : bcfOfA G ReaderA.Dixmier.constOne = BoundedContinuousFunction.const G 1 := by
        ext x; rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro g f
      have : bcfOfA G (ReaderA.Dixmier.leftTranslate g f) =
          OAI.Dixmier.leftTranslate g (bcfOfA G f) := by ext x; rfl
      simp only [LinearMap.comp_apply, this, hinv]
  · rintro ⟨m, hpos, h1, hinv⟩
    refine ⟨m ∘ₗ aOfBcf G, ?_, ?_, ?_⟩
    · have : aOfBcf G (BoundedContinuousFunction.const G 1) = ReaderA.Dixmier.constOne := rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro f hf
      have := hpos (aOfBcf G f) (fun x => Complex.nonneg_iff.2 ⟨(hf x).1, (hf x).2.symm⟩)
      have := Complex.nonneg_iff.1 this
      exact ⟨this.1, this.2.symm⟩
    · intro g f
      have : aOfBcf G (OAI.Dixmier.leftTranslate g f) =
          ReaderA.Dixmier.leftTranslate g (aOfBcf G f) := rfl
      simp only [LinearMap.comp_apply, this, hinv]

theorem amenable_iff_B : OAI.Dixmier.Amenable G ↔ ReaderB.IsAmenable G := by
  constructor
  · rintro ⟨m, h1, hpos, hinv⟩
    refine ⟨m ∘ₗ bcfOfB G, ?_, ?_, ?_⟩
    · intro f hf
      exact hpos (bcfOfB G f) hf
    · have : bcfOfB G (ReaderB.linftyOne G) = BoundedContinuousFunction.const G 1 := by
        ext x; rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro g f
      have : bcfOfB G (ReaderB.leftTrans g f) =
          OAI.Dixmier.leftTranslate g (bcfOfB G f) := by ext x; rfl
      simp only [LinearMap.comp_apply, this, hinv]
  · rintro ⟨m, hpos, h1, hinv⟩
    refine ⟨m ∘ₗ bOfBcf G, ?_, ?_, ?_⟩
    · have : bOfBcf G (BoundedContinuousFunction.const G 1) = ReaderB.linftyOne G := rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro f hf
      exact hpos (bOfBcf G f) hf
    · intro g f
      have : bOfBcf G (OAI.Dixmier.leftTranslate g f) = ReaderB.leftTrans g (bOfBcf G f) := rfl
      simp only [LinearMap.comp_apply, this, hinv]

theorem amenable_iff_C : OAI.Dixmier.Amenable G ↔ ReaderC.IsAmenableGroup G := by
  constructor
  · rintro ⟨m, h1, hpos, hinv⟩
    refine ⟨⟨m ∘ₗ bcfOfC G, ?_, ?_, ?_⟩⟩
    · intro f hf
      have := hpos (bcfOfC G f) (fun x => by
        have := Complex.nonneg_iff.1 (hf x); exact ⟨this.1, this.2.symm⟩)
      exact Complex.nonneg_iff.2 ⟨this.1, this.2.symm⟩
    · have : bcfOfC G (ReaderC.oneInf G) = BoundedContinuousFunction.const G 1 := by
        ext x; rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro g f
      have : bcfOfC G (ReaderC.leftTransl g f) =
          OAI.Dixmier.leftTranslate g (bcfOfC G f) := by ext x; rfl
      simp only [LinearMap.comp_apply, this, hinv]
  · rintro ⟨⟨m, hpos, h1, hinv⟩⟩
    refine ⟨m ∘ₗ cOfBcf G, ?_, ?_, ?_⟩
    · have : cOfBcf G (BoundedContinuousFunction.const G 1) = ReaderC.oneInf G := rfl
      simp only [LinearMap.comp_apply, this, h1]
    · intro f hf
      have := hpos (cOfBcf G f) (fun x => Complex.nonneg_iff.2 ⟨(hf x).1, (hf x).2.symm⟩)
      have := Complex.nonneg_iff.1 this
      exact ⟨this.1, this.2.symm⟩
    · intro g f
      have : cOfBcf G (OAI.Dixmier.leftTranslate g f) = ReaderC.leftTransl g (cOfBcf G f) := rfl
      simp only [LinearMap.comp_apply, this, hinv]

end Amen

/-! ## Reader witnesses for `ε ≥ 100` from the bound-101 separable witness -/

theorem closure_sep_A_witness_separable_eps_ge_100 (G : Type u) [Group G] [Countable G]
    (hG : ¬ ReaderA.Dixmier.IsAmenableGroup G) (ε : ℝ) (hε : 100 ≤ ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (π : G →* (K →L[ℂ] K)ˣ),
      ReaderA.Dixmier.IsUniformlyBounded π ∧ ReaderA.Dixmier.repNorm π ≤ 1 + ε ∧
        ¬ ReaderA.Dixmier.IsUnitarizable π := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, i4, ρ, hb, hns⟩ :=
    OAI.Dixmier.main_theorem_all_universes.{u, u} G (fun h => hG ((amenable_iff_A G).1 h))
  have hb' : ∀ g, ‖ρ g‖ ≤ 1 + ε := fun g => (hb g).trans (by linarith)
  refine ⟨H, i1, i2, i3, i4, ρ.toHomUnits, ⟨1 + ε, by rintro _ ⟨g, rfl⟩; exact hb' g⟩,
    ciSup_le hb', fun h => hns ?_⟩
  have h2 := (isoSim_iff_A ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

theorem closure_sep_B_witness_separable_eps_ge_100 (G : Type u) [Group G] [Countable G]
    (hG : ¬ ReaderB.IsAmenable G) (ε : ℝ) (hε : 100 ≤ ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (π : ReaderB.Rep G K), ReaderB.NormBoundedBy π (1 + ε) ∧ ¬ ReaderB.Unitarizable π := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, i4, ρ, hb, hns⟩ :=
    OAI.Dixmier.main_theorem_all_universes.{u, u} G (fun h => hG ((amenable_iff_B G).1 h))
  refine ⟨H, i1, i2, i3, i4, ρ.toHomUnits, fun g => (hb g).trans (by linarith), fun h => hns ?_⟩
  have h2 := (isoSim_iff_B ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

theorem closure_sep_C_witness_separable_eps_ge_100 (G : Type u) [Group G] [Countable G]
    (hG : ¬ ReaderC.IsAmenableGroup G) (ε : ℝ) (hε : 100 ≤ ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K)
      (π : G →* (K →L[ℂ] K)ˣ),
      ReaderC.UnifBddBy π (1 + ε) ∧ ¬ ReaderC.IsSimilarToUnitary π := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, i4, ρ, hb, hns⟩ :=
    OAI.Dixmier.main_theorem_all_universes.{u, u} G (fun h => hG ((amenable_iff_C G).1 h))
  refine ⟨H, i1, i2, i3, i4, ρ.toHomUnits, fun g => (hb g).trans (by linarith), fun h => hns ?_⟩
  have h2 := (isoSim_iff_C ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

end DixmierClosureSep

#print axioms DixmierClosureSep.closure_sep_A_witness_separable_eps_ge_100
#print axioms DixmierClosureSep.closure_sep_B_witness_separable_eps_ge_100
#print axioms DixmierClosureSep.closure_sep_C_witness_separable_eps_ge_100
#print axioms DixmierClosureSep.amenable_iff_A
#print axioms DixmierClosureSep.amenable_iff_B
#print axioms DixmierClosureSep.amenable_iff_C
#print axioms DixmierClosureSep.similar_iff_isoSim
