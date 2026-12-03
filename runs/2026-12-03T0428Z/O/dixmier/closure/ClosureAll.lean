import Readings.dixmier
import ComparatorChallenges.DixmierAllDiscrete

/-!
# Closure of the `dixmier` readings against `DixmierAllDiscrete` (target O, run 2026-12-03T0428Z)

Frozen statement: `OAI.Dixmier.current_main_theorem : CurrentMainTheorem.{u,v}` (file
`ComparatorChallenges/DixmierAllDiscrete.lean`, scope document 251). The readers' groups carry no
topology; every use instantiates the frozen theorem with the discrete topology `⊥`. All bridges
below are proved equivalences without `sorry` (see `#print axioms` at the end); only the closures
that use `current_main_theorem` depend on `sorryAx`, i.e. on OpenAI's proof.

## Bridges (definitions of the readers versus the frozen ones)
* `similar_iff_isoSim`, `isoSim_iff_A/B/C`: frozen `SimilarToUnitary ρ` (some `S : H ≃L[ℂ] H` with
  `‖S (ρ g (S.symm x))‖ = ‖x‖`) ↔ reader A/C `∃ S : (H →L[ℂ] H)ˣ, ∀ g, S π(g) S⁻¹ ∈ unitary` ↔ reader B
  (`S π(g) S⁻¹` agrees with a `H ≃ₗᵢ[ℂ] H`), for `ρ = Units.coeHom ∘ π`, resp. `π = ρ.toHomUnits`.
* `unitarizableA_iff`, `unitarizableB_iff` (any Hilbert-space universe `w`), `unitarizableC_iff`
  (universe of `G`): the readers' unitarizable groups ↔ frozen `Unitarizable.{u,w}`.
* `amenable_iff_A/B/C`: frozen `Amenable G` (means on `G →ᵇ ℂ`, any discrete topology) ↔ the
  readers' amenability (means on their `ℓ^∞(G)`: a submodule of `G → ℂ` for A, B; Mathlib's
  `lp _ ∞` for C; positivity via `ComplexOrder` for A, C, via `re ≥ 0 ∧ im = 0` for B).
* `unitarizable_down`: `Unitarizable.{u, max v w} G → Unitarizable.{u, v} G` (transport through
  `ULift` with the inner product `ulInner`; no `sorry`).

## Links (all closed)
| reading | status | frozen theorem used |
|---|---|---|
| `ReaderA.Dixmier.reading_amenable_imp_unitarizable` (any `v`) | closed: `closure_A_amenable_imp_unitarizable` | `current_main_theorem.{u,v}` (iff, →) + `unitarizable_down` |
| `ReaderA.Dixmier.reading_unitarizable_imp_amenable` | closed: `closure_A_unitarizable_imp_amenable` | `current_main_theorem.{u,u}` (iff, ←) |
| `ReaderA.Dixmier.reading_amenable_iff_unitarizable` | closed: `closure_A_amenable_iff_unitarizable` | the two above |
| `ReaderA.Dixmier.reading_nonamenable_witness` | closed: `closure_A_nonamenable_witness` | `current_main_theorem.{u,u}` (witness), `ciSup_le` for `repNorm` |
| `ReaderA.Dixmier.reading_nonamenable_witness_separable` | closed: `closure_A_nonamenable_witness_separable` | same, clause `Countable G → SeparableSpace H` |
| `ReaderB.reading_amenable_imp_unitarizable` (any `v`) | closed: `closure_B_amenable_imp_unitarizable` | as for A |
| `ReaderB.reading_unitarizable_imp_amenable` | closed: `closure_B_unitarizable_imp_amenable` | as for A |
| `ReaderB.reading_amenable_iff_unitarizable` | closed: `closure_B_amenable_iff_unitarizable` | as for A |
| `ReaderB.reading_nonamenable_witness` | closed: `closure_B_nonamenable_witness` | witness clause |
| `ReaderB.reading_nonamenable_witness_separable` | closed: `closure_B_nonamenable_witness_separable` | witness + separability clause |
| `ReaderC.reading_amenable_implies_unitarizable` | closed: `closure_C_amenable_implies_unitarizable` | `current_main_theorem.{u,u}` |
| `ReaderC.reading_unitarizable_implies_amenable` | closed: `closure_C_unitarizable_implies_amenable` | `current_main_theorem.{u,u}` |
| `ReaderC.reading_iff` | closed: `closure_C_iff` | the two above |
| `ReaderC.reading_one_plus_eps_witness` | closed: `closure_C_one_plus_eps_witness` | witness clause |
| `ReaderC.reading_separable_witness` | closed: `closure_C_separable_witness` | witness + separability clause |

## Audit of the frozen statement
1. Universes. `Unitarizable.{u,w}` quantifies over Hilbert spaces in `Type w` only. It is antitone
   in `w` (`unitarizable_down`, unconditional): a larger universe gives a stronger property. Hence in
   `Amenable G ↔ Unitarizable.{u, max u v} G` the direction → is strongest for large `v` and implies
   every smaller universe (this is how the readers' `∀ v` form, including `v < u`, is closed), and the
   direction ← is weakest for large `v` but the theorem is universe-polymorphic, so `v := u` gives the
   strongest available form `Unitarizable.{u,u} G → Amenable G` (all readers state exactly this).
   Neither direction is trivial. Modulo the frozen theorem all universes `≥ u` agree
   (`unitarizable_universe_independent`). Not stated by the frozen file (nor claimed by any reader):
   `Unitarizable.{u,w} G → Amenable G` for `w < u`.
2. `SimilarToUnitary` is the paper's "similar to a unitary representation":
   `similarToUnitary_iff_unitary_conj` (no `sorry`). The isometries `S ρ(g) S⁻¹` are onto because
   `ρ(g⁻¹)` inverts `ρ(g)` (`ρ` is a monoid hom from a group), so they are unitary.
3. `Amenable` constrains only real nonnegative `f`; this is the readers' reading of "positive linear
   functional" (all three), and `amenable_iff_A/B/C` prove the frozen notion equal to each reader's.
   (A `ℂ`-linear map positive on real nonnegative functions is automatically hermitian, so this is the
   usual notion.) Non-vacuity: `amenable_of_finite` (finite groups are amenable, no `sorry`). The other
   side, that some group is NOT amenable in this sense (e.g. `FreeGroup (Fin 2)`, paradoxical
   decomposition), is not proved here (time box); without it the witness clauses could in principle be
   vacuous, but any such degeneracy is shared verbatim with all three readers' definitions, since the
   bridges are equivalences. Missing fact, named: `¬ OAI.Dixmier.Amenable (FreeGroup (Fin 2))` for the
   discrete topology (the proof needs the reduced-word lemma `toWord (of a * w) = a :: toWord w` when
   `toWord w` does not start with `a⁻¹`).
4. Separable witness with bound `1 + ε`: covered by `DixmierAllDiscrete` itself (clause
   `Countable G → SeparableSpace H` sits in the same existential as `∀ g, ‖π g‖ ≤ 1 + ε`), so the
   readers' separable `1 + ε` witnesses are closed here; `Dixmier.lean` (bound 101) alone gives them
   only for `ε ≥ 100` (`ClosureSep.lean`).
5. Witness universe: frozen gives `H : Type (max u v)`; at `v := u` this is `Type u`, the readers'
   universe. The frozen witness may be the zero space only if `¬ SimilarToUnitary` holds there, which
   is impossible (identity `S` works), so the witness is a genuine nonzero space.
-/

namespace DixmierClosureAll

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

/-! ## Bridge 2: unitarizable groups (same Hilbert-space universe `w`) -/

theorem unitarizableA_iff (G : Type u) [Group G] :
    ReaderA.Dixmier.IsUnitarizableGroup.{u, w} G ↔ OAI.Dixmier.Unitarizable.{u, w} G := by
  constructor
  · intro h H _ _ _ ρ hb
    obtain ⟨C, hC⟩ := hb
    have := h H ρ.toHomUnits ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩
    have h2 := (isoSim_iff_A ρ.toHomUnits).2 this
    rw [coeHom_comp_toHomUnits] at h2
    exact (similar_iff_isoSim ρ).2 h2
  · intro h H _ _ _ π hb
    obtain ⟨C, hC⟩ := hb
    have := h H ((Units.coeHom _).comp π) ⟨C, fun g => hC ⟨g, rfl⟩⟩
    exact (isoSim_iff_A π).1 ((similar_iff_isoSim _).1 this)

theorem unitarizableB_iff (G : Type u) [Group G] :
    ReaderB.UnitarizableGroup.{u, w} G ↔ OAI.Dixmier.Unitarizable.{u, w} G := by
  constructor
  · intro h H _ _ _ ρ hb
    obtain ⟨C, hC⟩ := hb
    have := h H ρ.toHomUnits ⟨C, fun g => hC g⟩
    have h2 := (isoSim_iff_B ρ.toHomUnits).2 this
    rw [coeHom_comp_toHomUnits] at h2
    exact (similar_iff_isoSim ρ).2 h2
  · intro h H _ _ _ π hb
    obtain ⟨C, hC⟩ := hb
    have := h H ((Units.coeHom _).comp π) ⟨C, fun g => hC g⟩
    exact (isoSim_iff_B π).1 ((similar_iff_isoSim _).1 this)

theorem unitarizableC_iff (G : Type u) [Group G] :
    ReaderC.IsUnitarizableGroup G ↔ OAI.Dixmier.Unitarizable.{u, u} G := by
  constructor
  · intro h H _ _ _ ρ hb
    obtain ⟨C, hC⟩ := hb
    have := h H ρ.toHomUnits ⟨C, fun g => hC g⟩
    have h2 := (isoSim_iff_C ρ.toHomUnits).2 this
    rw [coeHom_comp_toHomUnits] at h2
    exact (similar_iff_isoSim ρ).2 h2
  · intro h H _ _ _ π hb
    obtain ⟨C, hC⟩ := hb
    have := h H ((Units.coeHom _).comp π) ⟨C, fun g => hC g⟩
    exact (isoSim_iff_C π).1 ((similar_iff_isoSim _).1 this)

/-! ## Bridge 3: universe descent (`ULift`) for the frozen `Unitarizable` -/

/-- The inner product of `H` on `ULift H`. -/
noncomputable def ulInner (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{w} H) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

section Conj

variable {G : Type u} [Group G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Transport of a representation along a linear isometry equivalence `e : K ≃ H`. -/
noncomputable def conjRep (e : K ≃ₗᵢ[ℂ] H) (ρ : G →* (H →L[ℂ] H)) : G →* (K →L[ℂ] K) where
  toFun g := (e.symm.toContinuousLinearEquiv : H →L[ℂ] K).comp
    ((ρ g).comp (e.toContinuousLinearEquiv : K →L[ℂ] H))
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

theorem conjRep_apply (e : K ≃ₗᵢ[ℂ] H) (ρ : G →* (H →L[ℂ] H)) (g : G) (x : K) :
    conjRep e ρ g x = e.symm (ρ g (e x)) := rfl

theorem norm_conjRep_le (e : K ≃ₗᵢ[ℂ] H) (ρ : G →* (H →L[ℂ] H)) (g : G) :
    ‖conjRep e ρ g‖ ≤ ‖ρ g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [conjRep_apply, LinearIsometryEquiv.norm_map, ← e.norm_map x]
  exact (ρ g).le_opNorm (e x)

theorem similar_of_conj (e : K ≃ₗᵢ[ℂ] H) (ρ : G →* (H →L[ℂ] H))
    (h : OAI.Dixmier.SimilarToUnitary (conjRep e ρ)) : OAI.Dixmier.SimilarToUnitary ρ := by
  obtain ⟨S, hS⟩ := h
  refine ⟨(e.symm.toContinuousLinearEquiv.trans S).trans e.toContinuousLinearEquiv, fun g x => ?_⟩
  have := hS g (e.symm x)
  rw [← e.norm_map, LinearIsometryEquiv.norm_map] at this
  simpa [conjRep_apply] using this

end Conj

/-- The frozen `Unitarizable` descends to smaller Hilbert-space universes: a statement about
Hilbert spaces in `Type (max v w)` implies the one about `Type v` (via `ULift`). -/
theorem unitarizable_down (G : Type u) [Group G] (h : OAI.Dixmier.Unitarizable.{u, max v w} G) :
    OAI.Dixmier.Unitarizable.{u, v} G := by
  intro H _ _ _ ρ hb
  obtain ⟨C, hC⟩ := hb
  letI : InnerProductSpace ℂ (ULift.{w} H) := ulInner.{v, w} H
  let e : ULift.{w} H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ulift ℂ H
  exact similar_of_conj e ρ
    (h (ULift.{w} H) (conjRep e ρ) ⟨C, fun g => (norm_conjRep_le e ρ g).trans (hC g)⟩)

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

/-! ## Closures, reader A -/

theorem closure_A_amenable_imp_unitarizable :
    type_of% @ReaderA.Dixmier.reading_amenable_imp_unitarizable.{u, v} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  have hU := ((OAI.Dixmier.current_main_theorem.{u, v} G).1).1 ((amenable_iff_A G).2 h)
  exact (unitarizableA_iff G).2 (unitarizable_down.{u, v, u} G hU)

theorem closure_A_unitarizable_imp_amenable :
    type_of% @ReaderA.Dixmier.reading_unitarizable_imp_amenable.{u} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact (amenable_iff_A G).1
    (((OAI.Dixmier.current_main_theorem.{u, u} G).1).2 ((unitarizableA_iff G).1 h))

theorem closure_A_amenable_iff_unitarizable :
    type_of% @ReaderA.Dixmier.reading_amenable_iff_unitarizable.{u} := fun G _ =>
  ⟨closure_A_amenable_imp_unitarizable.{u, u} G, closure_A_unitarizable_imp_amenable G⟩

theorem closure_A_nonamenable_witness :
    type_of% @ReaderA.Dixmier.reading_nonamenable_witness.{u} := by
  intro G _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, -, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_A G).1 h))
  refine ⟨H, i1, i2, i3, ρ.toHomUnits, ⟨1 + ε, by rintro _ ⟨g, rfl⟩; exact hb g⟩,
    ciSup_le hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_A ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

theorem closure_A_nonamenable_witness_separable :
    type_of% @ReaderA.Dixmier.reading_nonamenable_witness_separable.{u} := by
  intro G _ _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, hsep, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_A G).1 h))
  refine ⟨H, i1, i2, i3, hsep ‹_›, ρ.toHomUnits, ⟨1 + ε, by rintro _ ⟨g, rfl⟩; exact hb g⟩,
    ciSup_le hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_A ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

/-! ## Closures, reader B -/

theorem closure_B_amenable_imp_unitarizable :
    type_of% @ReaderB.reading_amenable_imp_unitarizable.{u, v} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  have hU := ((OAI.Dixmier.current_main_theorem.{u, v} G).1).1 ((amenable_iff_B G).2 h)
  exact (unitarizableB_iff G).2 (unitarizable_down.{u, v, u} G hU)

theorem closure_B_unitarizable_imp_amenable :
    type_of% @ReaderB.reading_unitarizable_imp_amenable.{u} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact (amenable_iff_B G).1
    (((OAI.Dixmier.current_main_theorem.{u, u} G).1).2 ((unitarizableB_iff G).1 h))

theorem closure_B_amenable_iff_unitarizable :
    type_of% @ReaderB.reading_amenable_iff_unitarizable.{u} := fun G _ =>
  ⟨closure_B_amenable_imp_unitarizable.{u, u} G, closure_B_unitarizable_imp_amenable G⟩

theorem closure_B_nonamenable_witness :
    type_of% @ReaderB.reading_nonamenable_witness.{u} := by
  intro G _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, -, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_B G).1 h))
  refine ⟨H, i1, i2, i3, ρ.toHomUnits, hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_B ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

theorem closure_B_nonamenable_witness_separable :
    type_of% @ReaderB.reading_nonamenable_witness_separable.{u} := by
  intro G _ _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, hsep, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_B G).1 h))
  refine ⟨H, i1, i2, i3, hsep ‹_›, ρ.toHomUnits, hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_B ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

/-! ## Closures, reader C -/

theorem closure_C_amenable_implies_unitarizable :
    type_of% @ReaderC.reading_amenable_implies_unitarizable.{u} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact (unitarizableC_iff G).2
    (((OAI.Dixmier.current_main_theorem.{u, u} G).1).1 ((amenable_iff_C G).2 h))

theorem closure_C_unitarizable_implies_amenable :
    type_of% @ReaderC.reading_unitarizable_implies_amenable.{u} := by
  intro G _ h
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact (amenable_iff_C G).1
    (((OAI.Dixmier.current_main_theorem.{u, u} G).1).2 ((unitarizableC_iff G).1 h))

theorem closure_C_iff : type_of% @ReaderC.reading_iff.{u} := fun G _ =>
  ⟨closure_C_amenable_implies_unitarizable G, closure_C_unitarizable_implies_amenable G⟩

theorem closure_C_one_plus_eps_witness :
    type_of% @ReaderC.reading_one_plus_eps_witness.{u} := by
  intro G _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, -, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_C G).1 h))
  refine ⟨H, i1, i2, i3, ρ.toHomUnits, hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_C ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

theorem closure_C_separable_witness :
    type_of% @ReaderC.reading_separable_witness.{u} := by
  intro G _ _ hG ε hε
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨H, i1, i2, i3, ρ, hsep, hb, hns⟩ := (OAI.Dixmier.current_main_theorem.{u, u} G).2 ε hε
    (fun h => hG ((amenable_iff_C G).1 h))
  refine ⟨H, i1, i2, i3, hsep ‹_›, ρ.toHomUnits, hb, fun h => hns ?_⟩
  have h2 := (isoSim_iff_C ρ.toHomUnits).2 h
  rw [coeHom_comp_toHomUnits] at h2
  exact (similar_iff_isoSim ρ).2 h2

/-! ## Audit of the frozen statement -/

section Audit

variable {G : Type u} [Group G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Audit (2): the frozen `SimilarToUnitary` (an isomorphism `S` with every `S ρ(g) S⁻¹`
isometric) is exactly "similar to a unitary representation": some bounded invertible `S` with
every `S ρ(g) S⁻¹` in `unitary (H →L[ℂ] H)` (`star U * U = 1 = U * star U`). Surjectivity of the
isometries is automatic because `ρ(g⁻¹)` inverts `ρ(g)`. No `sorry` involved. -/
theorem similarToUnitary_iff_unitary_conj (ρ : G →* (H →L[ℂ] H)) :
    OAI.Dixmier.SimilarToUnitary ρ ↔ ∃ S : (H →L[ℂ] H)ˣ, ∀ g : G,
      (S : H →L[ℂ] H) * ρ g * ((S⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := (similar_iff_isoSim ρ).1 h
    exact ⟨S, fun g => mem_unitary_of_isometric (S * ρ.toHomUnits g * S⁻¹) (hS g)⟩
  · rintro ⟨S, hS⟩
    exact (similar_iff_isoSim ρ).2
      ⟨S, fun g x => ContinuousLinearMap.norm_map_of_mem_unitary (hS g) x⟩

end Audit

/-- Audit (1), unconditional half: the frozen `Unitarizable.{u, w}` is antitone in the
Hilbert-space universe (`unitarizable_down`), so `Amenable G → Unitarizable.{u, max u v} G`
is strongest for large `v` and `Unitarizable.{u, max u v} G → Amenable G` is strongest at
`v = 0`. Modulo the frozen theorem, all universes `≥ u` agree: -/
theorem unitarizable_universe_independent (G : Type u) [Group G] :
    OAI.Dixmier.Unitarizable.{u, u} G ↔ OAI.Dixmier.Unitarizable.{u, max u v} G := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  constructor
  · intro h
    exact ((OAI.Dixmier.current_main_theorem.{u, v} G).1).1
      (((OAI.Dixmier.current_main_theorem.{u, u} G).1).2 h)
  · exact unitarizable_down.{u, u, max u v} G

/-- Audit (3), non-vacuity of `Amenable`: every finite group is amenable in the frozen sense
(the normalized counting mean). No `sorry` involved. -/
theorem amenable_of_finite (G : Type u) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] : OAI.Dixmier.Amenable G := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let m : (G →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => (Fintype.card G : ℂ)⁻¹ * ∑ x, f x
      map_add' := fun f g => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨m, ?_, ?_, ?_⟩
  · show (Fintype.card G : ℂ)⁻¹ * ∑ _x : G, (1 : ℂ) = 1
    simp [hc]
  · intro f hf
    have hre : ∀ x, f x = ((f x).re : ℂ) := fun x => Complex.ext (by simp) (by simp [(hf x).2])
    have : m f = (((Fintype.card G : ℝ)⁻¹ * ∑ x, (f x).re : ℝ) : ℂ) := by
      show (Fintype.card G : ℂ)⁻¹ * ∑ x, f x = _
      conv_lhs => arg 2; arg 2; ext x; rw [hre x]
      push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => (hf x).1), rfl⟩
  · intro g f
    show (Fintype.card G : ℂ)⁻¹ * ∑ x, f (g⁻¹ * x) = (Fintype.card G : ℂ)⁻¹ * ∑ x, f x
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => f x))

/-- Named open fact (audit 3, not proved here): some group, e.g. `FreeGroup (Fin 2)` with the
discrete topology, is nonamenable in the frozen sense, so the witness clauses are not vacuous. -/
def FreeGroupNonamenable : Prop :=
  ∀ [TopologicalSpace (FreeGroup (Fin 2))] [DiscreteTopology (FreeGroup (Fin 2))],
    ¬ OAI.Dixmier.Amenable (FreeGroup (Fin 2))

end DixmierClosureAll

#print axioms DixmierClosureAll.closure_A_amenable_imp_unitarizable
#print axioms DixmierClosureAll.closure_A_unitarizable_imp_amenable
#print axioms DixmierClosureAll.closure_A_amenable_iff_unitarizable
#print axioms DixmierClosureAll.closure_A_nonamenable_witness
#print axioms DixmierClosureAll.closure_A_nonamenable_witness_separable
#print axioms DixmierClosureAll.closure_B_amenable_imp_unitarizable
#print axioms DixmierClosureAll.closure_B_unitarizable_imp_amenable
#print axioms DixmierClosureAll.closure_B_amenable_iff_unitarizable
#print axioms DixmierClosureAll.closure_B_nonamenable_witness
#print axioms DixmierClosureAll.closure_B_nonamenable_witness_separable
#print axioms DixmierClosureAll.closure_C_amenable_implies_unitarizable
#print axioms DixmierClosureAll.closure_C_unitarizable_implies_amenable
#print axioms DixmierClosureAll.closure_C_iff
#print axioms DixmierClosureAll.closure_C_one_plus_eps_witness
#print axioms DixmierClosureAll.closure_C_separable_witness
#print axioms DixmierClosureAll.similarToUnitary_iff_unitary_conj
#print axioms DixmierClosureAll.unitarizable_down
#print axioms DixmierClosureAll.unitarizable_universe_independent
#print axioms DixmierClosureAll.amenable_iff_A
#print axioms DixmierClosureAll.amenable_iff_B
#print axioms DixmierClosureAll.amenable_iff_C
#print axioms DixmierClosureAll.unitarizableA_iff
#print axioms DixmierClosureAll.unitarizableB_iff
#print axioms DixmierClosureAll.unitarizableC_iff
#print axioms DixmierClosureAll.amenable_of_finite
