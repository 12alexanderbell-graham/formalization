import Mathlib

/-!
# Blind reading A of O132 (Dixmier's unitarizability problem for discrete groups)

Definitions are written from the introduction excerpt only. The claims are stated as
`reading_…` theorems with `sorry` proofs.
-/

open scoped ComplexOrder

universe u v

namespace ReaderA
namespace Dixmier

/-! ### Bounded functions and invariant means -/

/-- `ℓ^∞(G)`: the bounded complex-valued functions on the (discrete) group `G`, as a complex
subspace of all functions `G → ℂ`. -/
def ellInfty (G : Type u) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  zero_mem' := ⟨0, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

variable {G : Type u} [Group G]

/-- Left translation `(L_g f)(x) = f(g⁻¹ x)` on `ℓ^∞(G)`. -/
def leftTranslate (g : G) (f : ellInfty G) : ellInfty G :=
  ⟨fun x => (f : G → ℂ) (g⁻¹ * x), by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun x => hC _⟩⟩

/-- The constant function `1` in `ℓ^∞(G)`. -/
def constOne : ellInfty G :=
  ⟨fun _ => 1, ⟨1, fun _ => by simp⟩⟩

/-- An invariant mean as in the excerpt: a positive linear functional `m : ℓ^∞(G) → ℂ`
(positive: `f ≥ 0` pointwise implies `m f ≥ 0`, in the order of `ℂ` where `0 ≤ z` means `z`
is a nonnegative real), with `m 1 = 1` and `m (L_g f) = m f` for all `g`, `f`. -/
def IsInvariantMean (m : ellInfty G →ₗ[ℂ] ℂ) : Prop :=
  (∀ f : ellInfty G, (∀ x, 0 ≤ (f : G → ℂ) x) → 0 ≤ m f) ∧
  m (constOne (G := G)) = 1 ∧
  ∀ (g : G) (f : ellInfty G), m (leftTranslate g f) = m f

/-- A discrete group is amenable if it carries an invariant mean. -/
def IsAmenableGroup (G : Type u) [Group G] : Prop :=
  ∃ m : ellInfty G →ₗ[ℂ] ℂ, IsInvariantMean m

/-! ### Representations on complex Hilbert spaces

A representation `π : G → GL(H)` is a monoid hom `G →* (H →L[ℂ] H)ˣ`: the units of the
algebra of bounded operators are exactly the bounded operators with a bounded inverse. -/

section Rep

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniformly bounded: `{‖π g‖ : g ∈ G}` is bounded above. -/
def IsUniformlyBounded (π : G →* (H →L[ℂ] H)ˣ) : Prop :=
  BddAbove (Set.range fun g => ‖((π g : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖)

/-- `|π| = sup_g ‖π g‖` (a real `iSup`; only used together with `IsUniformlyBounded π`, so it
is a genuine supremum; `G` is nonempty). -/
noncomputable def repNorm (π : G →* (H →L[ℂ] H)ˣ) : ℝ :=
  ⨆ g, ‖((π g : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖

/-- Unitarizable: some bounded invertible `S` makes every `S π(g) S⁻¹` unitary, where
`unitary (H →L[ℂ] H)` is the set of `U` with `U† U = 1 = U U†` (`†` the Hilbert adjoint). -/
def IsUnitarizable (π : G →* (H →L[ℂ] H)ˣ) : Prop :=
  ∃ S : (H →L[ℂ] H)ˣ, ∀ g : G,
    ((S : H →L[ℂ] H) * ((π g : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) * ((S⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))
      ∈ unitary (H →L[ℂ] H)

end Rep

/-- A group `G : Type w` is unitarizable (relative to the universe `z`) when every uniformly
bounded representation on every complex Hilbert space `H : Type z` is unitarizable. -/
def IsUnitarizableGroup.{w, z} (G : Type w) [Group G] : Prop :=
  ∀ (H : Type z) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)ˣ), IsUniformlyBounded π → IsUnitarizable π

/-! ### The claims -/

/-- Amenable implies unitarizable (Day, Dixmier), for Hilbert spaces in any universe `v`. -/
theorem reading_amenable_imp_unitarizable (G : Type u) [Group G] (h : IsAmenableGroup G) :
    IsUnitarizableGroup.{u, v} G := sorry

/-- Unitarizable (for Hilbert spaces in the universe of `G`) implies amenable. -/
theorem reading_unitarizable_imp_amenable (G : Type u) [Group G]
    (h : IsUnitarizableGroup.{u, u} G) : IsAmenableGroup G := sorry

/-- Theorem main, first sentence: amenable iff unitarizable. -/
theorem reading_amenable_iff_unitarizable (G : Type u) [Group G] :
    IsAmenableGroup G ↔ IsUnitarizableGroup.{u, u} G := sorry

/-- Theorem main, second sentence: for nonamenable `G` and `ε > 0` there is a representation
with `|π| ≤ 1 + ε` that is not similar to a unitary representation. -/
theorem reading_nonamenable_witness (G : Type u) [Group G] (hG : ¬ IsAmenableGroup G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : G →* (K →L[ℂ] K)ˣ),
      IsUniformlyBounded π ∧ repNorm π ≤ 1 + ε ∧ ¬ IsUnitarizable π := sorry

/-- Theorem main, third sentence: if `G` is countable the Hilbert space may be separable
(with the same bound `|π| ≤ 1 + ε`). -/
theorem reading_nonamenable_witness_separable (G : Type u) [Group G] [Countable G]
    (hG : ¬ IsAmenableGroup G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K) (π : G →* (K →L[ℂ] K)ˣ),
      IsUniformlyBounded π ∧ repNorm π ≤ 1 + ε ∧ ¬ IsUnitarizable π := sorry

end Dixmier
end ReaderA

/-
Ambiguities and choices (reader A).

1. "Discrete group": a bare `[Group G]` with no topology; the discrete topology plays no role
   in the definitions of the excerpt, which are purely algebraic plus `ℓ^∞`.

2. `ℓ^∞(G)`: written as my own complex submodule `ellInfty G` of `G → ℂ` (functions with
   some uniform bound). I did not use Mathlib's `lp` to keep the translation and constant
   function elementary; the norm of `ℓ^∞` is never needed since the excerpt asks only for a
   positive linear functional (positivity forces boundedness anyway).

3. "Positive linear functional": `m` is `ℂ`-linear, and `0 ≤ f` pointwise implies `0 ≤ m f`,
   where `≤` on `ℂ` is Mathlib's scoped `ComplexOrder` (`0 ≤ z` iff `z` is real and
   nonnegative). So positive includes "takes real values on real nonnegative functions".
   Left invariance uses exactly `(L_g f)(x) = f(g⁻¹ x)`.

4. `GL(H)`: the units `(H →L[ℂ] H)ˣ` of the bounded operators, i.e. bounded operators with
   bounded two-sided inverse (by the open mapping theorem, the same as bounded bijections).
   The representation is a monoid hom `G →* (H →L[ℂ] H)ˣ`, so `π(gh) = π(g)π(h)` and
   `π(1) = 1`. No continuity condition is needed since `G` is discrete.

5. Uniformly bounded: `BddAbove (range fun g => ‖π g‖)` with the operator norm. `|π|` is
   `repNorm π = ⨆ g, ‖π g‖` in `ℝ`; to avoid the junk value of a real `iSup` of an unbounded
   family, every statement that uses `repNorm` also asserts `IsUniformlyBounded π`.
   `G` is nonempty (it has `1`), so the supremum is not over an empty set.

6. Unitary: Mathlib's `unitary (H →L[ℂ] H)`, i.e. `star U * U = 1 ∧ U * star U = 1` with
   `star` the Hilbert-space adjoint. Similarity: a unit `S` with `S π(g) S⁻¹` unitary for all
   `g`. The excerpt's "equivalent invariant inner product" reformulation is not stated
   separately (it is introduced with "Equivalently" and is not part of the theorem).
   No bound on `‖S‖‖S⁻¹‖` is imposed, matching the excerpt.

7. Quantifying over "every complex Hilbert space": Lean cannot quantify over all universes
   inside a proposition, so `IsUnitarizableGroup.{w, z}` quantifies over all
   `H : Type z` carrying `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`
   (any instance structure, not only one fixed per type). Choices:
   - amenable ⇒ unitarizable is stated for an arbitrary universe `v` (strongest form);
   - unitarizable ⇒ amenable and the iff use Hilbert spaces in the universe `u` of `G`
     (the weakest hypothesis that still contains the witness, which the theorem says can be
     built on a space in `Type u`); this is the strongest form of that direction I can state
     uniformly. What is lost: the iff is not stated for spaces in universes smaller or larger
     than `G`'s; for smaller universes the converse direction is not claimed (a nonseparable
     witness for a huge `G` might not fit into a smaller universe).
   - the witnesses are required to live in `Type u` as well.

8. "`|π| ≤ 1 + ε`" is rendered as `IsUniformlyBounded π ∧ repNorm π ≤ 1 + ε` (equivalent to
   `∀ g, ‖π g‖ ≤ 1 + ε`). "Not similar to a unitary representation" is `¬ IsUnitarizable π`.

9. Separable: Mathlib's `TopologicalSpace.SeparableSpace K` for the norm topology. The excerpt
   says "may be chosen separable" in the same theorem, so I keep the bound `1 + ε` in the
   separable witness too. Countable: `[Countable G]` (finite groups included; they are
   amenable, so the statement is vacuous for them).

10. The Hilbert space is not required to be nonzero; the zero space only gives unitarizable
    representations, so this does not weaken anything.

Junk-value audit: no subtraction in `ℕ`, no division, no `sInf`; the only `iSup` is
`repNorm`, always guarded by `IsUniformlyBounded`; no `Classical.choose`.
-/
