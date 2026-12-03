import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

namespace ReaderB

universe u v

/-! ## O132 Dixmier problem, reader B -/

/-- `ℓ^∞(G)` as a complex subspace of `G → ℂ`: the bounded functions. -/
def linfty (G : Type u) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
  zero_mem' := ⟨0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- The constant function `1` in `ℓ^∞(G)`. -/
def linftyOne (G : Type u) : linfty G := ⟨fun _ => 1, ⟨1, fun x => by simp⟩⟩

/-- Left translation `(L_g f)(x) = f(g⁻¹ x)`. -/
def leftTrans {G : Type u} [Group G] (g : G) (f : linfty G) : linfty G :=
  ⟨fun x => f.1 (g⁻¹ * x), by
    obtain ⟨C, hC⟩ := f.2
    exact ⟨C, fun x => hC _⟩⟩

/-- Positive: a function with values in `[0,∞) ⊂ ℂ` goes to `[0,∞) ⊂ ℂ`. -/
def IsPositiveFunctional {G : Type u} (m : linfty G →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : linfty G, (∀ x, 0 ≤ (f.1 x).re ∧ (f.1 x).im = 0) → 0 ≤ (m f).re ∧ (m f).im = 0

/-- Invariant mean as in the excerpt. -/
def IsInvariantMean {G : Type u} [Group G] (m : linfty G →ₗ[ℂ] ℂ) : Prop :=
  IsPositiveFunctional m ∧ m (linftyOne G) = 1 ∧ ∀ (g : G) (f : linfty G), m (leftTrans g f) = m f

/-- Amenable (discrete group; no topology needed). -/
def IsAmenable (G : Type u) [Group G] : Prop :=
  ∃ m : linfty G →ₗ[ℂ] ℂ, IsInvariantMean m

section Rep

variable {G : Type u} [Group G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A representation `π : G → GL(H)`: group homomorphism into the units of the algebra
`H →L[ℂ] H` of bounded operators (units = bounded operators with bounded inverse). -/
abbrev Rep (G : Type u) [Group G] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := G →* (H →L[ℂ] H)ˣ

/-- `|π| ≤ b`: every `‖π g‖ ≤ b`. -/
def NormBoundedBy (π : Rep G H) (b : ℝ) : Prop := ∀ g, ‖((π g : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ≤ b

/-- Uniformly bounded, `sup ‖π g‖ < ∞`, written without a supremum. -/
def UniformlyBounded (π : Rep G H) : Prop := ∃ b : ℝ, NormBoundedBy π b

/-- A bounded operator is unitary: it agrees with a surjective linear isometry. -/
def IsUnitaryOp (T : H →L[ℂ] H) : Prop := ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U x = T x

/-- Unitarizable: some `S ∈ GL(H)` makes every `S π(g) S⁻¹` unitary. -/
def Unitarizable (π : Rep G H) : Prop :=
  ∃ S : (H →L[ℂ] H)ˣ, ∀ g, IsUnitaryOp ((S : H →L[ℂ] H) * (π g : H →L[ℂ] H) * ((S⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))

end Rep

/-- Unitarizable group: all uniformly bounded representations on all complex Hilbert spaces in
universe `v`. -/
def UnitarizableGroup (G : Type u) [Group G] : Prop :=
  ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Rep G H), UniformlyBounded π → Unitarizable π

/-- Amenable implies unitarizable, for Hilbert spaces of every universe. -/
theorem reading_amenable_imp_unitarizable (G : Type u) [Group G] (h : IsAmenable G) :
    UnitarizableGroup.{u, v} G := sorry

/-- Unitarizable (Hilbert spaces in the universe of `G`) implies amenable. -/
theorem reading_unitarizable_imp_amenable (G : Type u) [Group G]
    (h : UnitarizableGroup.{u, u} G) : IsAmenable G := sorry

/-- The iff, at the universe of `G`. -/
theorem reading_amenable_iff_unitarizable (G : Type u) [Group G] :
    IsAmenable G ↔ UnitarizableGroup.{u, u} G := sorry

/-- For nonamenable `G` and every `ε > 0`, a representation with `|π| ≤ 1 + ε` not unitarizable. -/
theorem reading_nonamenable_witness (G : Type u) [Group G] (hG : ¬ IsAmenable G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : Rep G K), NormBoundedBy π (1 + ε) ∧ ¬ Unitarizable π := sorry

/-- Countable case: the Hilbert space may be taken separable. -/
theorem reading_nonamenable_witness_separable (G : Type u) [Group G] [Countable G]
    (hG : ¬ IsAmenable G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : TopologicalSpace.SeparableSpace K)
      (π : Rep G K), NormBoundedBy π (1 + ε) ∧ ¬ Unitarizable π := sorry

/-!
Ambiguities and choices.

* Discrete group: a `Group G` with no topology; every function is continuous, so nothing is lost.
* `ℓ^∞(G)`: the submodule of bounded functions in `G → ℂ`, defined by hand (carrier: a bound
  exists). The mean is a `ℂ`-linear map on it; boundedness of `m` is not assumed (it follows
  from positivity and `m 1 = 1`, and the excerpt does not require it).
* Positive: `f` takes values in the nonnegative reals (re nonnegative, im zero) implies the same for
  `m f`. This avoids the order on `ℂ`.
* `L_g f (x) = f (g⁻¹ * x)` with `leftTrans`; boundedness of the translate is proved inside.
* GL(H): the unit group of `H →L[ℂ] H`, so inverses are bounded by construction; `π` is a
  monoid homomorphism `G →* (H →L[ℂ] H)ˣ`. Norms are operator norms, no junk.
* `|π|`: `sup` is replaced by `NormBoundedBy π b` (all norms at most `b`); uniformly bounded is
  `∃ b`. Then `|π| ≤ 1 + ε` is `NormBoundedBy π (1 + ε)`. No `sSup`/`iSup` is used.
* Unitary operator: `T` agrees with some `U : H ≃ₗᵢ[ℂ] H` (surjective linear isometry), which is
  the usual unitary on a Hilbert space. Similarity: `S π(g) S⁻¹` computed in the unit group's
  coerced operators.
* Unitarizable group: Lean cannot quantify over all Hilbert spaces, only over those of one
  universe `v`. `UnitarizableGroup.{u,v}` ranges over `H : Type v`. Lost: Hilbert spaces in
  universes other than `v`, and (formally) the statement is not literally about all of them.
  Amenable ⇒ unitarizable is stated for every `v` (strongest form). Unitarizable ⇒ amenable and
  the iff use `v = u` (the universe of `G`), which is enough since the witness `ℓ²(G)`-type spaces
  live in `Type u`; this hypothesis is weaker than universe-free unitarizability, so the statement
  is at least as strong as the text's.
* Witness theorems: the Hilbert space `K` is taken in `Type u`, same universe as `G`; the
  existential over typeclass instances is written with anonymous binders. The text allows any
  complex Hilbert space `𝒦`; restricting to `Type u` is a (harmless) strengthening of the
  conclusion, but it is a choice. Separable: `TopologicalSpace.SeparableSpace K` (countable dense
  subset). The bound is `1 + ε`, as in the excerpt. `ε > 0` is a real hypothesis.
* Not unitarizable is `¬ Unitarizable π` for that single `π`.
* ZFC/classical logic: Lean's `Classical` is used implicitly; the excerpt says ZFC.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
# Reader C, target O132: amenability and unitarizability of groups

Reading of the introduction excerpt `dixmier/sources/dixmier.tex`. Statements only;
all proofs are `sorry`.
-/

namespace ReaderC

open scoped ComplexOrder

universe u

/-- ℓ^∞(G): bounded complex-valued functions on `G`, as Mathlib's `lp` with exponent ∞. -/
abbrev LInf (G : Type u) : Type u := lp (fun _ : G => ℂ) ⊤

/-- The constant function `1` in ℓ^∞(G). -/
def oneInf (G : Type u) : LInf G :=
  ⟨fun _ => 1, memℓp_infty_iff.2 ⟨1, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- Left translation `(L_g f)(x) = f(g⁻¹ x)` on ℓ^∞(G). -/
def leftTransl {G : Type u} [Group G] (g : G) (f : LInf G) : LInf G :=
  ⟨fun x => f.1 (g⁻¹ * x), by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 f.2
    exact memℓp_infty_iff.2 ⟨C, by rintro _ ⟨x, rfl⟩; exact hC ⟨g⁻¹ * x, rfl⟩⟩⟩

/-- An invariant mean on a group `G`: a positive linear functional `m` on ℓ^∞(G)
with `m 1 = 1` and `m (L_g f) = m f` for all `g` and `f`. Positivity is the
`ComplexOrder` order on ℂ: a function with all values `≥ 0` (real, nonnegative)
is sent to a value `≥ 0`. -/
structure InvariantMean (G : Type u) [Group G] where
  m : LInf G →ₗ[ℂ] ℂ
  pos : ∀ f : LInf G, (∀ x, (0 : ℂ) ≤ f.1 x) → (0 : ℂ) ≤ m f
  one : m (oneInf G) = 1
  inv : ∀ (g : G) (f : LInf G), m (leftTransl g f) = m f

/-- A discrete group is amenable if it has an invariant mean. (Discreteness is the default:
`G` carries no topology.) -/
def IsAmenableGroup (G : Type u) [Group G] : Prop :=
  Nonempty (InvariantMean G)

/-! ### Representations

GL(K) is the group of units `(K →L[ℂ] K)ˣ`, i.e. bounded invertible operators.
A representation is a group homomorphism `G →* (K →L[ℂ] K)ˣ`. -/

/-- `π` is uniformly bounded with bound `c`: `‖π g‖ ≤ c` for all `g`.
Writing `|π| = sup_g ‖π g‖`, this says `|π| ≤ c`. Uniform boundedness of `π` is
`∃ c, UnifBddBy π c`, which is the same as `|π| < ∞`. -/
def UnifBddBy {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) (c : ℝ) : Prop :=
  ∀ g : G, ‖((π g : (K →L[ℂ] K)ˣ) : K →L[ℂ] K)‖ ≤ c

/-- Uniform boundedness: `∃ c, |π| ≤ c`. -/
def UniformlyBounded {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) : Prop :=
  ∃ c : ℝ, UnifBddBy π c

/-- `π` is unitarizable: there is a bounded invertible `S` (a unit of `K →L[ℂ] K`) such
that every `S (π g) S⁻¹` is unitary. "Unitary" is Mathlib's `unitary (K →L[ℂ] K)`, which
is `{U | star U * U = 1 ∧ U * star U = 1}` with `star` the Hilbert adjoint. -/
def IsSimilarToUnitary {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) : Prop :=
  ∃ S : (K →L[ℂ] K)ˣ, ∀ g : G,
    ((S * π g * S⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K)

/-- A group is unitarizable: every uniformly bounded representation on every complex
Hilbert space (here: every complete inner product space over ℂ in the universe `u`) is
similar to a unitary one. -/
def IsUnitarizableGroup (G : Type u) [Group G] : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : G →* (K →L[ℂ] K)ˣ), UniformlyBounded π → IsSimilarToUnitary π

/-! ### Theorems -/

/-- Amenable implies unitarizable (Day, Dixmier, Sz.-Nagy, as the excerpt states). -/
theorem reading_amenable_implies_unitarizable (G : Type u) [Group G] :
    IsAmenableGroup G → IsUnitarizableGroup G := sorry

/-- Unitarizable implies amenable (Dixmier's question, answered affirmatively). -/
theorem reading_unitarizable_implies_amenable (G : Type u) [Group G] :
    IsUnitarizableGroup G → IsAmenableGroup G := sorry

/-- The iff: a discrete group is amenable if and only if it is unitarizable. -/
theorem reading_iff (G : Type u) [Group G] :
    IsAmenableGroup G ↔ IsUnitarizableGroup G := sorry

/-- For every nonamenable group and every `ε > 0` there is a complex Hilbert space `K`
and a representation `π` with `|π| ≤ 1 + ε` that is not similar to a unitary one. -/
theorem reading_one_plus_eps_witness (G : Type u) [Group G] (hG : ¬ IsAmenableGroup G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : G →* (K →L[ℂ] K)ˣ),
      UnifBddBy π (1 + ε) ∧ ¬ IsSimilarToUnitary π := sorry

/-- For a countable nonamenable group and every `ε > 0`, the witness of the previous
theorem can be chosen with `K` separable. -/
theorem reading_separable_witness (G : Type u) [Group G] [Countable G]
    (hG : ¬ IsAmenableGroup G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K)
      (π : G →* (K →L[ℂ] K)ˣ),
      UnifBddBy π (1 + ε) ∧ ¬ IsSimilarToUnitary π := sorry

end ReaderC

/-!
## Ambiguities and choices (Reader C, O132)

1. Discrete group: `G` is a Mathlib `Group` with no topology, so it is discrete by default.
2. ℓ^∞(G) is `lp (fun _ : G => ℂ) ⊤`. Its elements are bounded functions; the constant `1`
   is `oneInf`, and left translation `leftTransl` is defined by hand. The proof that the
   translate is bounded is included, so no junk element is used.
3. Positivity of a functional on complex ℓ^∞ is read with Mathlib's `ComplexOrder`
   (`0 ≤ z` iff `z.re ≥ 0` and `z.im = 0`). Only nonnegative-valued `f` are constrained.
4. GL(H) is `(H →L[ℂ] H)ˣ`, which is exactly the bounded invertible operators. A
   representation is a `MonoidHom` `G →* GL(H)`, so it is a group homomorphism by
   construction.
5. `|π| = sup_g ‖π g‖`: Mathlib's `iSup` in ℝ is junk on an unbounded range, so I do not
   use it. `UnifBddBy π c` says `|π| ≤ c`, and `UniformlyBounded π` (`∃ c`) says `|π| < ∞`.
   The theorem with `1 + ε` uses `UnifBddBy`, which is the same as `|π| ≤ 1 + ε`.
6. "Unitary": `unitary (K →L[ℂ] K)` (Mathlib), with `star` the Hilbert adjoint, which
   exists because `K` is complete. "Similar": there is a unit `S` with `S π(g) S⁻¹` unitary
   for every `g`. The condition number `‖S‖ ‖S⁻¹‖` is unconstrained, as the excerpt requires.
7. Hilbert spaces: `K` is a `NormedAddCommGroup` with `InnerProductSpace ℂ K` and
   `CompleteSpace K`. "Every complex Hilbert space" is quantified over `Type u`, one fixed
   universe `u`, the universe of `G`. Loss: Hilbert spaces in a different universe are not
   quantified over. For `IsUnitarizableGroup` this is a restriction on the quantifier, not on
   the witnesses. The statements `reading_one_plus_eps_witness` and
   `reading_separable_witness` also use `K : Type u`.
8. Separable: `TopologicalSpace.SeparableSpace K` for the norm topology. The excerpt's
   "if `G` is countable" is `[Countable G]`.
9. "The excerpt allows an uncountable group to have a nonseparable witness": that is only the
   absence of the separable clause, so no hypothesis on `G` is added to the first witness.
10. The equality `1 + ε` is stated with `UnifBddBy` (a `≤` bound) and `ε > 0` real.
11. Abstract's sentence "A discrete group is amenable if and only if every uniformly bounded
    representation on a complex Hilbert space is similar to a unitary representation" is
    `reading_iff`.
-/

end WrapC
