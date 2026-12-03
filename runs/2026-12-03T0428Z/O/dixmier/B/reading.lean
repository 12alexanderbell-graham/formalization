import Mathlib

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
