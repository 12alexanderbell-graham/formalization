import Mathlib

open scoped ComplexOrder

namespace ReaderB

universe u

/-- A representation of `A` on the complex Hilbert space `H`: a (not necessarily unital)
`*`-homomorphism into the bounded operators. -/
abbrev Rep (A : Type) [CStarAlgebra A] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := A →⋆ₙₐ[ℂ] (H →L[ℂ] H)

/-- Irreducible (text): nonzero, and no closed invariant subspace other than `0` and `H`. -/
def IsIrreducible {A : Type} [CStarAlgebra A] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Rep A H) : Prop :=
  (∃ a, π a ≠ 0) ∧
  ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a, ∀ v ∈ W, π a v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unitary equivalence of representations on possibly different Hilbert spaces. -/
def UnitarilyEquivalent {A : Type} [CStarAlgebra A]
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : Rep A H₁) (π₂ : Rep A H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ a v, π₂ a (U v) = U (π₁ a v)

/-- Simple C*-algebra: no closed two-sided ideals besides `0` and `A`
(and `A ≠ 0`). -/
def IsSimpleCStar (A : Type) [CStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- Faithful tracial state on a unital C*-algebra. -/
structure FaithfulTracialState (A : Type) [CStarAlgebra A] where
  τ : A →ₗ[ℂ] ℂ
  map_one' : τ 1 = 1
  positive : ∀ a, 0 ≤ τ (star a * a)
  tracial : ∀ a b, τ (a * b) = τ (b * a)
  faithful : ∀ a, a ≠ 0 → 0 < τ (star a * a)

/-- The compact operators `K(H)` as a set of bounded operators. -/
def compactOps (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Set (H →L[ℂ] H) := {T | IsCompactOperator T}

/-- `A` is `*`-isomorphic to `K(H)`. -/
def IsoToCompacts (A : Type) [CStarAlgebra A] (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∃ e : A →⋆ₙₐ[ℂ] (H →L[ℂ] H), Function.Injective e ∧ Set.range e = compactOps H

/-- Theorem 1.1, both sentences. -/
theorem readingNaimark :
    ∃ (A : Type) (_ : CStarAlgebra A),
      IsSimpleCStar A ∧ ¬ FiniteDimensional ℂ A ∧ Nonempty (FaithfulTracialState A) ∧
      (∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
         (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
         (π₁ : Rep A H₁) (π₂ : Rep A H₂),
         IsIrreducible π₁ → IsIrreducible π₂ → UnitarilyEquivalent π₁ π₂) ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
         ¬ IsoToCompacts A H) := sorry

end ReaderB

/-!
Comments (reader B, naimark).

Mathlib notions used: `CStarAlgebra A` (complex, unital, complete, C*-identity, `NormedAlgebra ℂ`,
`StarModule ℂ`), which is what "unital complex C*-algebra" means. `A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`
(non-unital star algebra homomorphisms into bounded operators on a complex Hilbert space) for
"representation" (no continuity needed: *-homomorphisms of C*-algebras are automatically
contractive). `IsCompactOperator` for compactness. `TwoSidedIdeal`, `Submodule.IsClosed`.

Ambiguities and choices.
* Hilbert spaces and A live in `Type` (universe 0); the text puts no separability condition, but
  fixing the universe is a formal restriction (arbitrary Hilbert dimension within the universe).
* "Nonzero representation": some `π a ≠ 0` (I did not require unital, nor nondegenerate; for
  irreducible representations this is automatic).
* Irreducible: text's definition, nonzero with no closed invariant subspace except `⊥, ⊤`; invariance
  under all `π a`. Closed subspaces `W` of `H` with `W = ⊥ ∨ W = ⊤` as "trivial".
* Unitary equivalence: a surjective linear isometry `U : H₁ ≃ₗᵢ[ℂ] H₂` intertwining,
  `π₂ a (U v) = U (π₁ a v)`.
* "Simple": no closed two-sided ideals other than `0` and `A`, plus `A` nontrivial (the text does not
  define it; the standard C*-meaning is topological simplicity, which for a C*-algebra is also what
  is meant). Purely algebraic simplicity would be stronger; I did not use it.
* Infinite-dimensional: `¬ FiniteDimensional ℂ A` (algebraic dimension).
* Faithful tracial state: own structure: linear, `τ 1 = 1`, `τ(a*a) ≥ 0` (in `ℂ`'s order from
  `ComplexOrder`, so it also says the value is real), trace property, and `τ(a*a) > 0` for `a ≠ 0`.
  Continuity omitted: a positive functional on a unital C*-algebra is automatically bounded; this
  is equivalent to norm one for states.
* "A not isomorphic to K(H)": there is no injective `*`-homomorphism `A → B(H)` with range exactly
  the compact operators (an algebraic `*`-isomorphism of C*-algebras is automatically isometric).
  `K(H)` is non-unital in general, hence non-unital homomorphisms.
* The final sentence "In particular" is included as the last conjunct of one existential statement.
* Junk values: none used (no division, `sSup`, `Nat.find`, etc.). `A` is quantified together with
  its C*-structure in the existential, so the structure is data of the witness.
-/
