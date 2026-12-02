import Mathlib

/-!
# Blind reading A of O76: a counterexample to Naimark's problem in ZFC

Theorem 1.1 of the introduction, both sentences, with the text's meanings of
irreducible representation, unitary equivalence and faithful tracial state.
-/

namespace ReaderA

open scoped ComplexOrder

universe u v w x

section Defs

variable (A : Type u) [CStarAlgebra A]

/-- A complex Hilbert space is a complete complex inner product space; a representation of the
C*-algebra `A` on `H` is a (not necessarily unital) `*`-homomorphism `A → B(H)`. -/
abbrev Rep (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  A →⋆ₙₐ[ℂ] (H →L[ℂ] H)

variable {A}

/-- Text: "a representation is irreducible if it is nonzero and has no nontrivial closed
invariant subspace". -/
def IsIrreducible {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Rep A H) : Prop :=
  π ≠ 0 ∧
    ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ a : A, ∀ ξ ∈ M, π a ξ ∈ M) →
      M = ⊥ ∨ M = ⊤

/-- Unitary equivalence: a unitary (surjective linear isometry) `U : H₁ → H₂` intertwining the
two representations, `U π₁(a) = π₂(a) U` for all `a`. -/
def UnitarilyEquivalent {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (π₁ : Rep A H₁) (π₂ : Rep A H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (ξ : H₁), U (π₁ a ξ) = π₂ a (U ξ)

/-- A tracial state: a positive linear functional with `τ 1 = 1` and `τ (a b) = τ (b a)`.
Positivity uses Mathlib's partial order on `ℂ` (`0 ≤ z` iff `z` is real and nonnegative). -/
def IsTracialState (τ : A →ₗ[ℂ] ℂ) : Prop :=
  (∀ a : A, 0 ≤ τ (star a * a)) ∧ τ 1 = 1 ∧ ∀ a b : A, τ (a * b) = τ (b * a)

/-- Text: "A tracial state `τ` is faithful if `τ(a*a) > 0` whenever `a ≠ 0`". -/
def IsFaithfulTracialState (τ : A →ₗ[ℂ] ℂ) : Prop :=
  IsTracialState τ ∧ ∀ a : A, a ≠ 0 → 0 < τ (star a * a)

/-- A closed two-sided (ring) ideal of `A`, as a subset. -/
def IsClosedTwoSidedIdeal (I : Set A) : Prop :=
  (0 : A) ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a ∈ I, -a ∈ I) ∧
    (∀ a ∈ I, ∀ b : A, b * a ∈ I ∧ a * b ∈ I) ∧ IsClosed I

/-- A simple C*-algebra: nonzero, and its only closed two-sided ideals are `{0}` and `A`. -/
def IsSimpleCStar (A : Type u) [CStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : Set A, IsClosedTwoSidedIdeal I → I = {0} ∨ I = Set.univ

/-- `A` is isomorphic (as a C*-algebra) to `K(H)`: there is an injective `*`-homomorphism
`A → B(H)` whose range is exactly the set of compact operators on `H`. -/
def IsIsoToCompacts (A : Type u) [CStarAlgebra A] (H : Type x) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∃ φ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H), Function.Injective φ ∧
    Set.range φ = {T : H →L[ℂ] H | IsCompactOperator (T : H → H)}

end Defs

/-- Theorem 1.1, both sentences. `CStarAlgebra` is Mathlib's class of unital complex
C*-algebras. The representations range over complex Hilbert spaces in arbitrary universes
`v`, `w`, and `H` in the second sentence over universe `x`. -/
theorem reading_main :
    ∃ (A : Type u) (_ : CStarAlgebra A),
      (¬ FiniteDimensional ℂ A) ∧ IsSimpleCStar A ∧
      (∃ τ : A →ₗ[ℂ] ℂ, IsFaithfulTracialState τ) ∧
      (∀ (H₁ : Type v) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
         (H₂ : Type w) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
         (π₁ : Rep A H₁) (π₂ : Rep A H₂),
         IsIrreducible π₁ → IsIrreducible π₂ → UnitarilyEquivalent π₁ π₂) ∧
      (∀ (H : Type x) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
         ¬ IsIsoToCompacts A H) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* C*-algebra. Mathlib's `CStarAlgebra A` is the class of unital complex C*-algebras: a complete
  normed ring with a star operation satisfying the C*-identity, a normed complex algebra with
  compatible star. This says exactly "unital complex C*-algebra", so the word "unital" is
  carried by the class.
* Representation. Taken as a (not necessarily unital) `*`-homomorphism `A → B(H)` into the
  bounded operators of a complex Hilbert space (a complete complex inner product space), i.e.
  Mathlib's `NonUnitalStarAlgHom` into `H →L[ℂ] H` (whose star is the Hilbert adjoint). I did not
  require `π 1 = id`: for a nonzero irreducible representation of a unital algebra `π 1` is a
  nonzero projection with invariant closed range, so `π 1 = id` anyway; allowing non-unital
  representations only makes the hypothesis class larger.
* "Nonzero". The text says "a representation is irreducible if it is nonzero". I read "nonzero"
  as `π ≠ 0` (not merely `H ≠ 0`). Under the reading `H ≠ 0` the zero representation on a one
  dimensional space would count as irreducible and would not be equivalent to a nonzero one, so
  the claim would be false; `π ≠ 0` is the standard meaning.
* Invariant subspace. A closed complex subspace `M` with `π a M ⊆ M` for every `a`; nontrivial
  means `M ≠ 0` and `M ≠ H`.
* Unitary equivalence. A surjective linear isometry (`LinearIsometryEquiv`, i.e. a unitary)
  `U : H₁ → H₂` with `U π₁(a) = π₂(a) U` for all `a`.
* Tracial state. A linear functional `τ : A → ℂ` that is positive (`0 ≤ τ(a* a)` in Mathlib's
  complex partial order, which means `τ(a* a)` is a nonnegative real), with `τ 1 = 1` and
  `τ(ab) = τ(ba)`. I did not require continuity: positive functionals on a C*-algebra are
  automatically bounded. Faithful: `a ≠ 0 → 0 < τ(a* a)`, where `0 < z` in `ℂ` means `z` is a
  positive real; this is literally the text's condition.
* Simple. Nonzero, and every closed two-sided ideal is `0` or `A`. I used ring ideals (closed
  under addition, negation and multiplication on both sides) given as subsets; in a unital
  algebra they are automatically complex subspaces, so this is the usual notion. I required
  `Nontrivial A` (the zero algebra is not simple; it is also excluded by infinite dimension).
* Infinite-dimensional: `¬ FiniteDimensional ℂ A` (as a complex vector space).
* Universes. Lean cannot quantify over Hilbert spaces of all universes in one formula, so the
  theorem is universe polymorphic: `A : Type u`, the two representation spaces in arbitrary
  universes `v` and `w`, and the Hilbert space of the second sentence in universe `x`. Holding
  for all universe choices is the faithful rendering of "all".
* Second sentence. "`A` is not isomorphic to `K(H)`": `K(H)` is not bundled as a C*-algebra in
  Mathlib, so I state that there is no injective `*`-homomorphism `A → B(H)` with range exactly
  the compact operators (`IsCompactOperator`). Such a map is a `*`-isomorphism of `A` onto `K(H)`
  (and is automatically isometric). It is stated as a conjunct about the same `A`.
* No separability assumption is placed on `A`, matching the text.
* No junk values occur: no division, logarithm, `sInf` or subtraction on naturals is used.
-/
