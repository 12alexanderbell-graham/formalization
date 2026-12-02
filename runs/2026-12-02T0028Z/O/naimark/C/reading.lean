import Mathlib

/-!
# Reader C, target O76: a ZFC counterexample to Naimark's problem

Source: `naimark/sources/excerpts.tex`, abstract and Theorem `na:main`.
Two sentences are formalized: (1) there is a unital infinite-dimensional simple complex C*-algebra
with a faithful tracial state all of whose nonzero irreducible representations are unitarily
equivalent; (2) such an algebra is not isomorphic to K(H) for any complex Hilbert space H.
-/

namespace ReaderC

/-- Positive element of a C*-algebra, in the algebraic form `a = star b * b`. -/
def IsPosElt {A : Type} [NormedRing A] [StarRing A] (a : A) : Prop :=
  ∃ b : A, a = star b * b

/-- A map `π : A → B(H)` is a `*`-homomorphism of complex algebras: additive, complex linear,
multiplicative and `*`-preserving. Unitality is not included here. -/
def IsStarHom (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A → (H →L[ℂ] H)) : Prop :=
  (∀ a b : A, π (a + b) = π a + π b) ∧
  (∀ (c : ℂ) (a : A), π (c • a) = c • π a) ∧
  (∀ a b : A, π (a * b) = π a * π b) ∧
  (∀ a : A, π (star a) = star (π a))

/-- An irreducible representation of the unital algebra `A` on the Hilbert space `H`:
a unital `*`-homomorphism into `B(H)`, with `H` nonzero, such that every closed subspace
invariant under all `π a` is `⊥` or `⊤`. -/
def IsIrrep (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A → (H →L[ℂ] H)) : Prop :=
  IsStarHom A π ∧ π 1 = 1 ∧ Nontrivial H ∧
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ a : A, ∀ v ∈ K, π a v ∈ K) → K = ⊥ ∨ K = ⊤

/-- Unitary equivalence of two representations (possibly on different Hilbert spaces):
there is a unitary (surjective linear isometry) intertwining them. -/
def UnitEquiv (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A → (H₁ →L[ℂ] H₁)) (π₂ : A → (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (v : H₁), U (π₁ a v) = π₂ a (U v)

/-- A faithful tracial state: a continuous complex-linear functional `τ` with `τ 1 = 1`,
positive on positive elements (values are nonnegative reals), tracial `τ (a * b) = τ (b * a)`,
and faithful: `τ (star a * a)` is a strictly positive real for every `a ≠ 0`. -/
def IsFaithfulTracialState (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    (τ : A →L[ℂ] ℂ) : Prop :=
  (∀ a : A, IsPosElt a → ∃ r : ℝ, 0 ≤ r ∧ τ a = (r : ℂ)) ∧
  τ 1 = 1 ∧
  (∀ a b : A, τ (a * b) = τ (b * a)) ∧
  (∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ τ (star a * a) = (r : ℂ))

/-- Simple: every closed two-sided ideal is `⊥` or `⊤`. -/
def IsSimpleCStar (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] : Prop :=
  ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- `A` is a `*`-isomorphic to the algebra `K(H)` of compact operators on `H`: there is a
`*`-homomorphism `φ : A → B(H)` with all values compact, whose restriction is a bijection
from `A` onto the compact operators. -/
def IsIsoToCompacts (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∃ φ : A → (H →L[ℂ] H), IsStarHom A φ ∧ (∀ a : A, IsCompactOperator (⇑(φ a))) ∧
    ∀ T : H →L[ℂ] H, IsCompactOperator (⇑T) → ∃! a : A, φ a = T

/-- Theorem 1.1 of O76, both sentences. -/
theorem reading_naimark :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℂ A) (_ : StarRing A)
      (_ : CStarRing A) (_ : CompleteSpace A),
      -- the first sentence: infinite-dimensional, simple, with a faithful tracial state,
      -- and all nonzero irreducible representations are unitarily equivalent
      (¬ FiniteDimensional ℂ A) ∧ IsSimpleCStar A ∧
      (∃ τ : A →L[ℂ] ℂ, IsFaithfulTracialState A τ) ∧
      (∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
          (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
          (π₁ : A → (H₁ →L[ℂ] H₁)) (π₂ : A → (H₂ →L[ℂ] H₂)),
        IsIrrep A π₁ → IsIrrep A π₂ → UnitEquiv A π₁ π₂) ∧
      -- the second sentence: not isomorphic to K(H) for any complex Hilbert space H
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ IsIsoToCompacts A H) := sorry

/-
Comment block: ambiguities and choices.

1. Positivity. The text does not define positivity. I use the algebraic characterization
   `a = star b * b` (`IsPosElt`), which is equivalent to the spectral definition in a unital
   C*-algebra. A state takes nonnegative real values on positive elements (`τ a = (r : ℂ)`, `0 ≤ r`).
2. Tracial state. Interpreted as `τ (a * b) = τ (b * a)`. Faithful: `τ (star a * a) > 0` for
   `a ≠ 0`, with the value required to be a real number (the text's `>0` presupposes this).
   Unital: `τ 1 = 1`. Continuity is part of the type `A →L[ℂ] ℂ`.
3. Unital, infinite-dimensional: `Ring A` supplies the unit; `¬ FiniteDimensional ℂ A`
   is the infinite-dimensional condition. Mathlib's `NormedRing` does not force `‖1‖ = 1`; the
   C*-identity makes this automatic in a nonzero algebra, so no extra hypothesis is added.
4. Simple: every closed two-sided ideal is `⊥` or `⊤` (`TwoSidedIdeal` is Mathlib's notion for
   noncommutative rings). Closedness is imposed as in the C*-literature. Non-triviality
   of `A` follows from the infinite-dimensionality clause.
5. Representations. A representation is a map `A → B(H)` with the `*`-homomorphism properties
   written by hand (not `A →⋆ₐ[ℂ] B(H)`, to avoid the `StarModule` instance question).
   The text calls a representation irreducible if it is nonzero and has no nontrivial closed
   invariant subspace. I implement "nonzero" as `Nontrivial H`, and additionally require unitality
   `π 1 = 1`. Without unitality the zero representation on a one-dimensional space would count as
   irreducible, so unitality is a necessary repair; for a unital algebra it is the standard convention.
6. Closed invariant subspaces are `Submodule ℂ H` that are closed as sets. `K = ⊥ ∨ K = ⊤` is the
   "no nontrivial closed invariant subspace" condition.
7. Unitary equivalence: a surjective linear isometry `H₁ ≃ₗᵢ[ℂ] H₂` intertwining `π₁` and `π₂`.
   Quantification over all pairs of irreducible representations in `Type` is the reading of
   "all nonzero irreducible representations are unitarily equivalent".
8. K(H). `K(H)` is the set of compact operators in `B(H)`, identified through the `*`-isomorphism
   `φ` onto that set; `∃! a, φ a = T` for each compact `T` gives bijectivity. The text says
   "A is not isomorphic to K(H)"; the truth of this follows from unitality and infinite dimension.
   I did not prove it. The text argues it only as "K(H) is unital only when H is finite-dimensional".
9. The statement is `:= sorry` as required. No definitions use `sInf`, `Real.log`, division or
   integrals, so no junk values arise.
-/

end ReaderC
