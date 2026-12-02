import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of naimark, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/naimark/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0028Z/O/naimark/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0028Z/O/naimark/C/reading.lean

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
