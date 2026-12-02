import Mathlib

/-!
# Blind reading A of O78: counterexamples to the duality conjecture for metric entropy

Covering numbers `N(A,B)`, polars, origin-symmetric convex bodies, Theorem 1.1, the conjectured
inequality (eq. duality-conjecture) as a definition, and the failure of its upper bound for every
pair of absolute constants.
-/

namespace ReaderA

open scoped Pointwise

/-- `ℝⁿ` with its Euclidean inner product. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- `N(A,B) = N`: some `N` translates `x + B` (translation vectors `x` anywhere in `ℝⁿ`) cover `A`,
and no smaller number of translates covers `A`. Stated as a relation rather than via `sInf`. -/
def IsCoveringNumber (A B : Set (Rn n)) (N : ℕ) : Prop :=
  (∃ t : Finset (Rn n), t.card = N ∧ A ⊆ ⋃ x ∈ t, (fun b => x + b) '' B) ∧
    ∀ t : Finset (Rn n), A ⊆ ⋃ x ∈ t, (fun b => x + b) '' B → N ≤ t.card

/-- The polar `K° = {y : ⟪x, y⟫ ≤ 1 for every x ∈ K}`. -/
def polar (K : Set (Rn n)) : Set (Rn n) :=
  {y | ∀ x ∈ K, inner ℝ x y ≤ 1}

/-- An origin-symmetric convex body: convex, compact, with nonempty interior, and `-K = K`. -/
def IsSymmConvexBody (K : Set (Rn n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/-- The cube `L = [-1,1]ⁿ`. -/
def cube (n : ℕ) : Set (Rn n) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Eq. (duality-conjecture) for given constants `a, b`: for every dimension and every pair of
origin-symmetric convex bodies `K, L`,
`b⁻¹ log N(L°, a K°) ≤ log N(K, L) ≤ b log N(L°, a⁻¹ K°)`. -/
def DualityInequality (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (K L : Set (Rn n)), IsSymmConvexBody K → IsSymmConvexBody L →
    ∀ N₁ N₂ N₃ : ℕ,
      IsCoveringNumber (polar L) (a • polar K) N₁ →
      IsCoveringNumber K L N₂ →
      IsCoveringNumber (polar L) (a⁻¹ • polar K) N₃ →
      (1 / b) * Real.log N₁ ≤ Real.log N₂ ∧ Real.log N₂ ≤ b * Real.log N₃

/-- The upper bound in eq. (duality-conjecture) for given constants `a, b`. -/
def DualityUpperBound (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (K L : Set (Rn n)), IsSymmConvexBody K → IsSymmConvexBody L →
    ∀ N₂ N₃ : ℕ,
      IsCoveringNumber K L N₂ →
      IsCoveringNumber (polar L) (a⁻¹ • polar K) N₃ →
      Real.log N₂ ≤ b * Real.log N₃

/-- The duality conjecture: there are absolute constants `a, b ≥ 1` with eq. (duality-conjecture). -/
def DualityConjecture : Prop :=
  ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ DualityInequality a b

/-- Theorem 1.1. -/
theorem reading_main (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (Rn n), IsSymmConvexBody K ∧
      ∃ N₁ N₂ : ℕ,
        IsCoveringNumber K (cube n) N₁ ∧
        IsCoveringNumber (polar (cube n)) (a⁻¹ • polar K) N₂ ∧
        Real.log N₁ > b * Real.log N₂ := sorry

/-- "The upper bound in (duality-conjecture) fails for every proposed pair of absolute
constants." -/
theorem reading_upper_bound_fails (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ DualityUpperBound a b := sorry

/-- "In particular, the two-sided duality conjecture has a negative answer." -/
theorem reading_conjecture_fails : ¬ DualityConjecture := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Ambient space. "A finite-dimensional real vector space" is taken to be `ℝⁿ` =
  `EuclideanSpace ℝ (Fin n)`; all sets in the text (`K`, `L`, polars, the cube) live in `ℝⁿ`, and
  the polar uses its standard inner product.
* Covering number `N(A,B)`. Defined as a relation `IsCoveringNumber A B N`: there is a finite set
  of `N` translation vectors whose translates `x + B` cover `A`, and every finite family of
  translates covering `A` has at least `N` members. This avoids `sInf` on `ℕ` (whose value on the
  empty set is `0`). The relation determines `N` uniquely when it holds. In the theorem `N(·,·)`
  appears existentially (there exist `N₁`, `N₂` that ARE the covering numbers, and the inequality
  holds), so the statement also asserts that the covering numbers exist; in the conjecture
  definitions `N` appears universally (for all values that are the covering numbers), which is
  equivalent because, for bounded `A` and `B` with nonempty interior, the covering number exists
  and is unique. Translation vectors are arbitrary points of `ℝⁿ`, as the text says. Repeated
  translates are irrelevant for the least number, so finite sets of vectors suffice.
* Logarithms are `Real.log` (natural). No junk: in every use, the set being covered is nonempty
  (a convex body, or a polar, which contains `0`), so the covering number is at least one and the
  logarithm is of a positive number. The scaled body `a⁻¹ K°` with `a ≥ 1` has `a⁻¹ ≠ 0`; the
  factor `1 / b` has `b ≥ 1`, so no division by zero.
* Bodies to be covered by: in the text `N(A,B)` is only defined for bounded `A` and `B` with
  nonempty interior. In all uses here this holds: `K`, `L` are convex bodies; the polar of an
  origin-symmetric convex body is again one (bounded since `K` contains a ball around `0`, with
  nonempty interior since `K` is bounded), and positive multiples preserve this.
* Origin-symmetric convex body: convex, compact, nonempty interior (in the full ambient space,
  as the text says), and `x ∈ K → -x ∈ K`.
* `aK°` and `a⁻¹K°` are pointwise scalar multiples of sets (`a • polar K`).
* `L = [-1,1]ⁿ` is the cube `{x : -1 ≤ xᵢ ≤ 1 for all i}`.
* Theorem 1.1 is stated with `n` a positive integer (`0 < n`) and `K ⊆ ℝⁿ` an origin-symmetric
  convex body; the strict inequality `log N(K,L) > b log N(L°, a⁻¹K°)` is as written.
* The conjectured inequality is the definition `DualityInequality a b` (both sides, quantified
  over every dimension `n` including `n = 0`, and every pair of origin-symmetric convex bodies);
  `DualityConjecture` asks for absolute constants `a, b ≥ 1`. The text says "for every dimension"
  without excluding `n = 0`; in dimension `0` every covering number is `1` and both sides are
  `0`, so including it changes nothing.
* "The upper bound fails for every proposed pair of absolute constants" is
  `reading_upper_bound_fails`: for all `a, b ≥ 1`, the upper-bound inequality alone
  (`DualityUpperBound a b`) does not hold. Its negation asserts a dimension and two bodies for
  which the covering numbers exist and violate the bound. I also state the consequence
  "the two-sided conjecture has a negative answer" as `reading_conjecture_fails`.
-/
