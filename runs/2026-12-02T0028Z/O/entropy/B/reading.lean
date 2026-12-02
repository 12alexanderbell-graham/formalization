import Mathlib

open scoped RealInnerProductSpace

namespace ReaderB

/-- The ambient space `ℝⁿ` with its standard inner product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Translate of a set by a vector. -/
def translate {n : ℕ} (x : E n) (B : Set (E n)) : Set (E n) := (fun b => x + b) '' B

/-- `IsCoveringNumber A B N`: `N` is the least number of translates of `B` (translation vectors
anywhere in the space) covering `A`.  A predicate, not an `sInf`, so there is no junk value
for an empty set of numbers. -/
def IsCoveringNumber {n : ℕ} (A B : Set (E n)) (N : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ s : Finset (E n), s.card = m ∧ A ⊆ ⋃ x ∈ s, translate x B} N

/-- Origin-symmetric convex body: convex, compact, nonempty interior, `-K = K`. -/
def IsSymConvexBody {n : ℕ} (K : Set (E n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/-- Polar body. -/
def polar {n : ℕ} (K : Set (E n)) : Set (E n) := {y | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}

/-- Dilate by a real factor. -/
def dil {n : ℕ} (c : ℝ) (K : Set (E n)) : Set (E n) := (fun x => c • x) '' K

/-- The cube `[-1,1]^n`. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1}

/-- The lower and upper halves of the conjectured inequality for the constants `a, b`. -/
def LowerBound (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (K L : Set (E n)), IsSymConvexBody K → IsSymConvexBody L →
    ∀ N₁ N₂ : ℕ, IsCoveringNumber (K) L N₁ → IsCoveringNumber (polar L) (dil a (polar K)) N₂ →
      (1 / b) * Real.log N₂ ≤ Real.log N₁

def UpperBound (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (K L : Set (E n)), IsSymConvexBody K → IsSymConvexBody L →
    ∀ N₁ N₃ : ℕ, IsCoveringNumber K L N₁ → IsCoveringNumber (polar L) (dil a⁻¹ (polar K)) N₃ →
      Real.log N₁ ≤ b * Real.log N₃

/-- Duality conjecture (eq. duality-conjecture) for the pair `(a, b)`. -/
def DualityConjecture (a b : ℝ) : Prop := 1 ≤ a ∧ 1 ≤ b ∧ LowerBound a b ∧ UpperBound a b

/-- Theorem 1.1. -/
theorem readingEntropyMain (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (n : ℕ) (K : Set (E n)), 0 < n ∧ IsSymConvexBody K ∧
      ∃ N₁ N₃ : ℕ, IsCoveringNumber K (cube n) N₁ ∧
        IsCoveringNumber (polar (cube n)) (dil a⁻¹ (polar K)) N₃ ∧
        b * Real.log N₃ < Real.log N₁ := sorry

/-- "The upper bound fails for every proposed pair of absolute constants." -/
theorem readingUpperBoundFails (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : ¬ UpperBound a b := sorry

/-- In particular the two-sided conjecture has a negative answer. -/
theorem readingConjectureFails : ¬ ∃ a b : ℝ, DualityConjecture a b := sorry

end ReaderB

/-!
Comments (reader B, entropy).

* Ambient space: `EuclideanSpace ℝ (Fin n)`, standard inner product, used for the polar. "Finite-
  dimensional real vector space" in the definition of `N` is specialised to this.
* `N(A,B)`: the text's "least number of translates of `B` that cover `A`" is the predicate
  `IsCoveringNumber A B N` (`IsLeast` of the set of cardinalities of finite translation sets), not
  `sInf` on ℕ (which would be 0 on an empty set). Translations are arbitrary vectors; covers are by
  finite sets of translates. The text assumes `A, B` bounded and `B` with nonempty interior; I did not
  put these as hypotheses of the definition: for the bodies used they hold, and the cover number
  then exists and is at least 1 (A nonempty), so every `Real.log N` has `N ≥ 1`: no `log 0` junk.
  Statements universally quantify over `N` satisfying the predicate (unique if it exists); the
  main theorem is existential so it is not vacuous.
* Convex body: compact, convex, nonempty interior (as the text), origin-symmetric `x ∈ K → -x ∈ K`.
* Polar: `{y | ∀ x ∈ K, ⟪x,y⟫ ≤ 1}`, literally. Dilates `a K°` via image under scaling; `a⁻¹` with
  `a ≥ 1` (never inverting zero).
* `L = [-1,1]^n` as `{x | ∀ i, |x i| ≤ 1}`.
* Theorem 1.1: dimension `n` positive (text); the strict inequality `log N(K,L) > b log N(L°, a⁻¹K°)`,
  with `N`'s given by existence. `a, b ≥ 1` hypotheses as in the text.
* Conjecture: split into `LowerBound` and `UpperBound`, universal over every dimension `n : ℕ`
  (including 0, harmless) and every pair of origin-symmetric convex bodies; the constants `a,b ≥ 1`
  are part of `DualityConjecture a b`. `1/b` is fine because `b ≥ 1`.
* "Upper bound fails for every proposed pair": `¬ UpperBound a b` for all `a,b ≥ 1`. It follows
  from the main theorem (given existence of covering numbers) but I state it as its own theorem.
* Logarithm is `Real.log` of a natural cast, always of a positive number as discussed.
-/
