import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of entropy, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/entropy/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0028Z/O/entropy/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0028Z/O/entropy/C/reading.lean

/-!
# Reader C, target O78: counterexamples to the duality conjecture for metric entropy

Source: `entropy/sources/excerpts.tex`, introduction (N(A,B), polars, eq. duality-conjecture,
Theorem thm:main, and the sentence after it). Euclidean space `ℝⁿ` is `Fin n → ℝ` with the
dot product written out.
-/

open scoped Pointwise

namespace ReaderC

/-- Dot product on `ℝⁿ`. -/
def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

/-- The covering number `N(A, B)` as an extended natural: the least `k` such that `k` translates
of `B` cover `A`. Translation vectors are arbitrary in `ℝⁿ`. The infimum is over all `(k, t)` with
`A ⊆ ⋃ i, (t i + B)`; if no finite cover exists the value is `⊤`. -/
noncomputable def coverNum {n : ℕ} (A B : Set (Fin n → ℝ)) : ℕ∞ :=
  ⨅ (k : ℕ) (t : Fin k → (Fin n → ℝ)),
    ⨅ (_ : A ⊆ ⋃ i, (fun x => t i + x) '' B), (k : ℕ∞)

/-- `log N(A, B)` as a real number, read off through `toNat`. The conventions and the reason
this is faithful are in the comment block below. -/
noncomputable def logN {n : ℕ} (A B : Set (Fin n → ℝ)) : ℝ :=
  Real.log ((coverNum A B).toNat : ℝ)

/-- Polar body `K° = {y : ⟨x, y⟩ ≤ 1 for all x ∈ K}`. -/
def polar {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ K, dotProd x y ≤ 1}

/-- Origin-symmetric convex body: compact, convex, nonempty interior, and `K = -K`. -/
def IsOriginSymConvexBody {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/-- The cube `[-1, 1]^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1

/-- The duality conjecture for metric entropy, eq. (duality-conjecture): there are absolute
constants `a, b ≥ 1` such that, for all dimensions and all origin-symmetric convex bodies `K, L`,
`(1/b) log N(L°, a K°) ≤ log N(K, L) ≤ b log N(L°, a⁻¹ K°)`. -/
def DualityConjecture : Prop :=
  ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ (n : ℕ) (K L : Set (Fin n → ℝ)), IsOriginSymConvexBody K → IsOriginSymConvexBody L →
      (1 / b) * logN (polar L) (a • polar K) ≤ logN K L ∧
      logN K L ≤ b * logN (polar L) (a⁻¹ • polar K)

/-- Theorem 1.1 of O78: for every `a, b ≥ 1` there are a positive integer `n` and an origin-symmetric
convex body `K ⊂ ℝⁿ` such that `log N(K, L) > b log N(L°, a⁻¹ K°)` with `L = [-1,1]^n`. The finiteness
clauses record that both covering numbers are finite, so the real logarithms are faithful. -/
theorem reading_entropy_main :
    ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      ∃ (n : ℕ) (K : Set (Fin n → ℝ)), 0 < n ∧ IsOriginSymConvexBody K ∧
        coverNum K (cube n) ≠ ⊤ ∧ coverNum (polar (cube n)) (a⁻¹ • polar K) ≠ ⊤ ∧
        b * logN (polar (cube n)) (a⁻¹ • polar K) < logN K (cube n) := sorry

/-- The sentence "the upper bound fails for every proposed pair of absolute constants": for every
`a, b ≥ 1` the upper bound of eq. (duality-conjecture) fails for some dimension and some pair of
origin-symmetric convex bodies. -/
theorem reading_entropy_upper_bound_fails :
    ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      ¬ (∀ (n : ℕ) (K L : Set (Fin n → ℝ)), IsOriginSymConvexBody K → IsOriginSymConvexBody L →
          logN K L ≤ b * logN (polar L) (a⁻¹ • polar K)) := sorry

/-
Comment block: ambiguities and choices.

1. Covering number. `N(A, B)` is the least number of translates of `B` covering `A`, with
   translation vectors anywhere in `ℝⁿ`. I write it as an infimum in `ℕ∞` over all
   `(k, t)` with `A ⊆ ⋃ i, (t i + B)`. Here `⨅ (_ : P), x` over a false proposition `P` is `⊤`, so
   "no finite cover" is `⊤`. This avoids `sInf` on the empty subset of `ℕ`, whose value is `0`.
2. Finiteness. For origin-symmetric convex bodies `K` and `L`, `K` and `L°`, `a K°`, `a⁻¹ K°`
   are bounded, and the covering bodies `L` or `a K°` have nonempty interior. Finite covers therefore
   exist, and `N` is a finite positive integer in every case the text uses. `N ≥ 1` since
   the sets are nonempty, so `Real.log` is never applied to `0`. Hence `Real.log (N.toNat)` is
   faithful. The explicit `≠ ⊤` conjuncts in `reading_entropy_main` record this where it matters.
   In `DualityConjecture` and in the upper-bound theorem, the finiteness is not stated again; its
   truth is the fact above. A `⊤` value there would make `toNat` return `0` and `log 0` return
   `0`, so the reader should note that this junk case does not occur.
3. Polar. `K° = {y | ∀ x ∈ K, ⟨x, y⟩ ≤ 1}`, the standard polar with respect to the Euclidean pairing
   written out as `dotProd`. The text's `K°` is the same set.
4. Convex body. Compact, convex, nonempty interior, as the text states ("a convex body is compact
   and has nonempty interior"). Origin-symmetric means `x ∈ K → -x ∈ K`. The text does not state
   that `0` is in the interior, but it follows from symmetry and nonempty interior.
5. Scalars. `a • S` and `a⁻¹ • S` are pointwise scalar multiplication of sets, as in the text's
   `aK°` and `a^{-1}K°`.
6. Cube. `L = [-1,1]^n` is `Set.univ.pi` of `Icc (-1) 1`, a convex body with `L° = cross-polytope`.
   The text names `L` as the cube, and the theorem's `n` is the dimension of the cube.
7. Logarithms. Natural logarithm `Real.log`, as the text states ("All logarithms are natural").
8. Constants. `DualityConjecture` requires `1 ≤ a` and `1 ≤ b`, as the text does ("absolute constants
   a, b ≥ 1"). The theorem quantifies over all `a, b ≥ 1`.
9. The phrase "the upper bound fails for every proposed pair of absolute constants" is
   `reading_entropy_upper_bound_fails`. It is the negation of the universal upper-bound statement
   for each fixed pair, quantified over all dimensions and all pairs of bodies. This is the strongest
   reading. The main theorem gives a witness pair with `L` the cube.
10. The statements are `:= sorry` as required.
-/

end ReaderC
