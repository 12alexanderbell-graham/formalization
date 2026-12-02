import Mathlib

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
