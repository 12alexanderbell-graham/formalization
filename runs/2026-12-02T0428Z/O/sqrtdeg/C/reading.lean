import Mathlib

/-!
Reader C, family `sqrtdeg` (O87): unbounded violations of the square-root degree bound.

The sign cube is `Fin n -> Bool` (a `true` coordinate is the sign `+1`). Fourier coefficients are
expectations under the uniform measure on the cube. Degree is the largest size of a Fourier-support
set. Boolean functions take values `1` and `-1`. Theorem 1.1 has two displays.
-/

namespace ReaderC

open scoped Classical

/-- The sign cube `{-1, 1}^n`, encoded as `Bool^n`: `true` stands for `+1`, `false` for `-1`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The sign of a coordinate: `+1` for `true`, `-1` for `false`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The character `prod_{i in S} x_i` on the sign cube, with the empty product equal to `1`. -/
def chi (n : ℕ) (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- Fourier coefficient `hat f(S) = E[f(X) prod_{i in S} X_i]` for `X` uniform on the sign cube.
The expectation is the average over all `2^n` points, written with the reciprocal of `2^n`
(no division by zero because `2^n > 0`). -/
noncomputable def fhat (n : ℕ) (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, f x * chi n S x

/-- Degree: the largest `|S|` over sets `S` with `hat f(S) ≠ 0`, computed as a finite supremum
over the finite power set. For the zero function the filtered set is empty and the supremum is `0`
(a junk value, since the zero function has no defined degree in the text); the theorem only
uses Boolean functions, whose Fourier expansions are never zero, so this case does not arise. -/
noncomputable def deg (n : ℕ) (f : Cube n → ℝ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => fhat n f S ≠ 0)).sup
    (fun S => S.card)

/-- Boolean function: every value is `1` or `-1`. -/
def IsBoolean (n : ℕ) (f : Cube n → ℝ) : Prop :=
  ∀ x : Cube n, f x = 1 ∨ f x = -1

/-- Nonconstant: takes two different values. -/
def IsNonconstant (n : ℕ) (f : Cube n → ℝ) : Prop :=
  ∃ x y : Cube n, f x ≠ f y

/-- First display of Theorem 1.1: for every real `C > 0` there are a positive integer `n` and a
nonconstant Boolean `f` on the sign cube with the linear coefficient sum strictly larger than
`C` times the square root of `deg f`. -/
theorem reading_sqrtdeg_main :
    ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (f : Cube n → ℝ),
      1 ≤ n ∧ IsBoolean n f ∧ IsNonconstant n f ∧
        C * Real.sqrt ((deg n f : ℕ) : ℝ) < ∑ i : Fin n, fhat n f {i} := sorry

/-- Second display of Theorem 1.1, in unbounded form: the supremum over `n >= 1` and Boolean `f`
with `deg f > 0` of `(sum_i |hat f({i})|) / sqrt(deg f)` equals infinity. Stated as "for every
real `M` there is an admissible pair with ratio above `M`", which is the content of "the supremum is
infinite" and avoids the `sSup` junk value on an empty or unbounded set. The hypothesis `0 < deg f`
keeps the denominator nonzero, so the division is not by zero. -/
theorem reading_sqrtdeg_sup :
    ∀ M : ℝ, ∃ (n : ℕ) (f : Cube n → ℝ),
      1 ≤ n ∧ IsBoolean n f ∧ 0 < deg n f ∧
        M < (∑ i : Fin n, |fhat n f {i}|) / Real.sqrt ((deg n f : ℕ) : ℝ) := sorry

/-
## Comment block: ambiguities and choices

1. Sign cube: `Fin n -> Bool`, with `true` as `+1` and `false` as `-1`. Uniform measure is the
   uniform counting measure on `Bool^n`, normalised by `(2^n)^(-1)`. This is `E` in the text.
2. Fourier coefficient: `hat f(S) = E[f(X) prod_{i in S} X_i]`. The empty product is `1`, so
   `hat f(empty)` is the mean. `S` ranges over `Finset (Fin n)`.
3. Degree: `deg f = max {|S| : hat f(S) ≠ 0}`, by the text's definition (support of the Fourier
   expansion). The text identifies it with the degree of the real multilinear polynomial; the reading
   uses the Fourier-support definition, as the text's displayed formula does.
   Junk value: the maximum over the empty set. Here `Finset.sup` over an empty filter gives `0`. For a
   Boolean `f` the Fourier expansion is nonzero (Parseval gives sum of squares equal to `1`), so the
   filtered set is nonempty and the value is a genuine maximum. Constants have degree `0` as in the text.
4. Boolean function: values in `{1, -1}` as real numbers. Nonconstant: two points with different values.
5. Theorem 1.1, first display: `n` is a positive integer (`1 ≤ n`). The inequality is strict, as written
   in the text's display `> C sqrt(deg f)`. `Real.sqrt` of the degree cast to `ℝ`. The real `C` is positive.
6. Theorem 1.1, second display: written as `sup = infinity` in the text. The reading states it as the
   unbounded form `forall M, exists (n, f) with ratio > M`. This avoids the `sSup` junk value. Restricting
   to `0 < deg f` avoids division by zero (`x / 0 = 0` in Lean), and `Real.sqrt` of a positive
   natural is positive, so the ratio is genuine.
7. The text's absolute sum `sum_i |hat f({i})|` is used in the second display. The first display uses
   the signed sum `sum_i hat f({i})` as in the abstract.
8. `Real.sqrt` of a natural number cast: `deg n f` is a natural, cast to `ℝ`.
9. Not formalized: the remark that the signed and absolute versions are equivalent by coordinate sign
   change (a discussion, not a displayed claim); the bounds on the construction's dimension and copy
   counts (the text says no useful bounds are obtained, so none are claimed).
10. The Cauchy--Schwarz bound `sum_i hat f({i}) <= sqrt n` is background in the text and is not stated here.
-/

end ReaderC
