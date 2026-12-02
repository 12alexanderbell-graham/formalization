import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of sqrtdeg, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/sqrtdeg/A/reading.lean

/-!
# Reader A: O87, unbounded violations of the square-root degree bound

Blind reading of Theorem 1.1 from `sqrtdeg/sources/excerpts.tex`: both displays. The sign
cube is `Fin n → ℤˣ` (the units of `ℤ` are exactly the two signs), Fourier coefficients
are expectations under the uniform distribution, and the degree is the largest `|S|` with a
nonzero coefficient. The supremum display is stated as unboundedness above.
-/

namespace ReaderA

open Finset

/-- The sign cube `{-1,1}^n`. -/
abbrev SignCube (n : ℕ) : Type := Fin n → ℤˣ

/-- A sign viewed as a real number `± 1`. -/
def signReal (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

/-- Fourier coefficient `f̂(S) = E[f(X) ∏_{i ∈ S} X_i]`, `X` uniform on the sign cube
(the expectation is the average over the `2^n` points). -/
noncomputable def fourier {n : ℕ} (f : SignCube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : SignCube n, f x * ∏ i ∈ S, signReal (x i)) / (Fintype.card (SignCube n) : ℝ)

/-- `deg(f) = max { |S| : f̂(S) ≠ 0 }`, with constants of degree zero (the empty maximum is
`0`, which only happens for the zero function). -/
noncomputable def degree {n : ℕ} (f : SignCube n → ℝ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => fourier f S ≠ 0).sup Finset.card

/-- A Boolean function `{-1,1}^n → {-1,1}` viewed as a real-valued function. -/
def toReal {n : ℕ} (f : SignCube n → ℤˣ) : SignCube n → ℝ := fun x => signReal (f x)

/-- Theorem 1.1, first display: for every real `C > 0` there are a positive integer `n`
and a nonconstant Boolean `f` with `∑_i f̂({i}) > C √deg(f)`. -/
theorem reading_theorem_1_1 (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : SignCube n → ℤˣ, (∃ x y, f x ≠ f y) ∧
      (∑ i : Fin n, fourier (toReal f) {i}) > C * Real.sqrt (degree (toReal f)) := sorry

/-- Theorem 1.1, second display ("Consequently, sup … = ∞"), stated as: the set of ratios
`(∑_i |f̂({i})|) / √deg(f)` over `n ≥ 1` and Boolean `f` with `deg(f) > 0` is not bounded
above. -/
theorem reading_theorem_1_1_sup :
    ¬ BddAbove {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ f : SignCube n → ℤˣ, 0 < degree (toReal f) ∧
      r = (∑ i : Fin n, |fourier (toReal f) {i}|) / Real.sqrt (degree (toReal f))} := sorry

/-
Ambiguities and choices.

* Sign cube. `Fin n → ℤˣ`; `ℤˣ = {1, -1}` exactly, so this is `{-1,1}^n` with coordinates
  indexed by `Fin n` instead of `1..n`. Coordinates are coerced to `ℝ` via `signReal`.
  A Boolean function is `f : SignCube n → ℤˣ`; it is turned into a real-valued function by
  `toReal`.
* Expectation with `X` uniform: the average `(∑_x …) / |cube|`. The cardinality is `2^n`,
  positive, so the division is honest.
* Degree. `max { |S| : f̂(S) ≠ 0 }` written as `Finset.sup` of `card` over the filter, in `ℕ`.
  The maximum of an empty set is not defined in the text; `Finset.sup` gives `0`, which is
  exactly the text's convention "Constants have degree zero" (the empty set occurs only for
  the zero function, which is constant; a nonzero constant has `f̂(∅) ≠ 0` and degree `0`).
  For Boolean `f` the set is never empty (Parseval), so no junk value arises in the theorem.
* "Nonconstant": `∃ x y, f x ≠ f y`. This forces `deg f > 0`, so `√deg f > 0` in the first
  display; `Real.sqrt` of a natural-number cast is the square root of a nonnegative number.
* First display: the strict inequality `∑_{i=1}^n f̂({i}) > C √deg(f)`, signed sum (no
  absolute values), as written. `n` is a positive integer.
* Second display. The text writes `sup … = ∞`. I avoid `iSup`/`sSup` (which on `ℝ` return a
  junk value for unbounded sets) and extended reals: the statement is that the set of ratios
  is not bounded above in `ℝ`, which is the meaning of the supremum being `∞`. Ratio set:
  over all `n ≥ 1`, all Boolean `f` with `deg(f) > 0`; numerator uses absolute values
  `|f̂({i})|` as in the display; the denominator `√deg(f)` is positive, so the division is
  honest. `¬ BddAbove` also implies the set is nonempty.
* The second display follows from the first (the absolute sum dominates the signed sum,
  nonconstant gives `deg > 0`); both are stated, as the brief asks.
-/

end ReaderA

-- ===== reader B: runs/2026-12-02T0428Z/O/sqrtdeg/B/reading.lean

/-! Reader B, target O87: unbounded violations of the square-root degree bound. -/

namespace ReaderB
namespace SqrtDeg

open scoped Classical

/-- The sign cube `{-1,1}^n`; `ℤˣ = {1,-1}`. -/
abbrev Cube (n : ℕ) : Type := Fin n → ℤˣ

/-- The real value of a sign. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

/-- Fourier coefficient `f^(S) = E[f(X) ∏_{i∈S} X_i]`, with `X` uniform on the cube. -/
noncomputable def fourier {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Cube n, f x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n

/-- `deg f = max {|S| : f^(S) ≠ 0}`; the supremum over the empty set of naturals is `0`, which
is also the stated degree of constants. -/
noncomputable def deg {n : ℕ} (f : Cube n → ℝ) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) => fourier f S ≠ 0).sup Finset.card

/-- A Boolean function `{-1,1}^n → {-1,1}`, viewed as real valued. -/
def toReal {n : ℕ} (f : Cube n → ℤˣ) : Cube n → ℝ := fun x => sgn (f x)

/-- Nonconstant. -/
def NonConstant {n : ℕ} (f : Cube n → ℤˣ) : Prop := ∃ x y, f x ≠ f y

/-- Theorem 1.1, first display. -/
theorem readingSqrtDegSigned (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Cube n → ℤˣ, NonConstant f ∧
      C * Real.sqrt (deg (toReal f)) < ∑ i : Fin n, fourier (toReal f) {i} := sorry

/-- Theorem 1.1, second display: the supremum is `∞`, stated as "no real upper bound"
(no `sSup`). The denominator `√deg > 0` since `deg > 0`. -/
theorem readingSqrtDegSup (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Cube n → ℤˣ, 0 < deg (toReal f) ∧
      M < (∑ i : Fin n, |fourier (toReal f) {i}|) / Real.sqrt (deg (toReal f)) := sorry

/-- The same second display as the set of ratios not being bounded above. -/
theorem readingSqrtDegNotBddAbove :
    ¬ BddAbove {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Cube n → ℤˣ, 0 < deg (toReal f) ∧
      r = (∑ i : Fin n, |fourier (toReal f) {i}|) / Real.sqrt (deg (toReal f))} := sorry

end SqrtDeg
end ReaderB

/- AMBIGUITIES AND CHOICES.
1. Sign cube: `Fin n → ℤˣ` (units of the integers are exactly `1` and `-1`); coordinates cast to `ℝ`
   by `sgn`. Boolean functions are `Cube n → ℤˣ`, and `toReal` gives the real-valued function used
   for Fourier coefficients (the text defines them for real-valued `f`).
2. `E` over the uniform `X`: finite sum over all `2^n` points divided by `2^n` (nonzero, no `x/0`),
   no integral and no junk from non-integrability.
3. `deg`: `Finset.sup` of `|S|` over the nonzero-coefficient sets, in `ℕ`. For the zero function
   the set is empty and the sup is `0` (not a real degree), but Boolean functions are never zero,
   so by Parseval the set is nonempty. For constants the only nonzero set is `∅`, giving `0`, as
   stated in the text. No ℕ subtraction.
4. Theorem, first display: `C * √deg < ∑ f^({i})` as a strict inequality, `C > 0` real, `n` positive,
   `f` nonconstant. `Real.sqrt` of a cast natural is nonnegative and never needs a branch.
5. Second display: sup over `n ≥ 1` and all `f : {-1,1}^n → {-1,1}` with `deg > 0` of the ratio
   (sum of absolute values of linear coefficients) / `√deg` equals `∞`. To avoid `sSup` of an unbounded
   set (junk `0`), it is stated as: for every real `M` some ratio exceeds `M`, plus an equivalent
   `¬ BddAbove` form. The index `n ≥ 1` is the text's; with `deg > 0` the denominator is positive.
6. Linear coefficient of `{i}`: the singleton finset `{i}`, `i : Fin n`.
7. The degree is the degree of the multilinear polynomial per the text; I use the Fourier
   definition directly and do not formalize the polynomial.
-/

-- ===== reader C: runs/2026-12-02T0428Z/O/sqrtdeg/C/reading.lean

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
