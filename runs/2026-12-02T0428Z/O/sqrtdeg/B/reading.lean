import Mathlib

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
