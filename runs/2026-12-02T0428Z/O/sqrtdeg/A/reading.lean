import Mathlib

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
