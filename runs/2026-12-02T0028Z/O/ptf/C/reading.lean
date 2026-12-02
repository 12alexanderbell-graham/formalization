import Mathlib

/-!
Blind reading of O72, "Average sensitivity of polynomial threshold functions" (ptf).
Total influence I(f), Theorem 1.1, and the noise-sensitivity corollary are written from the
excerpt only. The sign convention sgn(0) = 1 and the uniform measure on the cube are explicit.
Choices and ambiguities are recorded in the comment block at the end of this file.
-/

open Finset Classical

namespace ReaderC

noncomputable section

/-- The Boolean cube {-1, 1}^n, as a finite set of points of ℝ^n. -/
def cube (n : ℕ) : Finset (Fin n → ℝ) :=
  Fintype.piFinset fun _ : Fin n => ({-1, 1} : Finset ℝ)

/-- sgn(t) = 1 for t ≥ 0 and -1 for t < 0 (the convention sgn(0) = 1). -/
def sgnOne (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- The point x with coordinate i reversed, x^{⊕i}. -/
def flipAt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  Function.update x i (-x i)

/-- The total influence I(f) = sum over i of the probability that f(X) ≠ f(X^{⊕i}),
for X uniform on the cube. The probability is the count of the cube points where the
values differ, divided by the cube size (which is 2^n, never zero). -/
def totalInfluence {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (((cube n).filter (fun x => f x ≠ f (flipAt x i))).card : ℝ) / ((cube n).card : ℝ)

/-- A real multilinear polynomial in n variables: every exponent in every monomial is at
most 1 in each variable. -/
def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ e ∈ p.support, ∀ i : Fin n, e i ≤ 1

/-- The Boolean function f = sgn(p) restricted to the cube. -/
def ptfOf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => sgnOne (MvPolynomial.eval x p)

/-- Theorem 1.1: for n ≥ 1, 1 ≤ d ≤ n, and a real multilinear polynomial p of degree at
most d, I(sgn ∘ p) ≤ 8 d sqrt(n). -/
theorem reading_ptf_thm1 (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (hdeg : p.totalDegree ≤ d) :
    totalInfluence (ptfOf p) ≤ 8 * (d : ℝ) * Real.sqrt (n : ℝ) := sorry

/-- Noise sensitivity NS_η(f) = P{f(X) ≠ f(Y)}, X uniform on the cube, and Y obtained by
flipping each coordinate of X independently with probability η. The joint weight of the
pair (x, y) is (1/|cube|) times the product over i of (1 - η) if x i = y i and η otherwise. -/
def noiseSens {n : ℕ} (η : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ cube n, ∑ y ∈ cube n,
    ((cube n).card : ℝ)⁻¹ * (∏ i : Fin n, (if x i = y i then 1 - η else η)) *
      (if f x ≠ f y then 1 else 0)

/-- Corollary (Boolean noise sensitivity): there is an absolute constant C such that for all
n ≥ 1, d ≥ 0, every real polynomial p of degree at most d, and every 0 < η ≤ 1/2,
NS_η(sgn ∘ p) ≤ C d sqrt(η). -/
theorem reading_ptf_noise :
    ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
        noiseSens η (ptfOf p) ≤ C * (d : ℝ) * Real.sqrt η := sorry

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O72)

1. The cube. {-1, 1}^n is modelled as the finite set Fintype.piFinset of {-1, 1} ⊆ ℝ,
   i.e. points x : Fin n → ℝ with each coordinate equal to -1 or 1. The function f is
   defined on all of ℝ^n as sgn ∘ p, but only its values on the cube enter I and NS, so
   this is the Boolean function of the text.

2. Uniform law. "X uniform on the cube" is the counting measure on cube n divided by its
   size, which is 2^n > 0, so no division by zero. The probability of an event is the
   number of cube points in it over the cube size.

3. X^{⊕i}. Reversing coordinate i is Function.update x i (-x i). On the cube, -x i swaps
   -1 and 1, so the flipped point stays in the cube.

4. sgn(0) = 1 as stated. sgnOne t := if 0 ≤ t then 1 else -1 (this is the text's
   definition, not Real.sign).

5. p as a polynomial. A "real multilinear polynomial" of degree at most d is
   MvPolynomial (Fin n) ℝ with IsMultilinear (each exponent of each monomial is at most 1)
   and totalDegree ≤ d. Degree is the usual total degree (Mathlib totalDegree, which is 0
   for the zero polynomial). The theorem's hypothesis 1 ≤ d ≤ n is taken as stated. With
   the multilinear hypothesis, totalDegree ≤ n holds anyway, so 1 ≤ d ≤ n only restricts d.

6. The bound. The text's I(f) ≤ 8 d sqrt(n) is stated with real d and sqrt(n) via
   Real.sqrt of (n : ℝ). For n ≥ 1 and d ≥ 1 the right side is positive; there is no junk.

7. The corollary. The text's C is an absolute constant, so it is quantified existentially
   before n, d, p, η. The hypothesis "d ≥ 0" is ℕ (natural, so nonnegative). The
   polynomial p in the corollary is not assumed multilinear (the text says "a real
   polynomial of degree at most d"); the function f = sgn ∘ p on the cube is still
   defined. 0 < η ≤ 1 / 2 is the text's range.

8. NS_η is defined by the explicit double sum above. The product weight
   ∏ i, (if x i = y i then 1 - η else η) is the probability that the flip pattern from x
   gives y, and it sums to 1 over y. No ℕ subtraction is used (the weight counts agreeing
   coordinates directly, so no exponent n - k appears).

9. Real ^ not used; all powers are natural or the product. No Real.log is used.

10. No decimals or fractions appear in the module doc comment (1 / 2 occurs only in code).
-/
