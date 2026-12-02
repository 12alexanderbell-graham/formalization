import Mathlib

/-! Target O, run 2026-12-02T0028Z: readers A, B, C of ptf, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0028Z/O/ptf/A/reading.lean

/-!
# Reader A: average sensitivity of polynomial threshold functions (O72)

Blind reading of the definition of total influence `I(f)`, of Theorem 1.1 and of the
noise-sensitivity corollary of "Average sensitivity of polynomial threshold functions".
The Boolean cube `{-1,1}^n` is `Fin n → ℤˣ` (the units of `ℤ` are exactly `1` and `-1`).
-/

open scoped Classical

namespace ReaderA

/-- The Boolean cube `{-1,1}^n`. -/
abbrev Cube (n : ℕ) : Type := Fin n → ℤˣ

/-- `x^{⊕i}`: reverse coordinate `i`. -/
def flipAt {n : ℕ} (x : Cube n) (i : Fin n) : Cube n := Function.update x i (-x i)

/-- Reverse every coordinate in `S`. -/
def flipSet {n : ℕ} (x : Cube n) (S : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ S then -x i else x i

/-- Total influence `I(f) = ∑_i P{f(X) ≠ f(X^{⊕i})}`, `X` uniform on the cube
(each point has probability `2^{-n}`). -/
noncomputable def totalInfluence {n : ℕ} (f : Cube n → ℤˣ) : ℝ :=
  ∑ i : Fin n,
    ((Finset.univ.filter (fun x : Cube n => f x ≠ f (flipAt x i))).card : ℝ) / 2 ^ n

/-- `sgn(t) = 1` for `t ≥ 0` and `-1` for `t < 0` (so `sgn 0 = 1`). -/
noncomputable def sgn (t : ℝ) : ℤˣ := if 0 ≤ t then 1 else -1

/-- A real polynomial evaluated at a point of the cube. -/
noncomputable def evalCube {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Cube n) : ℝ :=
  MvPolynomial.eval (fun i => ((x i : ℤ) : ℝ)) P

/-- Multilinear: every monomial has each variable to power at most one. -/
def IsMultilinear {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ P.support, ∀ i, m i ≤ 1

/-- Theorem 1.1: for integers `n ≥ 1`, `1 ≤ d ≤ n`, and a real multilinear polynomial `p` of
degree at most `d`, the function `f = sgn ∘ p` satisfies `I(f) ≤ 8 d √n`. -/
theorem readingMain (n d : ℕ) (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (P : MvPolynomial (Fin n) ℝ) (hP : IsMultilinear P) (hdeg : P.totalDegree ≤ d) :
    totalInfluence (fun x => sgn (evalCube P x)) ≤ 8 * d * Real.sqrt n := sorry

/-- Noise sensitivity `NS_η(f) = P{f(X) ≠ f(Y)}`, `X` uniform, `Y` obtained from `X` by flipping
each coordinate independently with probability `η`: the set `S` of flipped coordinates has
probability `η^{|S|} (1-η)^{n-|S|}`, written with `|Sᶜ|` for `n - |S|`. -/
noncomputable def noiseSensitivity {n : ℕ} (η : ℝ) (f : Cube n → ℤˣ) : ℝ :=
  ∑ x : Cube n, ∑ S : Finset (Fin n),
    (2 ^ n)⁻¹ * (η ^ S.card * (1 - η) ^ Sᶜ.card) *
      (if f x ≠ f (flipSet x S) then 1 else 0)

/-- Corollary (Boolean noise sensitivity): there is an absolute constant `C` such that for all
integers `n ≥ 1`, `d ≥ 0`, every real polynomial `p` of degree at most `d` (not necessarily
multilinear), and every `0 < η ≤ 1/2`, `NS_η(sgn ∘ p) ≤ C d √η`. -/
theorem readingNoiseSensitivity :
    ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ d →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
        noiseSensitivity η (fun x => sgn (evalCube P x)) ≤ C * d * Real.sqrt η := sorry

end ReaderA

/-
Ambiguities and choices (Reader A, O72).

1. Cube and sign values: `{-1,1}^n` is `Fin n → ℤˣ`, cast to `ℝ` coordinatewise to evaluate a real
   polynomial; `f` takes values in `ℤˣ = {1,-1}`. `sgn` follows the displayed convention
   `sgn(t) = 1` for `t ≥ 0`, so `sgn 0 = 1` (not Mathlib's `Real.sign`, which has `sign 0 = 0`).

2. Probabilities under the uniform law are written as counts divided by `2^n` (a nonzero real), so
   `I(f)` is the sum over `i` of the fraction of `x` with `f(x) ≠ f(x^{⊕i})`.

3. "Real multilinear polynomial of degree at most d": `MvPolynomial (Fin n) ℝ` all of whose
   monomials have exponents `≤ 1`, with `totalDegree ≤ d`. The zero polynomial and polynomials
   vanishing on the cube are allowed ("the polynomial may vanish on the cube"); no regularity.

4. Theorem hypotheses kept exactly: integers `n ≥ 1` and `1 ≤ d ≤ n`; constant `8`.

5. Corollary: `p` is an arbitrary real polynomial (the corollary drops "multilinear"), degree
   `≤ d` with `d ≥ 0` (so `d = 0` is included; then `f` is constant). "Absolute constant" is read
   as one real `C` chosen before `n, d, p, η` (no sign required). The bound is asserted only for
   `0 < η ≤ 1/2`, although `NS_η` is defined for `0 ≤ η ≤ 1/2`; the definition here accepts any real
   `η` but is used only in that range. The joint law of `(X, Y)` is written explicitly:
   `P(X = x, flipped set = S) = 2^{-n} η^{|S|} (1-η)^{n-|S|}`, using `|Sᶜ|` to avoid ℕ subtraction.
   `√η` and `√n` are `Real.sqrt` of nonnegative numbers.
-/

-- ===== reader B: runs/2026-12-02T0028Z/O/ptf/B/reading.lean

/-!
# Reading of "Average sensitivity of polynomial threshold functions" (O72)

Cube vertices are `Fin n → Bool`; a vertex `x` is read as the point of `{-1,1}^n` whose
`i`-th coordinate is `pm (x i)`.
-/

namespace ReaderB

/-- The coordinate value in `{-1,1}` of a Boolean. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

/-- `x^{⊕ i}`: reverse coordinate `i`. -/
def flipAt {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- `sgn t = 1` for `t ≥ 0`, `-1` for `t < 0`; the value `1` is encoded as `true`,
`-1` as `false`. -/
noncomputable def sgn (t : ℝ) : Bool := decide (0 ≤ t)

/-- `I(f) = ∑ᵢ P{f(X) ≠ f(X^{⊕ i})}` for `X` uniform on the cube; the probability of an
event is its cardinality divided by `2^n`. -/
noncomputable def influence {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ i : Fin n, ((Finset.univ.filter (fun x => f x ≠ f (flipAt i x))).card : ℝ) / 2 ^ n

/-- A multilinear polynomial `∑_S c S ∏_{i ∈ S} x_i`, evaluated at a cube vertex. -/
def evalML {n : ℕ} (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, pm (x i)

/-- Theorem 1.1. "Degree at most `d`" means every monomial `S` with `d < |S|` has coefficient
zero. -/
theorem readingMain (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    (c : Finset (Fin n) → ℝ) (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0) :
    influence (fun x => sgn (evalML c x)) ≤ 8 * d * Real.sqrt n := sorry

/-- `NS_η(f) = P{f(X) ≠ f(Y)}`: `X` uniform, `Y` obtained from `X` by flipping each coordinate
independently with probability `η`; `e i = true` means coordinate `i` is flipped, the flip
pattern `e` has probability `∏ᵢ (if e i then η else 1 - η)`. -/
noncomputable def noiseSens {n : ℕ} (η : ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  (1 / 2 ^ n) * ∑ x : Fin n → Bool, ∑ e : Fin n → Bool,
    (∏ i, if e i then η else 1 - η) *
      (if f x ≠ f (fun i => xor (x i) (e i)) then 1 else 0)

/-- Corollary: `f = sgn p` for a real polynomial of degree at most `d` (as a `MvPolynomial`,
evaluated at the cube vertex), `NS_η f ≤ C d √η` for an absolute constant `C`. -/
theorem readingNoiseSensitivity :
    ∃ C : ℝ, ∀ (n d : ℕ), 1 ≤ n → ∀ (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ d →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
        noiseSens η (fun x => sgn (MvPolynomial.eval (fun i => pm (x i)) p))
          ≤ C * d * Real.sqrt η := sorry

/-!
## Ambiguities and choices

* Cube: `Fin n → Bool` with `pm` giving the value in plus or minus one, so no division by a
  zero cardinality; probabilities are counts over `2^n`.
* `f` takes values in `Bool` (true is `1`, false is `-1`), so the condition `f(X) ≠ f(X^{⊕ i})`
  is `≠` on `Bool`. `sgn 0 = 1` is built in via `0 ≤ t`.
* Theorem 1.1 is stated for multilinear polynomials given by a coefficient function on
  subsets; since every polynomial agrees on the cube with a multilinear one of no larger degree
  (the text says so), the Corollary uses `MvPolynomial` and `totalDegree`, which covers
  non-multilinear inputs literally.
* Hypotheses `1 ≤ n`, `1 ≤ d ≤ n` as in the text. The Corollary has `d ≥ 0` and `n ≥ 1`;
  `d = 0` is included (then `f` is constant and `NS = 0`).
* "Absolute constant `C`": `∃ C : ℝ` before the quantifiers on `n, d, p, η`.
* `NS_η`: the sum over the flip pattern `e` avoids `Nat` subtraction `n - |T|`; the factor
  `1 - η` is real subtraction with `0 < η ≤ 1/2`, so it is a genuine probability. `η = 0` is
  omitted as in the text (`0 < η ≤ 1/2`).
* `Real.sqrt` is applied only to non-negative arguments (`n`, `η`). No `sSup`, `log`, `deriv`,
  or integral is used.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0028Z/O/ptf/C/reading.lean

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
