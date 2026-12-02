import Mathlib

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
