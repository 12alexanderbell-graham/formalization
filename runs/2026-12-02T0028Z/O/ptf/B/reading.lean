import Mathlib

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
