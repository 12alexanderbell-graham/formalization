import Mathlib

namespace ReaderConstB

open Filter Polynomial

/-- Euler's number `e = exp 1` (real). -/
noncomputable def e : ℝ := Real.exp 1

/-- Height of an integer polynomial: maximum absolute value of its coefficients. -/
def height (P : ℤ[X]) : ℕ := P.support.sup (fun i => (P.coeff i).natAbs)

/-- Nonzero integer polynomials of degree `≤ d`, height `≤ H` (H real). -/
def polySet (d : ℕ) (H : ℝ) : Set ℤ[X] :=
  {P | P ≠ 0 ∧ P.natDegree ≤ d ∧ (height P : ℝ) ≤ H}

/-- Minimum of `|P(π)|` over `polySet d H`. For `H ≥ 1` the set is finite and nonempty,
so `sInf` is a genuine attained minimum; for `H < 1` it is empty (junk `0`), irrelevant
for the eventual statements below. -/
noncomputable def minPoly (d : ℕ) (H : ℝ) : ℝ :=
  sInf ((fun P : ℤ[X] => |aeval Real.pi P|) '' polySet d H)

/-- Distance to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

/-- Simultaneous error of `q` for `qπ, …, qπ^d`: maximum of the `d` distances. -/
noncomputable def simErr (d : ℕ) (q : ℕ) : ℝ :=
  ⨆ k : Fin d, distInt ((q : ℝ) * Real.pi ^ ((k : ℕ) + 1))

/-- Least simultaneous error over `1 ≤ q ≤ H` (finite nonempty set for `H ≥ 1`). -/
noncomputable def minSim (d : ℕ) (H : ℝ) : ℝ :=
  sInf (simErr d '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H})

/-- 1. For every nonzero algebraic complex β, `e^β` and `π` are algebraically independent over ℚ
(equivalent to over `ℚbar` since `ℚbar` is algebraic over ℚ). -/
theorem reading_exp_pi (β : ℂ) (hβ : IsAlgebraic ℚ β) (h0 : β ≠ 0) :
    AlgebraicIndependent ℚ ![Complex.exp β, (Real.pi : ℂ)] := sorry

/-- 2. `e+π` and `eπ` algebraically independent over ℚ. -/
theorem reading_e_add_pi_e_mul_pi :
    AlgebraicIndependent ℚ ![e + Real.pi, e * Real.pi] := sorry

/-- 3. `e^e` transcendental over ℚ (real power, base `e > 0`). -/
theorem reading_exp_exp : Transcendental ℚ (e ^ e) := sorry

/-- 4. `2^e` transcendental over ℚ. -/
theorem reading_two_pow_e : Transcendental ℚ ((2 : ℝ) ^ e) := sorry

/-- 5. `(e^e)^a * (2^e)^b` with `(a,b) ∈ ℤ²`, `(a,b) ≠ (0,0)`, is transcendental. -/
theorem reading_power_products (a b : ℤ) (hab : (a, b) ≠ ((0 : ℤ), (0 : ℤ))) :
    Transcendental ℚ ((e ^ e) ^ a * ((2 : ℝ) ^ e) ^ b) := sorry

/-- 6. Odd zeta values from ζ(3) on are irrational (ζ(n) is a real number, and irrational). -/
theorem reading_zeta_odd_irrational (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ x : ℝ, (x : ℂ) = riemannZeta n ∧ Irrational x := sorry

/-- 7. ζ(3) transcendental over ℚ. -/
theorem reading_zeta_three_transcendental : Transcendental ℚ (riemannZeta 3) := sorry

/-- 8. min |P(π)| is `H^{-d+o(1)}`: for every ε>0, eventually (H real → ∞)
`H^(-d-ε) ≤ min ≤ H^(-d+ε)`. -/
theorem reading_pi_polynomial (d : ℕ) (hd : 1 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
      H ^ (-(d : ℝ) - ε) ≤ minPoly d H ∧ minPoly d H ≤ H ^ (-(d : ℝ) + ε) := sorry

/-- 9. Least simultaneous error is `H^{-1/d+o(1)}`. -/
theorem reading_pi_simultaneous (d : ℕ) (hd : 1 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
      H ^ (-(1 : ℝ) / d - ε) ≤ minSim d H ∧ minSim d H ≤ H ^ (-(1 : ℝ) / d + ε) := sorry

/-!
Choices and ambiguities.
* e = Real.exp 1. e^β for complex β is `Complex.exp β` (the standard exponential; no branch issue).
  Claim 1 uses β : ℂ (covers real β), "algebraic" = `IsAlgebraic ℚ β`. Independence over ℚ via
  `AlgebraicIndependent ℚ ![_, _]` (family on Fin 2; equivalent to no nonzero ℚ[X,Y] polynomial
  vanishing, by definition injectivity of aeval). Over ℚbar is equivalent: a ℚbar-relation
  gives a ℚ-relation by taking the product of Galois conjugates (the source's own argument);
  so ℚ is not an easier choice. Claim 2 likewise over ℚ in ℝ.
* e^e, 2^e: `Real.rpow` with positive base, which equals exp(e·log base), the intended value
  (Complex.cpow agrees for positive real bases).
* Power products: exponents in ℤ (zpow in ℝ, bases positive); trivial pair = (0,0) only (value 1).
  The source says "nontrivial" without definition; (a,b)=(0,0) is the only pair giving a
  rational (value 1); other pairs are covered by the claim, so this is the strongest reading.
* ζ: Mathlib's `riemannZeta` at the natural cast n, equal to Σ n^{-s} for s>1. Irrationality is
  stated as existence of a real x equal to it, which also asserts that ζ(n) is real.
* Height = max |coeff|; the set of polynomials with degree ≤ d, height ≤ H is finite (so the
  minimum is attained); nonempty for H ≥ 1 (the polynomial X). For H<1 sInf ∅ = 0 is junk but only
  eventual (H large) statements are made, so junk cannot help. Since π is transcendental the
  minimum is positive; the lower bound with H^(-d-ε) is genuine content.
* H real vs natural: minPoly depends only on ⌊H⌋ and H/⌊H⌋ → 1, so H^{±ε} changes are absorbed by
  ε; the two readings are equivalent.
* o(1) read as: for every ε>0, for all large H, both lower and upper bounds with exponent ±ε.
  This equals log(min)/log H → -d (resp. -1/d), the meaning of H^{-d+o(1)}.
* Simultaneous error: min over q of max over k=1..d of |qπ^k - nearest integer| (sup-norm),
  the natural reading; any other norm differs by a factor ≤ d, absorbed in H^{o(1)}.
  Nearest integer via `round`. iSup over Fin d with d ≥ 1 is a finite nonempty bounded sup.
* Source leaves open: field for algebraic independence in claims 1-2, the meaning of "nontrivial",
  and whether H is real or natural; the field F in the scope section is only used with x = π.
-/

end ReaderConstB
