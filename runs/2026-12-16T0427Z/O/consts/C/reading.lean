import Mathlib

/-!
# Blind reading C (target O, family 382, classical constants)

Written only from `BRIEF.md` and `sources/excerpts.tex`, plus Mathlib names.
Every claim is a `theorem ... := sorry`. Choices and ambiguities are listed in the
comment block at the end of the file.
-/

open Polynomial Filter

namespace ReaderConstC

/-- Distance from a real number to the nearest integer. `round` picks a nearest
integer, so `|x - round x|` is the minimum of `|x - a|` over `a : ℤ`. -/
noncomputable def dNear (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- The box of nonzero integer polynomials of degree at most `d` and coefficient
height at most `H` (height = maximum of the absolute values of the coefficients;
coefficients beyond the degree are zero, so bounding all `i` is the same as bounding
the coefficients up to degree `d`). `H` is real. -/
def polyBox (d : ℕ) (H : ℝ) : Set ℤ[X] :=
  {P | P ≠ 0 ∧ P.natDegree ≤ d ∧ ∀ i : ℕ, |((P.coeff i : ℤ) : ℝ)| ≤ H}

/-! ### 1. e^β and π, β nonzero algebraic (complex β, independence over ℚ in ℂ) -/

theorem reading_exp_pi :
    ∀ β : ℂ, IsAlgebraic ℚ β → β ≠ 0 →
      AlgebraicIndependent ℚ ![Complex.exp β, (Real.pi : ℂ)] := by
  sorry

/-! ### 2. e+π and eπ (real numbers, independence over ℚ) -/

theorem reading_e_add_pi_e_mul_pi :
    AlgebraicIndependent ℚ ![Real.exp 1 + Real.pi, Real.exp 1 * Real.pi] := by
  sorry

/-! ### 3. e^e transcendental over ℚ -/

theorem reading_exp_exp :
    Transcendental ℚ ((Real.exp 1 : ℝ) ^ (Real.exp 1 : ℝ)) := by
  sorry

/-! ### 4. 2^e transcendental over ℚ -/

theorem reading_two_pow_e :
    Transcendental ℚ ((2 : ℝ) ^ (Real.exp 1 : ℝ)) := by
  sorry

/-! ### 5. nontrivial integer-power products of e^e and 2^e -/

theorem reading_power_products :
    ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Transcendental ℚ
        ((((Real.exp 1 : ℝ) ^ (Real.exp 1 : ℝ)) ^ m) * (((2 : ℝ) ^ (Real.exp 1 : ℝ)) ^ n)) := by
  sorry

/-! ### 6. odd zeta values from ζ(3) onward are irrational -/

theorem reading_zeta_odd_irrational :
    ∀ k : ℕ, Odd k → 3 ≤ k →
      ∃ x : ℝ, riemannZeta (k : ℂ) = (x : ℂ) ∧ Irrational x := by
  sorry

/-! ### 7. ζ(3) transcendental -/

theorem reading_zeta_three_transcendental :
    Transcendental ℚ (riemannZeta (3 : ℂ)) := by
  sorry

/-! ### 8. minimum of |P(π)| over the box polyBox d H is H^(-d+o(1)), H → ∞

`H^(-d+o(1))` is read as: for every `ε > 0`, eventually in `H`, the minimum lies
in `[H^(-d-ε), H^(-d+ε)]`. Written without `sInf`: the box is finite and nonempty,
so the minimum is attained, and the two clauses say exactly that every element has
value at least `H^(-d-ε)` and some element has value at most `H^(-d+ε)`. -/

theorem reading_pi_polynomial :
    ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℝ in atTop,
        (∀ P ∈ polyBox d H, H ^ (-(d : ℝ) - ε) ≤ |aeval Real.pi P|) ∧
        (∃ P ∈ polyBox d H, |aeval Real.pi P| ≤ H ^ (-(d : ℝ) + ε)) := by
  sorry

/-! ### 9. least simultaneous error approximating qπ, …, qπ^d by integers, 1 ≤ q ≤ H

The error for a fixed `q` is `max_j dNear (q π^j)`, because integer approximations
in different coordinates can be chosen independently. The least error over `q` is
`H^(-1/d+o(1))`, in the same two-sided ε-form as claim 8, written without `min`. -/

theorem reading_pi_simultaneous :
    ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℝ in atTop,
        (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H →
            ∃ j ∈ Finset.Icc 1 d, H ^ (-(1 / (d : ℝ)) - ε) ≤ dNear ((q : ℝ) * Real.pi ^ j)) ∧
        (∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ H ∧
            ∀ j ∈ Finset.Icc 1 d, dNear ((q : ℝ) * Real.pi ^ j) ≤ H ^ (-(1 / (d : ℝ)) + ε)) := by
  sorry

end ReaderConstC

/-!
## Comment block: ambiguities, choices, and open points

**Fields and "algebraic".** "Algebraic" means algebraic over ℚ (`IsAlgebraic ℚ`), as the
brief asks. Claim 1 is over ℚ in ℂ. Claim 2 is over ℚ in ℝ. Independence over ℚ is weaker
than independence over ℚ̄, since a polynomial over ℚ is also a polynomial over ℚ̄. The
Schanuel paper's corollary says "over ℚ", so I used ℚ. The odd-zeta theorem is over ℚ̄,
and that is stated in claim 6-7 only as irrationality/transcendence, which is the same over
ℚ and ℚ̄ for a single number. Nothing here is easier than the source because of this choice:
ℚ̄-independence would be a stronger claim, and the source does not state it for e^β and π.

**Algebraic independence.** `AlgebraicIndependent ℚ f` is Mathlib's definition: the map
`MvPolynomial.aeval f` is injective, i.e. no nonzero polynomial over ℚ in two variables
vanishes at the pair. This matches "no nonzero polynomial in two variables vanishes"
(`algebraicIndependent_iff`). For the pair `![a, b]`, the index type is `Fin 2`. Each
variable of the polynomial is a coordinate of the family.

**e^β (claim 1).** `Complex.exp β` is used. The source's `e^β` is `(Real.exp 1 : ℂ) ^ β`
(`Complex.cpow`). Since the base is a positive real, principal log gives log e = 1, so
`cpow` equals `exp β`. I used `Complex.exp` directly, as the brief says. β ranges over ℂ,
which includes ℝ, so this is at least as strong as the real-β reading.

**e^e, 2^e, and products (claims 3-5).** `Real.rpow` (`^` with a real exponent, base > 0) is
used. For a positive base, `x ^ y = exp (y log x)`, which is the intended value of e^e and
2^e. Claim 5 uses `zpow` (`^` with an integer exponent in ℝ). "Nontrivial" means
`(m, n) ≠ (0, 0)`. The pairs that give the value 1 are exactly `(0, 0)`. A pair `(m, 0)` or
`(0, n)` with the other exponent nonzero is still nontrivial, and the source's
comparator link covers it (it lists "all nontrivial integer-power products"). Since
x transcendental implies x^k transcendental for k ≠ 0, the pairs with one exponent zero
follow from claims 3-4. Nothing is easier because of the choice.

**ζ (claims 6-7).** `riemannZeta` is Mathlib's analytically continued ζ, and
`riemannZeta (k : ℂ)` for k ≥ 2 is the series Σ n^(-k). The value is real for odd k ≥ 3, so
the claim is `∃ x : ℝ, riemannZeta k = x ∧ Irrational x`. Irrational is Mathlib's definition
(not equal to any rational). This avoids `.re` and junk values. Claim 7 is in ℂ, where
`Transcendental ℚ` is generic, and ζ(3) is real, so this is the same as the real form.

**"Height" and the box (claim 8).** The height of P is `max_i |coeff_i|`. The box
`polyBox d H` is the set of nonzero integer polynomials with `natDegree ≤ d` and every
`|coeff_i| ≤ H`. H is real. For real H, `|c| ≤ H` for an integer c is equivalent to
`|c| ≤ ⌊H⌋`, so real and natural H give the same sets, and the choice does not matter.

**The minimum (claim 8).** The box is finite and nonempty (it contains 1), so the minimum
of |P(π)| over it exists and is attained. Instead of `sInf`, I wrote the two bounds:
every P in the box has |P(π)| ≥ H^(-d-ε), and some P in the box has |P(π)| ≤ H^(-d+ε).
Together they say the minimum is between these bounds. A junk `sInf` value (for an empty or
unbounded set) cannot satisfy them: the set is never empty, and the "∃ P" clause needs an
actual element. Nothing is easier. Note that P(π) ≠ 0 for nonzero P, because π is
transcendental; this is not used in the statement.

**o(1) (claims 8-9).** "H^(-d+o(1))" means there is a function δ(H) → 0 with the minimum
equal to H^(-d+δ(H)). That is equivalent to: for every ε > 0, eventually in H, the minimum
lies in [H^(-d-ε), H^(-d+ε)]. The ε-form is used here, with `Filter.atTop` on real H. This
is equivalent to the `IsLittleO`-of-logarithms form, and the ε-form is the usual meaning
of the notation. The same form is used for `H^(-1/d+o(1))` in claim 9.

**Claim 9 (simultaneous error).** The source says the least simultaneous error in
approximating qπ, …, qπ^d by integers with 1 ≤ q ≤ H is H^(-1/d+o(1)). For fixed q, the
error is the minimum over integers a_1..a_d of max_j |qπ^j - a_j|. This equals
max_j dNear(qπ^j), because the coordinates separate. The least error over q is the
minimum over 1 ≤ q ≤ H (q integer). Written without `min`: every q in range has some
coordinate with dNear ≥ H^(-1/d-ε) (the lower bound on the maximum), and some q in range
has all coordinates with dNear ≤ H^(-1/d+ε) (the upper bound on the minimum). The
existential over q is over a finite nonempty range (q = 1 is in range for H ≥ 1). `round`
gives a nearest integer, so `|x - round x|` is the true distance to ℤ, and there is no
junk value.

**Other open points.** The source does not say whether the minimum in claim 8 is over
all coefficient vectors or only nonzero ones; I used nonzero (the minimum of a
polynomial with P = 0 would be 0 and is excluded by "nonzero integer polynomials"). The
source does not say whether H is real or natural (see above). The source says
"for a transcendental real x in F, including x = π", and the claims are stated only for π,
as the brief asks. Membership of π in F is not formalized here.
-/
