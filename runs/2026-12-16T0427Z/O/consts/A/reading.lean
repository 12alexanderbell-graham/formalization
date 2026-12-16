import Mathlib

/-!
Blind reading A of target O, family 382 (classical constants).
Source: `sources/excerpts.tex` only (scope section of `lean/docs/382.md`, comparator-links rows,
odd-zeta paper excerpt, Schanuel paper excerpt).  Every definition below is written from the source
and from the standard meaning of the words.
-/

namespace ReaderConstA

open Polynomial Filter

/-! ## Definitions -/

/-- Euler's number `e = exp 1` (real). -/
noncomputable def e : ℝ := Real.exp 1

/-- `e^e`: the real exponential evaluated at `e`. -/
noncomputable def expE : ℝ := Real.exp e

/-- `2^e` as a real power with positive base: `Real.rpow 2 e = exp (e * log 2)` because `2 > 0`;
this is the usual (principal, real, positive) value. -/
noncomputable def twoPowE : ℝ := (2 : ℝ) ^ e

/-- Algebraic independence of two numbers `x, y` of a `K`-algebra `A` over `K`: the family
`![x, y] : Fin 2 → A` is algebraically independent, i.e. `MvPolynomial.aeval ![x, y]` is injective,
i.e. no nonzero polynomial in two variables with coefficients in `K` vanishes at `(x, y)`. -/
def AlgIndepPair (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A] (x y : A) : Prop :=
  AlgebraicIndependent K ![x, y]

/-- Height of an integer polynomial: maximum absolute value of its coefficients
(we only use it through `height P ≤ H`, i.e. `∀ i, |P.coeff i| ≤ H`). -/
def heightLE (P : ℤ[X]) (H : ℕ) : Prop := ∀ i, |P.coeff i| ≤ (H : ℤ)

/-- The finite set of competitors in the polynomial-approximation sentence: nonzero integer
polynomials of degree at most `d` and height at most `H`. -/
def polyCompetitors (d H : ℕ) : Set ℤ[X] :=
  {P | P ≠ 0 ∧ P.natDegree ≤ d ∧ heightLE P H}

/-- Distance from a real number to the nearest integer. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Simultaneous error of the denominator `q` for `q x, …, q x^d`: the maximum over the `d`
coordinates of the distance to the nearest integer.  `errLE x d q δ` says this maximum is `≤ δ`. -/
def errLE (x : ℝ) (d q : ℕ) (δ : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 d, distZ ((q : ℝ) * x ^ k) ≤ δ

/-! ## Claims -/

/-- 1. For every nonzero algebraic (over `ℚ`) complex `β`, `e^β` and `π` are algebraically
independent over `ℚ` (as complex numbers). -/
theorem reading_exp_pi (β : ℂ) (hβ0 : β ≠ 0) (hβ : IsAlgebraic ℚ β) :
    AlgIndepPair ℚ (Complex.exp β) (Real.pi : ℂ) := sorry

/-- 2. `e + π` and `e π` are algebraically independent over `ℚ` (as real numbers). -/
theorem reading_e_add_pi_e_mul_pi :
    AlgIndepPair ℚ (e + Real.pi) (e * Real.pi) := sorry

/-- 3. `e^e` is transcendental over `ℚ`. -/
theorem reading_exp_exp : Transcendental ℚ expE := sorry

/-- 4. `2^e` is transcendental over `ℚ`. -/
theorem reading_two_pow_e : Transcendental ℚ twoPowE := sorry

/-- 5. For all integers `a, b` not both zero, `(e^e)^a (2^e)^b` is transcendental over `ℚ`. -/
theorem reading_power_products (a b : ℤ) (hab : (a, b) ≠ (0, 0)) :
    Transcendental ℚ (expE ^ a * twoPowE ^ b) := sorry

/-- 6. For every `k ≥ 1`, `ζ(2k+1)` (Mathlib's `riemannZeta` at the natural number `2k+1`) is a
real number (imaginary part zero) and is irrational. -/
theorem reading_zeta_odd_irrational (k : ℕ) (hk : 1 ≤ k) :
    (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).im = 0 ∧
      Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re := sorry

/-- 7. `ζ(3)` is transcendental over `ℚ` (as a complex number). -/
theorem reading_zeta_three_transcendental :
    Transcendental ℚ (riemannZeta ((3 : ℕ) : ℂ)) := sorry

/-- 8. For every `d ≥ 1`, the minimum of `|P(π)|` over nonzero integer polynomials of degree
`≤ d` and height `≤ H` is `H^{-d+o(1)}` as `H → ∞` (`H` natural): for every `ε > 0`, for all large
`H`, every competitor has `|P(π)| ≥ H^{-d-ε}` (lower bound for the minimum) and some competitor has
`|P(π)| ≤ H^{-d+ε}` (upper bound for the minimum). -/
theorem reading_pi_polynomial (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (∀ P ∈ polyCompetitors d H,
          (H : ℝ) ^ (-(d : ℝ) - ε) ≤ |aeval Real.pi P|) ∧
      (∃ P ∈ polyCompetitors d H,
          |aeval Real.pi P| ≤ (H : ℝ) ^ (-(d : ℝ) + ε)) := sorry

/-- 9. For every `d ≥ 1`, the least simultaneous error `min_{1 ≤ q ≤ H} max_{1 ≤ k ≤ d} ‖q π^k‖`
is `H^{-1/d+o(1)}`: for every `ε > 0`, for all large `H`, every `q` with `1 ≤ q ≤ H` has some
coordinate with `‖q π^k‖ ≥ H^{-1/d-ε}`, and some `q` with `1 ≤ q ≤ H` has all coordinates
`‖q π^k‖ ≤ H^{-1/d+ε}`. -/
theorem reading_pi_simultaneous (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (∀ q : ℕ, 1 ≤ q → q ≤ H →
          ∃ k ∈ Finset.Icc 1 d, (H : ℝ) ^ (-(1 / (d : ℝ)) - ε) ≤ distZ ((q : ℝ) * Real.pi ^ k)) ∧
      (∃ q : ℕ, 1 ≤ q ∧ q ≤ H ∧
          errLE Real.pi d q ((H : ℝ) ^ (-(1 / (d : ℝ)) + ε))) := sorry

end ReaderConstA

/-!
## Choices, ambiguities, and what the source leaves open

* **e and e^β.** `e := Real.exp 1`. For complex `β`, `e^β := Complex.exp β`, the only standard
  meaning (no branch is involved, `exp` is entire).  `β` ranges over `ℂ`; "algebraic" means
  `IsAlgebraic ℚ β` (root of a nonzero rational polynomial).  Real algebraic `β` are a special case,
  so taking `β ∈ ℂ` is the stronger (and the source's: Schanuel "over ℂ") reading.  `π` is coerced
  to `ℂ`.

* **e^e, 2^e.** `e^e := Real.exp e` — identical to `Real.exp 1 ^ e` (rpow) since
  `Real.rpow_def_of_pos`/`Real.exp_one_rpow`; and to the Schanuel paper's `e^e` (exponential of the
  argument `e`).  `2^e := (2:ℝ) ^ e` (`Real.rpow`); since the base is positive this is
  `exp (e log 2)` with the real logarithm, i.e. the principal value, which is the intended number (the
  paper uses the argument `log 2`).  No junk: rpow's special cases only concern base `≤ 0`.
  `Complex.cpow 2 e` gives the same value (principal log of a positive real is real).

* **Fields of independence/transcendence.** The source says Schanuel's conjecture is about
  transcendence degree over `ℚ`, and the five-constants corollary states independence "over `ℚ`".
  I state algebraic independence over `ℚ`.  Over `ℚ̄` would be equivalent (`ℚ̄/ℚ` is algebraic, so
  transcendence degree is unchanged); over `ℝ` or `ℂ` it would be false/meaningless, so `ℚ` is the
  only sensible choice.  Transcendental means `Transcendental ℚ x` (`¬ IsAlgebraic ℚ x`); for a real
  `x` this is the same whether `x` is viewed in `ℝ` or `ℂ` (injective algebra map).

* **Algebraic independence of a pair.** `AlgebraicIndependent ℚ ![x, y]`, i.e. injectivity of
  `MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) ℚ → A`; this is literally "no nonzero
  polynomial in two variables with rational coefficients vanishes at `(x, y)`" (the kernel is
  trivial).  Note it also forces `x ≠ y`, both transcendental — all part of the usual meaning.
  For item 2: `e + π`, `e π` independent over `ℚ` is equivalent to `e`, `π` independent, since
  `ℚ(e, π)` is algebraic (degree ≤ 2) over `ℚ(e+π, eπ)`; the source groups the two statements.

* **Nontrivial integer-power product (item 5).** `(e^e)^a (2^e)^b` with `a, b ∈ ℤ` (zpow, both
  bases positive so negative exponents are honest inverses), trivial exactly when `(a, b) = (0, 0)`
  (value 1).  No other pair gives an algebraic value for a trivial reason: the product equals
  `exp(e (a + b log 2))` and `a + b log 2 = 0` with `(a,b) ≠ 0` would make `log 2` rational.
  Excluding only `(0,0)` is the strongest reading; items 3 and 4 are the cases `(1,0)`, `(0,1)`.
  The source does not say whether "integer" could mean natural exponents; integers include them.

* **ζ at odd integers (items 6, 7).** Mathlib's `riemannZeta : ℂ → ℂ` at the cast of the natural
  number `2k+1`, `k ≥ 1` ("from ζ(3) onward"); for `Re s > 1` this equals the series `Σ n^{-s}`
  (`zeta_nat_eq_tsum_of_gt_one`), so there is no junk value.  `Irrational` lives on `ℝ`, so item 6
  states that `ζ(2k+1)` has zero imaginary part and irrational real part — together exactly "ζ(2k+1)
  is a real irrational number"; taking `.re` alone could not make the claim easier because the
  imaginary-part conjunct pins the value down.  Item 7 is stated directly in `ℂ`.

* **Height.** Maximum absolute value of the coefficients; `height P ≤ H` iff `∀ i, |coeff i| ≤ H`
  (coefficients beyond the degree are 0), so I never need the max itself.

* **Minimum over polynomials (item 8).** The competitor set `polyCompetitors d H` is finite
  (bounded degree, bounded integer coefficients) and nonempty for `H ≥ 1` (it contains `1`), so the
  minimum exists and is attained; it is positive because `π` is transcendental.  Instead of
  `sInf`/`iInf` (whose junk value on an empty set could matter for `H = 0`), I state the two-sided
  bound directly: "min ≥ L" as "every competitor ≥ L" and "min ≤ U" as "some competitor ≤ U".  For a
  finite nonempty set this is exactly the statement about the minimum, and the existential half
  cannot be vacuous (it requires a real witness), so nothing becomes easier.

* **Least simultaneous error (item 9).** Read as `min_{1 ≤ q ≤ H} max_{1 ≤ k ≤ d} ‖q π^k‖`, with
  `‖·‖` the distance to the nearest integer (`|x - round x|`, equal to `min_{n ∈ ℤ} |x - n|`).  This is
  the standard meaning ("approximating `qx, …, qx^d` by integers" simultaneously, error = worst
  coordinate, then best `q`).  Again written as: every `q` has some bad coordinate `≥ H^{-1/d-ε}`
  (lower bound on the min of maxes), and some `q` has all coordinates `≤ H^{-1/d+ε}` (upper bound).
  The finite set `{1, …, H}` is nonempty for `H ≥ 1`, so this is the min/max statement exactly.
  The upper half follows from Dirichlet; the lower half is the substantive content.

* **o(1).** "`m(H)` is `H^{-c+o(1)}`" means `m(H) = H^{-c+δ(H)}` with `δ(H) → 0`, i.e. (for `H > 1`,
  `m(H) > 0`) `log m(H) / log H → -c`, i.e. for every `ε > 0`, eventually
  `H^{-c-ε} ≤ m(H) ≤ H^{-c+ε}`.  I state both directions with a single `ε` quantified outside the
  `∀ᶠ H in atTop`; this is equivalent to the `IsLittleO`-of-logarithms form.  Neither direction is
  dropped, so the claim is not weakened.  `ε`, `d` are fixed before `H → ∞` (the `o(1)` may depend
  on `d`, as the sentence permits).

* **H natural vs real.** I take `H : ℕ` (heights and denominators are integers).  For real `H ≥ 1`,
  the constraints depend only on `⌊H⌋`, and `H^{±}` vs `⌊H⌋^{±}` differ by a factor bounded by
  `2^{d+1}` (resp. `2^{1/d+1}`), which is absorbed by `H^{ε/2}` for large `H`; so the real-`H` and
  natural-`H` statements are equivalent.

* **Left open by the source.** Whether the `o(1)` is uniform in `d` (I do not require it); whether
  "degree at most d" in item 8 allows constant polynomials (yes, degree 0 ≤ d — harmless, they give
  `|P(π)| ≥ 1`); whether "approximating by integers" in item 9 allows rounding to any integer (yes,
  nearest integer is optimal).  The general statements for all `x ∈ F` (periods field) are outside
  this target; only `x = π` is stated, as the brief asks.
-/
