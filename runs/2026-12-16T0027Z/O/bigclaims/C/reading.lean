import Mathlib

/-!
Blind reading C (Haiku) of target O, families 382-385.
Written only from the brief and sources/excerpts.tex, plus general Mathlib names.
-/

namespace ReaderBigC

open Complex

/-! ## Definitions -/

/-- Triples in the abc setting: positive integers, pairwise coprime, with `a + b = c`.
Pairwise coprimality is equivalent here to `gcd(a,b,c) = 1`, because `a + b = c` gives
`gcd(a,c) = gcd(a,b)` and `gcd(b,c) = gcd(a,b)`. -/
def IsABCTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧ a + b = c

/-- The radical: product of the distinct prime divisors. `rad 1 = 1` (empty product). -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The tower `tow₀(t) = t`, `tow_{j+1}(t) = 2 ^ tow_j(t)`, in `ℝ` with real powers. -/
noncomputable def tow : ℕ → ℝ → ℝ
  | 0, t => t
  | j + 1, t => (2 : ℝ) ^ (tow j t)

/-- The series defining `ζ_K(s)` for `Re s > 1`: sum over nonzero integral ideals of `N𝔞^(-s)`.
The subtype `{I // I ≠ ⊥}` gives exactly the nonzero integral ideals. The sum is summable
(hence a genuine value) on `Re s > 1`; elsewhere `tsum` is junk and is never used in a claim. -/
noncomputable def dedekindSeries (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥},
    ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)

/-! ## Claims -/

/-- Beal's conjecture (Beal paper, Theorem `thm:beal`). Exponents `i, j, k` are integers `≥ 3`,
powers are taken in `ℚ` with `zpow` (all bases are positive, so these are honest powers). -/
theorem reading_beal :
    ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    ∀ i j k : ℤ, 3 ≤ i → 3 ≤ j → 3 ≤ k →
    (x : ℚ) ^ i + (y : ℚ) ^ j = (z : ℚ) ^ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z := by
  sorry

/-- Fermat's Last Theorem, as in family 385: `x^n + y^n = z^n` has no solution in positive
integers for any integer `n ≥ 3`. Written directly, not via Mathlib's `FermatLastTheorem`. -/
theorem reading_flt :
    ∀ n : ℤ, 3 ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    ¬ ((x : ℚ) ^ n + (y : ℚ) ^ n = (z : ℚ) ^ n) := by
  sorry

/-- abc, uniform form: for every real `ε > 0` there is a constant `K` with
`c ≤ K * rad(abc)^(1+ε)` for all triples as above (real power via `Real.rpow`). -/
theorem reading_abc_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, IsABCTriple a b c →
    (c : ℝ) ≤ K * ((rad (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
  sorry

/-- abc, finiteness form: for every real `ε > 0` the set of triples with
`c > rad(abc)^(1+ε)` is finite. Triples are `ℕ × ℕ × ℕ` as `(a, b, c)`. -/
theorem reading_abc_finite :
    ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧
      ((t.2.2 : ℕ) : ℝ) > ((rad (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε)}.Finite := by
  sorry

/-- abc, quality form: for every real `ε > 0` the set of triples with quality
`log c / log rad(abc) > 1 + ε` is finite. For a triple as above `rad(abc) ≥ 2`
(since `c = a + b ≥ 2` has a prime factor), so the denominator is never `0`. -/
theorem reading_abc_quality :
    ∀ ε : ℝ, 0 < ε →
    {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧
      Real.log ((t.2.2 : ℕ) : ℝ) / Real.log ((rad (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) > 1 + ε}.Finite := by
  sorry

/-- Effective abc, Main Theorem `thm:abc`. With `N = 1 + ⌈1/ε⌉` (as a real number),
`c ≤ max{tow₆(10^15 N), rad(abc)^(1+ε)}`. -/
theorem reading_abc_explicit :
    ∀ ε : ℝ, 0 < ε →
    ∀ a b c : ℕ, IsABCTriple a b c →
    (c : ℝ) ≤ max (tow 6 ((10 : ℝ) ^ (15 : ℕ) * ((1 + ⌈1 / ε⌉₊ : ℕ) : ℝ)))
      (((rad (a * b * c) : ℕ) : ℝ) ^ (1 + ε)) := by
  sorry

/-- Schanuel's conjecture, complex form (Schanuel paper, Theorem `sc`):
for all `m` and `z : Fin m → ℂ`, `trdeg_ℚ ℚ(z, exp z) ≥ rk_ℚ z`.
`trdeg` is `Algebra.trdeg` (a cardinal, the supremum of cardinalities of algebraically
independent subsets; the field is finitely generated, so it is finite). `rk_ℚ z` is the
ℚ-dimension of the ℚ-span of the entries; the span of finitely many vectors is finite-dimensional,
so `finrank` is not junk. -/
theorem reading_schanuel :
    ∀ (m : ℕ) (z : Fin m → ℂ),
    ((Module.finrank ℚ (Submodule.span ℚ (Set.range z)) : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range z ∪ Set.range (fun j : Fin m => Complex.exp (z j)))) := by
  sorry

/-- Schanuel, classical form (abstract and family 382 index paragraph): if `z_1,…,z_m` are
linearly independent over ℚ, then at least `m` of the `2m` numbers `z_1,…,z_m, exp z_1,…,exp z_m`
are algebraically independent over ℚ. Stated as: some finite set `T` of indices with `m ≤ |T|`
whose family is algebraically independent. -/
theorem reading_schanuel_classical :
    ∀ (m : ℕ) (z : Fin m → ℂ), LinearIndependent ℚ z →
    ∃ T : Finset (Fin m ⊕ Fin m), m ≤ T.card ∧
      AlgebraicIndependent ℚ (fun t : T => Sum.elim z (fun j => Complex.exp (z j)) t.1) := by
  sorry

/-- `e` and `π` are algebraically independent over ℚ. -/
theorem reading_e_pi :
    AlgebraicIndependent ℚ ![Complex.exp 1, (Real.pi : ℂ)] := by
  sorry

/-- Extended Riemann hypothesis (ERH paper, Theorem `r:main`), for every number field `K`.

Meaning of `ζ_K(s)` on the critical strip: Mathlib has no continuation of `ζ_K`
(`NumberField.dedekindZeta` is an `LSeries` of ideal counts, which is `0` off the region of
convergence, so it is not used). Instead the claim quantifies over every function
`f : ℂ → ℂ`, meromorphic on all of `ℂ`, that equals the series `dedekindSeries K` on `Re s > 1`.
By Hecke's theorem such an `f` exists and is unique (identity theorem on the connected set of
non-poles), so the claim is about `ζ_K`. A "zero at z" is `0 < meromorphicOrderAt f z`
(analytic at `z` and vanishing there), which excludes poles. The claim is not vacuous only
because Hecke's theorem supplies `f`; it is not weakened, because the strip `0 < Re s < 1`
does not contain `s = 1`, the only pole. `K : Type` (universe 0) covers all number fields
up to isomorphism; `NumberField` supplies finiteness of the degree. -/
theorem reading_erh :
    ∀ (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ),
    MeromorphicOn f Set.univ →
    (∀ s : ℂ, 1 < s.re → f s = dedekindSeries K s) →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → 0 < meromorphicOrderAt f z → z.re = 1 / 2 := by
  sorry

/-- Riemann hypothesis: every zero of `ζ(s)` (Mathlib's `riemannZeta`) in `0 < Re s < 1` has
real part `1/2`. Mathlib's `riemannZeta` agrees with the Dirichlet series on `Re s > 1`, and is
the meromorphic continuation elsewhere; its value at the pole `s = 1` is junk but lies outside
the strip. On the strip `Gammaℝ` has no poles, so the values there are genuine. -/
theorem reading_rh :
    ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1 / 2 := by
  sorry

/-- Generalized Riemann hypothesis for primitive Dirichlet characters (family 384 scope):
for every modulus `N ≥ 1` and every primitive character `χ` mod `N`, every zero of the
L-function `L(χ, s)` in `0 < Re s < 1` has real part `1/2`.
`DirichletCharacter.LFunction` is Mathlib's analytic continuation (defined via Hurwitz zeta),
not the series `LSeries`, which is `0` for `Re s ≤ 1`. The trivial character mod `1` is primitive
(conductor `1`) and its L-function is `riemannZeta` (Mathlib lemma `LFunction_modOne_eq`), so
this includes RH. The only possible pole in the strip is absent: `s = 1` is excluded, and for
`χ ≠ 1` the L-function is entire. Modulus `0` is not a modulus of a Dirichlet character here. -/
theorem reading_grh :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    DirichletCharacter.IsPrimitive χ →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
  sorry

/-!
## Comments: ambiguities, choices and open points

* `rad`: `∏ p ∈ m.primeFactors, p`, so `rad 1 = 1`. Used only on positive products.
* Coprimality: pairwise (`Nat.Coprime`), which is equivalent under `a + b = c` to the triple gcd
  condition. The source writes "coprime" for the triple.
* Real power `rad^(1+ε)`: `Real.rpow` (`^` with real exponent). Base `rad ≥ 2` for valid triples,
  so no issues with `0 ^ x`.
* Quality: `Real.log c / Real.log rad`. Division by zero would give `0` and make a triple fail
  the condition, but `rad(abc) = 1` is impossible for a valid triple (it would force `a=b=c=1`,
  and `1+1 ≠ 1`). So no junk value can help a triple.
* "Finitely many triples": a `Set` of `ℕ × ℕ × ℕ` (as `(a,b,c)`) is `Set.Finite`.
  Triples with equal entries cannot occur (coprime, positive, `a+b=c`), so no triple is excluded
  by an accidental convention.
* `K_ε` in `reading_abc_uniform` is any real; a non-positive value would make the claim false
  (rad is positive), so no junk makes it easier. The source's `K_ε` is the least such constant.
* `reading_abc_explicit`: `tow` on `ℝ` with real power `2 ^ _`, so all values are genuine
  (inputs positive). `N = 1 + ⌈1/ε⌉₊` is the natural-number ceiling, coerced to `ℝ`, which is
  the value the source uses for real `ε > 0`. `(10:ℝ)^15 * N` is the real product.
  The source's `max` with `c` on the left matches.
* Transcendence degree: `Algebra.trdeg` is a cardinal (supremum of cardinalities of algebraically
  independent subsets), with no `0`-by-convention: an algebra with infinite transcendence
  would give an infinite cardinal, so no junk. Here the field is finitely generated, so the value
  is finite.
* `rk_ℚ z`: `Module.finrank ℚ (Submodule.span ℚ (Set.range z))`. The span of finitely many
  vectors in `ℂ` is finite-dimensional, so `finrank` is the true dimension and not the junk `0`
  for infinite dimension.
* Field `ℚ(z, e^z)`: `IntermediateField.adjoin ℚ` of the union of the two ranges, in `ℂ`.
  This is the subfield generated by the entries and their exponentials.
* `reading_schanuel_classical`: "at least m of the 2m numbers algebraically independent" is
  formalized as a finset `T` of indices of size `≥ m` whose subfamily is algebraically
  independent. `LinearIndependent ℚ z` is over `ℚ` acting on `ℂ`.
* Beal: `i, j, k : ℤ` with `≥ 3`, powers by `zpow` in `ℚ`. `x,y,z : ℕ` positive.
  The common prime is `∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z`.
* FLT: same integer exponent convention, `n : ℤ`, `3 ≤ n`, no solution in positive naturals.
  Not Mathlib's `FermatLastTheorem`.
* ERH, `ζ_K`: no Mathlib continuation exists, so the claim quantifies over every
  `MeromorphicOn f univ` agreeing with the series for `Re s > 1` (see the docstring).
  "Zero" is `0 < meromorphicOrderAt f z`, so a pole (negative order) is never a zero.
  The ideal norm is `Ideal.absNorm` (cardinality of the quotient). `dedekindSeries` uses the
  subtype of nonzero ideals, which avoids the `absNorm ⊥ = 0` junk term.
  Universe: `K : Type`. The source's "every number field" is over this universe.
* RH: `riemannZeta` is Mathlib's `hurwitzZetaEven 0`. Its value at `s = 1` is not used
  (outside the strip).
* GRH: `DirichletCharacter.LFunction χ s` (Mathlib's continuation, via `ZMod.LFunction`).
  Not `LSeries`, which is `0` for `Re s ≤ 1`. Trivial character mod `1` is covered by
  `LFunction_modOne_eq = riemannZeta`. Modulus `N` is `NeZero`, so `N ≥ 1`.
* Open points in the source: the excerpts do not say whether `ζ_K` is the continuation on all of
  `ℂ` or just the strip (the paper uses the plane; I use the plane). The Schanuel source says
  "for rationally independent z_j the lower bound is m", which matches the classical form.
  The GRH scope only says "the same holds"; I took it to mean all primitive characters, including
  the trivial one mod 1.
-/

end ReaderBigC
