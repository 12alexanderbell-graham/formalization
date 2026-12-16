import Mathlib

open Complex

universe u

namespace ReaderBigB

/-- Radical: product of the distinct primes dividing `n`; `rad 1 = 1` (empty product).
(`rad 0 = 1` too by junk, but is never used: all arguments below are positive.) -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `N = 1 + ⌈1/ε⌉` (for ε > 0, `1/ε > 0`, so `Nat.ceil` agrees with the integer ceiling). -/
noncomputable def Nε (ε : ℝ) : ℕ := 1 + ⌈1 / ε⌉₊

/-- Tower of twos: `tow 0 t = t`, `tow (j+1) t = 2 ^ tow j t`. -/
def tow : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 2 ^ tow j t

/-- 1. Beal's conjecture. Exponents are naturals (equivalent to integers ≥ 3). -/
theorem reading_beal :
    ∀ x y z i j k : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ i → 3 ≤ j → 3 ≤ k →
      x ^ i + y ^ j = z ^ k →
      ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z := sorry

/-- 2. Fermat's Last Theorem. -/
theorem reading_flt :
    ∀ n : ℕ, 3 ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ n + y ^ n ≠ z ^ n := sorry

/-- 3. abc, uniform form. -/
theorem reading_abc_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε) := sorry

/-- 4. abc, finiteness form. -/
theorem reading_abc_finite :
    ∀ ε : ℝ, 0 < ε →
      Set.Finite {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        Nat.Coprime t.1 t.2.1 ∧ Nat.Coprime t.2.1 t.2.2 ∧ Nat.Coprime t.1 t.2.2 ∧
        t.1 + t.2.1 = t.2.2 ∧
        (rad (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)} := sorry

/-- 5. abc, quality form. -/
theorem reading_abc_quality :
    ∀ ε : ℝ, 0 < ε →
      Set.Finite {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        Nat.Coprime t.1 t.2.1 ∧ Nat.Coprime t.2.1 t.2.2 ∧ Nat.Coprime t.1 t.2.2 ∧
        t.1 + t.2.1 = t.2.2 ∧
        1 + ε < Real.log (t.2.2 : ℝ) / Real.log (rad (t.1 * t.2.1 * t.2.2) : ℝ)} := sorry

/-- 6. Effective abc (Main Theorem). -/
theorem reading_abc_explicit :
    ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c → a + b = c →
      (c : ℝ) ≤ max ((tow 6 (10 ^ 15 * Nε ε) : ℕ) : ℝ) ((rad (a * b * c) : ℝ) ^ (1 + ε)) := sorry

/-- 7. Schanuel's conjecture (cardinal-valued transcendence degree of the field generated over ℚ
by the entries and their exponentials, inside ℂ). -/
theorem reading_schanuel :
    ∀ (m : ℕ) (z : Fin m → ℂ),
      ((Module.finrank ℚ (Submodule.span ℚ (Set.range z)) : ℕ) : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i => Complex.exp (z i)))) :=
  sorry

/-- 8. Classical form: among the `2m` numbers (indexed by `Fin m ⊕ Fin m`), at least `m` indices
give an algebraically independent subfamily. -/
theorem reading_schanuel_classical :
    ∀ (m : ℕ) (z : Fin m → ℂ), LinearIndependent ℚ z →
      ∃ S : Finset (Fin m ⊕ Fin m), m ≤ S.card ∧
        AlgebraicIndependent ℚ
          (fun i : S => (Sum.elim z (fun j => Complex.exp (z j)) i.1 : ℂ)) := sorry

/-- 9. e and π are algebraically independent over ℚ. -/
theorem reading_e_pi : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := sorry

/-- The Dirichlet series of a number field: sum over nonzero ideals of `N𝔞 ^ (-s)`
(`Complex.cpow`; the sum is only meaningful for `Re s > 1`). -/
noncomputable def dedekindSeries (K : Type u) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥}, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)

/-- `f` is a continuation of ζ_K: meromorphic on all of ℂ and equal to the series on `Re s > 1`. -/
def IsDedekindContinuation (K : Type u) [Field K] [NumberField K] (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ ∀ s : ℂ, 1 < s.re → f s = dedekindSeries K s

/-- 10. ERH. Existence of the continuation (Hecke) is part of the statement, so the universal
claim is not vacuous; zeros are positive meromorphic order, independent of values at points. -/
theorem reading_erh :
    ∀ (K : Type u) [Field K] [NumberField K],
      (∃ f, IsDedekindContinuation K f) ∧
      ∀ f, IsDedekindContinuation K f → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        0 < meromorphicOrderAt f s → s.re = 1 / 2 := sorry

/-- 11. RH, with Mathlib's `riemannZeta` (the meromorphic continuation; at s = 1 its value is a
convention, irrelevant as `1` is not in the strip). -/
theorem reading_rh :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := sorry

/-- 12. GRH for primitive Dirichlet characters, with `DirichletCharacter.LFunction` (the entire
function, or meromorphic with pole at 1 for trivial character, extending the series). -/
theorem reading_grh :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := sorry

/-
AMBIGUITIES AND CHOICES

rad: product over `Nat.primeFactors`; rad 1 = 1. Coprimality: all three pairwise `Nat.Coprime`; given
a + b = c this is equivalent to gcd(a,b)=1 or gcd of the triple = 1, so no strengthening/weakening.
Real power: `Real.rpow` of `(rad : ℝ)` (positive base, so no rpow junk). K is any real in the
uniform form (no positivity needed). Triples are `ℕ × ℕ × ℕ` in a `Set`, `Set.Finite`.
Quality: Real.log c / Real.log rad; rad = 1 would give 0 by x/0=0, but rad(abc)=1 forces a=b=c=1,
contradicting a+b=c, so it never occurs and is no loophole. log c > 0 as c ≥ 2.
Beal: exponents ℕ with ≥ 3 (equivalent to ℤ ≥ 3). FLT: ℕ with positivity, no ℕ subtraction.
Explicit abc: tow in ℕ (no junk; huge but only a definition), N = 1 + ⌈1/ε⌉₊, max in ℝ.
Schanuel: `Algebra.trdeg ℚ` of the intermediate field `ℚ(z, exp z)` of ℂ is Cardinal-valued; it is
finite here (at most 2m) so no 0-by-convention issue. rk = `Module.finrank` of the span of the finite
range, finite-dimensional, so finrank is the true dimension; cast to Cardinal. Classical form: indexed
by Fin m ⊕ Fin m, so coincident numbers (e.g. z_i = e^{z_j}) cannot be double counted; subset S of
indices of cardinality ≥ m with the subfamily algebraically independent. m = 0 trivial.
e, π: as reals, `![exp 1, π] : Fin 2 → ℝ`, ℚ-algebraically independent.
ERH: Mathlib has `NumberField.dedekindZeta` but it is `LSeries`, junk 0 for Re s ≤ 1, and no
continuation; so I quantify over every ℂ → ℂ function meromorphic on univ (`MeromorphicOn`) that
equals the series on Re s > 1. Such f is unique up to a codiscrete set (identity theorem) but
`MeromorphicOn` allows arbitrary junk values at isolated points, hence a "zero" is defined as
`meromorphicOrderAt f s > 0` (this is value independent; order ⊤ would mean f ≡ 0 near s, impossible
as then f ≡ 0 by identity theorem contradicting f = series ≠ 0 for Re>1... included anyway).
The series: tsum over the subtype of nonzero ideals of 𝓞 K, `Ideal.absNorm` (= |𝓞 K/𝔞|), cpow with
natural base cast (base ≥ 1, no 0^x junk). The ∃ conjunct (Hecke) prevents vacuity; if no f existed
the ∀ would be vacuously true, so it's asserted. Strictly this makes the claim stronger than the
paper's theorem (it also asserts Hecke's known theorem). K : Type u for arbitrary universe u (every
number field is isomorphic to one in Type 0 but this covers all). Number field = `Field K`,
`NumberField K` (char zero, finite dimensional over ℚ), ring of integers `𝓞 K`.
RH: Mathlib's `riemannZeta` is the meromorphic continuation, equal to the series for Re s > 1; at
s = 1 Mathlib gives a conventional value (not a true value), but s = 1 has Re = 1 and is outside the
strip, so irrelevant. Zeros there = value zero is faithful as ζ is differentiable at all s ≠ 1.
GRH: `DirichletCharacter.LFunction` is the continuation (agrees with series for Re > 1);
primitive = `DirichletCharacter.IsPrimitive` (conductor = modulus). Trivial character of modulus 1
is primitive, and its L-function is riemannZeta (pole at 1 not in strip), so it's included and gives
RH. NeZero N required by Mathlib (N = 0 excluded). Value zero is faithful: differentiable on the
strip for every χ (only possible pole is s = 1).
Left open by the source: Beal exponent types, form of the continuation, definition of "zero" at poles.
-/

end ReaderBigB
