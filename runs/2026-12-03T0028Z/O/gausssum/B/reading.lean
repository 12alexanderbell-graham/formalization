import Mathlib

open Filter Asymptotics

namespace ReaderB

/-! Reading of O127: first moment of cubic Gauss sums over primary Eisenstein primes. -/

/-- ω = e^{2πi/3}. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- 𝒪 = ℤ[ω], as the subalgebra of ℂ generated over ℤ by ω. -/
noncomputable def O : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {ω}

/-- ω as an element of 𝒪. -/
noncomputable def ωO : O := ⟨ω, Algebra.self_mem_adjoin_singleton ℤ ω⟩

/-- The norm N(z) = z z̄ = |z|^2 (a real number; a natural number on 𝒪). -/
noncomputable def Nrm (z : O) : ℝ := Complex.normSq (z : ℂ)

/-- The norm as a natural number: floor of the (integer-valued) real norm. -/
noncomputable def NrmN (z : O) : ℕ := ⌊Nrm z⌋₊

/-- Primary: congruent to 1 modulo 3. -/
def Primary (b : O) : Prop := b - 1 ∈ Ideal.span {(3 : O)}

/-- Primary primes: prime elements of 𝒪 congruent to 1 mod 3. -/
def PrimaryPrime (π : O) : Prop := Prime π ∧ Primary π

/-- Cubic residue symbol χ_b(v) for primary prime b: zero if b divides v, otherwise the cube root of
unity (1, ω, ω²) congruent to v^((N b - 1)/3) modulo b. -/
noncomputable def chi (b v : O) : ℂ :=
  open Classical in
  if v ∈ Ideal.span {b} then 0
  else if v ^ ((NrmN b - 1) / 3) - 1 ∈ Ideal.span {b} then 1
  else if v ^ ((NrmN b - 1) / 3) - ωO ∈ Ideal.span {b} then ω
  else ω ^ 2

/-- e(x) = exp(2πix) for complex x. -/
noncomputable def e (x : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Trace z + z̄. -/
def Tr (z : ℂ) : ℂ := z + (starRingEnd ℂ) z

/-- Normalized Gauss sum G(b): sum over residues v mod b, indexed by the quotient 𝒪/(b), with the
representative `Quotient.out` (the summand is independent of the representative). -/
noncomputable def G (b : O) : ℂ :=
  (1 / (Real.sqrt (Nrm b) : ℂ)) *
    ∑ᶠ r : O ⧸ Ideal.span {b}, chi b (Quotient.out r) * e (Tr (((Quotient.out r : O) : ℂ) / (b : ℂ)))

/-- c_* = (2π)^{2/3} / (3 Γ(2/3)). -/
noncomputable def cstar : ℝ := (2 * Real.pi) ^ ((2 : ℝ) / 3) / (3 * Real.Gamma (2 / 3))

/-- Sum of `f` over primary primes π with N π ≤ X (a finite set). -/
noncomputable def psum (f : O → ℂ) (X : ℝ) : ℂ :=
  ∑ᶠ π ∈ {π : O | PrimaryPrime π ∧ Nrm π ≤ X}, f π

/-- Kummer's sum S_p = Σ_{x mod p} e(x³/p). -/
noncomputable def S (p : ℕ) : ℂ := ∑ x ∈ Finset.range p, e (((x : ℂ) ^ 3) / (p : ℂ))

/-- Angular character θ_ℓ(z) = (z/|z|)^ℓ. -/
noncomputable def theta (ℓ : ℤ) (z : ℂ) : ℂ := (z / (‖z‖ : ℂ)) ^ ℓ

/-- Theorem 1.1. -/
theorem readingMain :
    (fun X : ℝ => psum G X - ((6 / 5 * cstar : ℝ) : ℂ) * ((X ^ ((5 : ℝ) / 6) / Real.log X : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ ((5 : ℝ) / 6) / Real.log X) := sorry

/-- Theorem 1.1, explicit ε–X₀ form. -/
theorem readingMainEps : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ‖psum G X - ((6 / 5 * cstar : ℝ) : ℂ) * ((X ^ ((5 : ℝ) / 6) / Real.log X : ℝ) : ℂ)‖
      ≤ ε * (X ^ ((5 : ℝ) / 6) / Real.log X) := sorry

/-- Log-weighted form. -/
theorem readingLogWeighted :
    (fun X : ℝ => psum (fun π => G π * ((Real.log (Nrm π) : ℝ) : ℂ)) X
        - ((6 / 5 * cstar : ℝ) : ℂ) * ((X ^ ((5 : ℝ) / 6) : ℝ) : ℂ))
      =o[atTop] (fun X : ℝ => X ^ ((5 : ℝ) / 6)) := sorry

/-- Rational-prime consequence: sum over primes p ≤ X, p ≡ 1 mod 3 of S_p/(2√p) ∼ (3/5) c_* X^{5/6}/log X,
and this constant equals (2π)^{2/3}/(5 Γ(2/3)). -/
theorem readingRational :
    IsEquivalent atTop
      (fun X : ℝ => ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter (fun p => p.Prime ∧ p % 3 = 1),
          S p / ((2 * Real.sqrt p : ℝ) : ℂ))
      (fun X : ℝ => ((3 / 5 * cstar : ℝ) : ℂ) * ((X ^ ((5 : ℝ) / 6) / Real.log X : ℝ) : ℂ)) ∧
    3 / 5 * cstar = (2 * Real.pi) ^ ((2 : ℝ) / 3) / (5 * Real.Gamma (2 / 3)) := sorry

/-- Theorem `thm:angular`: for each fixed integer ℓ, the comparison with the model c_* N(π)^{-1/6}
and, for ℓ ≠ 0, the cancellation. -/
theorem readingAngular (ℓ : ℤ) :
    (fun X : ℝ => psum (fun π => theta ℓ (π : ℂ) *
          (G π - (((cstar * (Nrm π) ^ (-(1 : ℝ) / 6) : ℝ)) : ℂ))) X)
      =o[atTop] (fun X : ℝ => X ^ ((5 : ℝ) / 6) / Real.log X) := sorry

theorem readingAngularCancellation (ℓ : ℤ) (hℓ : ℓ ≠ 0) :
    (fun X : ℝ => psum (fun π => theta ℓ (π : ℂ) * G π) X)
      =o[atTop] (fun X : ℝ => X ^ ((5 : ℝ) / 6) / Real.log X) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES.
* 𝒪: no Eisenstein-integer structure assumed in Mathlib; I use the subalgebra Algebra.adjoin ℤ {ω} of ℂ
  (a commutative ring, so Ideal, Prime, quotients are available). It equals ℤ[ω] by definition.
* Norm: Nrm z = normSq z, real. Its integer value is needed as an exponent: NrmN = floor of it (exact because the norm of an
  element of ℤ[ω] is an integer; no junk, since never negative). In chi, (NrmN b - 1)/3 uses ℕ subtraction
  but NrmN b ≥ 1 for b ≠ 0 and b ≡ 1 mod 3 prime gives N b ≡ 1 mod 3 so division is exact.
* Primary: b - 1 ∈ (3). "Primary prime": Prime in 𝒪 and primary. The paper's "prime to 3" is implied. Sum over ideals =
  sum over primary generators; that is the sum over PrimaryPrime elements, each counted once; conjugate primes counted separately.
* chi: defined for every b, correct only for prime b (my use). By cases: 0 if b | v; else the unique of 1, ω, ω² congruent to
  v^((N b-1)/3) mod b (third case taken as the leftover ω², right for prime b). No choice function or junk element is needed.
* G: sum over the quotient 𝒪/(b) as a finsum; the quotient is finite for b ≠ 0 (finsum of a finite-support function, no junk).
  The summand uses Quotient.out; it is independent of the representative (chi is, and e(Tr(w)) = 1 for w ∈ 𝒪).
  1/√N(b) as complex. e(Tr(v/b)) uses the complex trace z + conj z (real).
* Sums over N π ≤ X: finsum over the set {π : PrimaryPrime π, N π ≤ X}, which is finite (finitely many lattice points), so no junk.
* Asymptotics: X → +∞ in ℝ (atTop); X^(5/6)/log X is rpow with positive base and positive log for large X; the statements
  only concern large X, so values at X ≤ 1 do not matter. ε–X₀ form given too (X₀ ≥ 2).
* "∼" in the rational-prime statement is Asymptotics.IsEquivalent (ratio → 1), as in the source. Sum over rational primes
  p ≤ X, p ≡ 1 mod 3: Finset over Iic ⌊X⌋₊ (floor junk only for X < 0, irrelevant at atTop); S_p indexed over x = 0..p-1.
  The paper's remark that p ≡ 2 mod 3 and p = 3 do not matter is not asserted. The pairing identity G(π)+G(π̄)=S_p/√p is
  not stated.
* Angular: θ_ℓ(z) = (z/|z|)^ℓ with integer power in ℂ (z ≠ 0 for primes). Model term c_* N(π)^(-1/6) with positive base.
  o_ℓ means ℓ fixed, which is the quantifier order ∀ ℓ then o. The formula's o is in ℂ with norm.
* log-weighted statement uses Real.log (Nrm π), positive since Nrm π ≥ 4 for primary primes.
-/
