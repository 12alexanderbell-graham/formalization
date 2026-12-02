import Mathlib

/-!
Blind reading of the joint Dickman law for consecutive integers.
Definitions are written from the excerpt; the claims are stated with sorry.
-/

open Filter Topology

namespace ReaderC

/-- Largest prime divisor P^+(n), with P^+(1) = 1. For n >= 2 this is the
maximum of the prime factors of n. The value at 0 is not used by the claims. -/
def Pplus (n : ℕ) : ℕ :=
  if n = 1 then 1 else n.primeFactors.sup id

/-- The Dickman-de Bruijn function is pinned down as any function on the reals
that is continuous on the nonnegative reals, equal to one on the unit interval,
and satisfies u rho'(u) = -rho(u-1) at every u > 1 (stated with HasDerivAt).
Nothing is assumed about rho on the negative reals. -/
def IsDickmanRho (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, ρ u = 1) ∧
  (∀ u : ℝ, 1 < u → HasDerivAt ρ (-(ρ (u - 1)) / u) u)

/-- Theorem 1.1: the joint Dickman law with fixed exponents a, b in (0, 1),
over all real X, with ordinary unweighted counting. -/
theorem reading_dickman_thm_1_1 (ρ : ℝ → ℝ) (hρ : IsDickmanRho ρ)
    (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto
      (fun X : ℝ =>
        (1 / X) *
          ((Set.ncard {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧
              ((Pplus n : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∧
              ((Pplus (n + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ b} : ℕ) : ℝ))
      atTop (𝓝 (ρ (1 / a) * ρ (1 / b))) := sorry

/-- Corollary 1.2, first ordering: P^+(n) < P^+(n+1) has natural density one half. -/
theorem reading_dickman_cor_1_2_lt :
    Tendsto
      (fun X : ℝ =>
        (1 / X) *
          ((Set.ncard {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧
              Pplus n < Pplus (n + 1)} : ℕ) : ℝ))
      atTop (𝓝 (1 / 2)) := sorry

/-- Corollary 1.2, reverse ordering: P^+(n+1) < P^+(n) has natural density one half. -/
theorem reading_dickman_cor_1_2_gt :
    Tendsto
      (fun X : ℝ =>
        (1 / X) *
          ((Set.ncard {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X ∧
              Pplus (n + 1) < Pplus n} : ℕ) : ℝ))
      atTop (𝓝 (1 / 2)) := sorry

end ReaderC

/-
Ambiguities and choices.

1. P^+(1) = 1 is built into Pplus. For n >= 2 Pplus n is the maximum of the
   prime factors (Finset.sup id on a nonempty set). Pplus 0 is 0 by the
   formula (primeFactors 0 is empty); it is never used, since every counting
   set requires 2 <= n.

2. rho is not constructed. IsDickmanRho is the predicate read off the text:
   continuity on [0, infinity), value one on [0, 1], and the differential
   relation at each u > 1 with derivative existing there. The text does not
   state a differentiability requirement at u = 1, so none is imposed.
   Theorem 1.1 quantifies over every rho satisfying the predicate. The
   classical theory (not formalized here) says such rho exists and is unique
   on [0, infinity), so the quantification is not vacuous, but no existence or
   uniqueness theorem is stated here.

3. The text's rho(u) relation is u rho'(u) = -rho(u-1). I wrote the derivative
   as -(rho (u-1)) / u, which is the same relation for u > 1 (u != 0).

4. Theorem 1.1 uses the limit as X tends to infinity over the reals
   (Filter.atTop on ℝ), with 1/X as the normalization, and counts integers n
   with 2 <= n and n <= X (real comparison, so the count is over the
   integers up to X). Set.ncard is used. For each real X the set is finite
   (it is bounded by X), so ncard is the true count and not the junk value 0.

5. The thresholds are compared in ℝ: (Pplus n : ℝ) <= (n : ℝ) ^ a, with
   rpow. The base n is at least 2 in the set, so the rpow is the usual real
   power and not a junk value for negative bases.

6. The text says the limit is taken over all real X. Corollary 1.2 is written
   without rho because the text states it without rho. Its right-hand side
   1/2 is the value displayed in the text. The text's sentence "The reverse
   ordering has the same natural density" is read as stating the reverse
   limit equals 1/2, which is what the displayed density claims for the
   forward case; the reverse case is stated separately so that each
   ordering is a separate theorem.

7. Natural density in Corollary 1.2 is read with the same normalization as
   Theorem 1.1: (1/X) times the count of 2 <= n <= X, limit as X tends to
   infinity over the reals. The text does not spell out whether the count
   is over n <= X or n <= floor X; these agree for integers.

8. The fixed thresholds X^a, X^b and the moving-threshold statement from the
   text's Section 2 are not in the excerpt; only Theorem 1.1 and Corollary
   1.2 are formalized, as the brief asks.
-/
