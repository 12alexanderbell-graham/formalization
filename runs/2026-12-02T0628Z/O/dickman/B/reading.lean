import Mathlib

namespace ReaderB

open Filter Topology

/-- Largest prime divisor, with `Pplus 1 = 1` as in the text.  For `n ≥ 2` the supremum over the
nonempty finite set `n.primeFactors` is its maximum, so no empty-sup junk arises on the range used.
(`Pplus 0 = 0` is never used: all counts below start at `n = 2`.) -/
def Pplus (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactors.sup id

/-- `ρ` is a Dickman–de Bruijn function: continuous on `[0,∞)`, equal to `1` on `[0,1]`, and for each
`u > 1` differentiable at `u` with `u * ρ'(u) = -ρ(u-1)`.  The derivative is existentially quoted
(`HasDerivAt`), so there is no `deriv` junk. -/
def IsDickman (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧ (∀ u ∈ Set.Icc (0:ℝ) 1, ρ u = 1) ∧
    ∀ u : ℝ, 1 < u → ∃ d : ℝ, HasDerivAt ρ d u ∧ u * d = - ρ (u - 1)

open Classical in
/-- Theorem 1.1, limit over all real `X`, ordinary counting. -/
theorem reading_joint_dickman (ρ : ℝ → ℝ) (hρ : IsDickman ρ) (a b : ℝ)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun X : ℝ =>
        (1 / X) * (((Finset.Icc 2 ⌊X⌋₊).filter
          (fun n : ℕ => (Pplus n : ℝ) ≤ (n : ℝ) ^ a ∧ (Pplus (n + 1) : ℝ) ≤ (n : ℝ) ^ b)).card : ℝ))
      atTop (𝓝 (ρ (1 / a) * ρ (1 / b))) := sorry

open Classical in
/-- Corollary 1.2, the ordering `P⁺(n) < P⁺(n+1)`. -/
theorem reading_comparison_lt :
    Tendsto (fun X : ℝ =>
        (1 / X) * (((Finset.Icc 2 ⌊X⌋₊).filter (fun n : ℕ => Pplus n < Pplus (n + 1))).card : ℝ))
      atTop (𝓝 (1 / 2)) := sorry

open Classical in
/-- Corollary 1.2, the reverse ordering `P⁺(n+1) < P⁺(n)` has the same density. -/
theorem reading_comparison_gt :
    Tendsto (fun X : ℝ =>
        (1 / X) * (((Finset.Icc 2 ⌊X⌋₊).filter (fun n : ℕ => Pplus (n + 1) < Pplus n)).card : ℝ))
      atTop (𝓝 (1 / 2)) := sorry

/-
AMBIGUITIES AND CHOICES
* ρ: the text says "the continuous function on [0,∞) determined by" the two conditions.  I do not
  assume existence/uniqueness inside a definition (no Classical.choose); instead `IsDickman ρ` is the
  predicate and the theorem quantifies over every ρ satisfying it.  Uniqueness is classical, so this is
  equivalent to the text's ρ; if no such ρ existed the theorem would be vacuous (it does exist).
  Derivative condition is only imposed for u > 1 (at u = 1 differentiability is not claimed; continuity
  there comes from ContinuousOn).  Values of ρ on negatives are unconstrained and never used since
  1/a, 1/b > 1.
* The relation u ρ'(u) = -ρ(u-1) is kept multiplied out (no division by u), as in the text.
* P⁺: defined via Finset.sup id on primeFactors (junk 0 only at n = 0, never used); n ≥ 2 only in counts.
* Counting: n ranges over naturals 2 ≤ n ≤ X, written Icc 2 ⌊X⌋₊ (⌊X⌋₊ is the true floor for X ≥ 0,
  and X → ∞ so negative X is irrelevant).  The cardinality is of a Finset (finite), so no Nat.card junk.
  "1/X" is a real division; 1/0 junk only at X = 0, irrelevant for the filter atTop.
* Thresholds `n ^ a` use Real.rpow with base n ≥ 2 > 0, so no negative-base junk.  The inequality
  P⁺(n) ≤ n^a is compared in ℝ via casts.  Both P⁺(n) and P⁺(n+1) are compared with powers of n (not n+1),
  exactly as the text.
* Corollary 1.2: split into two theorems (< and the reverse >); limit 1/2 stated as 𝓝 (1/2) in ℝ.
* Limit "over all real X" is Tendsto along atTop on ℝ (not just integer X).
-/

end ReaderB
