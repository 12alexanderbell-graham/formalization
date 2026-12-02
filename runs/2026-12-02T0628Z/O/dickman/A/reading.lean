import Mathlib

/-!
# Blind reading (reader A): the joint Dickman law for consecutive integers

Definitions of `P⁺`, of the Dickman–de Bruijn function (as a characterising predicate),
of the counting functions, and the statements of Theorem 1.1 and Corollary 1.2.
-/

namespace ReaderA

open Filter Topology

/-- `P⁺(n)`: for an integer `n ≥ 2` its largest prime divisor, and `P⁺(1) = 1`.
The text only defines `P⁺` on positive integers; the value `1` at `n = 0` is never used
(all statements below only evaluate `P⁺` at `n ≥ 2` and `n + 1 ≥ 3`). -/
def Pplus (n : ℕ) : ℕ :=
  if h : 1 < n then n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h) else 1

/-- The defining properties of the Dickman–de Bruijn function, exactly as the text states them:
`ρ` is continuous on `[0, ∞)`, `ρ u = 1` for `0 ≤ u ≤ 1`, and for `u > 1` the function is
differentiable at `u` with `u ρ'(u) = -ρ(u - 1)`. Values on `(-∞, 0)` are unconstrained. -/
def IsDickmanRho (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ (Set.Ici 0) ∧
  (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ρ u = 1) ∧
  (∀ u : ℝ, 1 < u → ∃ d : ℝ, HasDerivAt ρ d u ∧ u * d = -ρ (u - 1))

/-- "The continuous function on `[0,∞)` determined by ..." : such a function exists. -/
theorem reading_dickmanRho_exists : ∃ ρ : ℝ → ℝ, IsDickmanRho ρ := sorry

/-- "... determined by ...": any two such functions agree on `[0, ∞)`. -/
theorem reading_dickmanRho_unique (ρ₁ ρ₂ : ℝ → ℝ) (h₁ : IsDickmanRho ρ₁)
    (h₂ : IsDickmanRho ρ₂) : Set.EqOn ρ₁ ρ₂ (Set.Ici 0) := sorry

/-- `#{2 ≤ n ≤ X : P⁺(n) ≤ n^a, P⁺(n+1) ≤ n^b}`, for real `X`.
For `X ≥ 0`, the naturals `n` with `(n : ℝ) ≤ X` are exactly those with `n ≤ ⌊X⌋₊`;
for `X < 0` the set is empty and `⌊X⌋₊ = 0` also gives the empty set. -/
noncomputable def jointCount (a b X : ℝ) : ℕ :=
  ((Finset.Icc 2 ⌊X⌋₊).filter (fun n =>
      (Pplus n : ℝ) ≤ (n : ℝ) ^ a ∧ (Pplus (n + 1) : ℝ) ≤ (n : ℝ) ^ b)).card

/-- `#{2 ≤ n ≤ X : P⁺(n) < P⁺(n+1)}`. -/
noncomputable def ltCount (X : ℝ) : ℕ :=
  ((Finset.Icc 2 ⌊X⌋₊).filter (fun n => Pplus n < Pplus (n + 1))).card

/-- `#{2 ≤ n ≤ X : P⁺(n) > P⁺(n+1)}` (the reverse ordering). -/
noncomputable def gtCount (X : ℝ) : ℕ :=
  ((Finset.Icc 2 ⌊X⌋₊).filter (fun n => Pplus (n + 1) < Pplus n)).card

/-- Theorem 1.1 (joint Dickman law): for every fixed `a, b ∈ (0,1)`,
`(1/X) #{2 ≤ n ≤ X : P⁺(n) ≤ n^a, P⁺(n+1) ≤ n^b} → ρ(1/a) ρ(1/b)` as the real `X → ∞`.
Stated for every `ρ` satisfying the defining properties (see the existence theorem above). -/
theorem reading_joint_dickman_law (ρ : ℝ → ℝ) (hρ : IsDickmanRho ρ)
    (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun X : ℝ => (1 / X) * (jointCount a b X : ℝ)) atTop
      (𝓝 (ρ (1 / a) * ρ (1 / b))) := sorry

/-- Corollary 1.2: `(1/X) #{2 ≤ n ≤ X : P⁺(n) < P⁺(n+1)} → 1/2`. -/
theorem reading_comparison_lt :
    Tendsto (fun X : ℝ => (1 / X) * (ltCount X : ℝ)) atTop (𝓝 (1 / 2)) := sorry

/-- Corollary 1.2, second sentence: the reverse ordering `P⁺(n) > P⁺(n+1)` has the same
natural density `1/2`. -/
theorem reading_comparison_gt :
    Tendsto (fun X : ℝ => (1 / X) * (gtCount X : ℝ)) atTop (𝓝 (1 / 2)) := sorry

end ReaderA

/-
Ambiguities and choices (reader A):

1. `P⁺` at 0. The text defines `P⁺(n)` for integers `n ≥ 2` (largest prime divisor) and
   `P⁺(1) = 1`. I use `ℕ → ℕ` and put the value `1` for every `n ≤ 1`; the value at 0 is
   never evaluated by any statement (all evaluations are at `n ≥ 2` and `n + 1`). The largest
   prime divisor is `Finset.max'` of `n.primeFactors`, guarded by `1 < n` so `max'` is applied
   to a nonempty set (no `sup`-of-empty junk).

2. The Dickman–de Bruijn function. The text says ρ is "the continuous function on [0, ∞)
   determined by" `ρ = 1` on `[0,1]` and `u ρ'(u) = -ρ(u-1)` for `u > 1`. I do not define ρ
   by a formula or by Mathlib (Mathlib has none); instead `IsDickmanRho` records exactly the
   stated properties: continuity on `[0, ∞)`, `ρ = 1` on `[0, 1]`, and for each `u > 1`
   existence of a derivative `d` (`HasDerivAt`, two-sided, legitimate since `u` is interior)
   with `u * d = -ρ(u - 1)`. I do not use `deriv` (which would be 0 at non-differentiable
   points); differentiability at each `u > 1` is part of the hypothesis, as the equation
   `u ρ'(u) = ...` presupposes it. No differentiability at `u = 1` is required (it fails there).
   Values for `u < 0` are not determined by the text and are left free. "Determined by" is
   read as an existence-and-uniqueness claim, stated as two separate theorems
   (`reading_dickmanRho_exists`, `reading_dickmanRho_unique`, uniqueness on `[0, ∞)` only).
   The main theorem quantifies over every ρ with these properties; the existence theorem
   guards against vacuity, and uniqueness makes the choice irrelevant. Only values at
   `1/a, 1/b > 1` are used.

3. Counting "over all real X". `X` ranges over `ℝ` with the `atTop` filter. The set
   `{2 ≤ n ≤ X}` is written as `Finset.Icc 2 ⌊X⌋₊`; for `X ≥ 0`, `n ≤ X ↔ n ≤ ⌊X⌋₊`, and
   for `X < 0` both are empty, so no junk arises. Counting is ordinary cardinality (no
   weights). The factor `1/X` is the real division; at `X = 0` it is `0` by Lean's convention,
   but the limit along `atTop` only sees large `X`, so this junk value is irrelevant.

4. The conditions `P⁺(n) ≤ n^a` use `Real.rpow` with base `n ≥ 2 > 0` (no negative base).
   Note the thresholds are `n^a`, `n^b` (moving thresholds, depending on `n`), not `X^a`,
   exactly as displayed in Theorem 1.1. `a, b` range over the open interval `(0, 1)`.

5. Corollary 1.2: "One has lim (1/X) #{2 ≤ n ≤ X : P⁺(n) < P⁺(n+1)} = 1/2. The reverse
   ordering has the same natural density." I state the reverse ordering as the same limit for
   `#{2 ≤ n ≤ X : P⁺(n) > P⁺(n+1)}` (same range `2 ≤ n ≤ X`, same normalisation). Since
   `n` and `n+1` are coprime and both ≥ 2, equality never occurs, so the two theorems are
   consistent. The two orderings are given as two separate theorems.

6. Not formalised (not asked): the classical fixed-threshold statement
   `(1/X) #{n ≤ X : P⁺(n) ≤ X^a} → ρ(1/a)`, the fixed-threshold joint law, and the
   distributional reformulation in terms of `log P⁺(n) / log n`.
-/
