import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of dickman, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/dickman/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T0628Z/O/dickman/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0628Z/O/dickman/C/reading.lean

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
