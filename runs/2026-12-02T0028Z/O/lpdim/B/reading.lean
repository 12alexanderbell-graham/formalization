import Mathlib

/-!
# Reading of "Subpolynomial dimension reduction in L_p" (O70)
-/

open MeasureTheory Filter Topology

namespace ReaderB

/-- The `ℓ_p^d` norm `(∑ |y_k|^p)^(1/p)`, with `p > 0` (all bases are non-negative). -/
noncomputable def lpNorm (p : ℝ) {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  (∑ k, |y k| ^ p) ^ (1 / p)

/-- `Embeds p D n d`: for every measure space (in `Type`) and every `n`-point subset, given as
an injective family `x` in the real `L_p`, there are images in `ℓ_p^d` and `s > 0` with
`s‖x_i - x_j‖ ≤ ‖y_i - y_j‖ ≤ D s ‖x_i - x_j‖`. The instance binder `Fact (1 ≤ p)` is needed
for the norm on `Lp`; for `1 < p` it is always available, so it is no restriction. -/
def Embeds (p D : ℝ) (n d : ℕ) : Prop :=
  ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ), Function.Injective x →
      ∃ (y : Fin n → (Fin d → ℝ)) (s : ℝ), 0 < s ∧ ∀ i j,
        s * ‖x i - x j‖ ≤ lpNorm p (y i - y j) ∧ lpNorm p (y i - y j) ≤ D * s * ‖x i - x j‖

/-- `γ(p)`. -/
noncomputable def gamma (p : ℝ) : ℝ := if p < 2 then 2 - p else 1 - 2 / p

/-- Theorem 1.1, displayed bounds for `D > 1`: `d_p(n,D)` is the least `d` with `Embeds`;
so "the lower bound holds for the least `d`" is "it holds for every `d` with the property", and
"the upper bound" is "some `d` with the property satisfies it" (which also gives existence). -/
theorem readingBoundsD (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 < D) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      (∀ d : ℕ, Embeds p D n d → Real.log n / Real.log (1 + 2 * D) ≤ d) ∧
      ∃ d : ℕ, Embeds p D n d ∧ (d : ℝ) ≤ Real.exp (C * Real.log n ^ gamma p) := sorry

/-- Theorem 1.1, exact embeddings, `n ≥ 9`. -/
theorem readingExact (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) :
    ∀ n : ℕ, 9 ≤ n →
      (∀ d : ℕ, Embeds p 1 n d → ((⌊((n : ℝ) - 1) / 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ d) ∧
      ∃ d : ℕ, Embeds p 1 n d ∧ d ≤ n.choose 2 := sorry

/-- Theorem 1.1, the limit, for every choice `dd n` of the least dimension. -/
theorem readingLimit (p : ℝ) (hp : 1 < p) (hp2 : p ≠ 2) (D : ℝ) (hD : 1 ≤ D)
    (dd : ℕ → ℕ) (hdd : ∀ n : ℕ, 2 ≤ n → IsLeast {d : ℕ | Embeds p D n d} (dd n)) :
    (∀ n : ℕ, 2 ≤ n → 1 ≤ dd n) ∧
    Tendsto (fun n : ℕ => Real.log (dd n) / Real.log n) atTop
      (𝓝 (if D = 1 then (2 : ℝ) else 0)) := sorry

/-!
## Ambiguities and choices

* "Any `L_p` space": all measure spaces `(α, μ)` with `α : Type` (universe 0). The text says the
  same quantity results from restricting to `ℓ_p^m`, which lives in `Type`, so nothing is lost.
  `L_p` is Mathlib's `Lp ℝ (ENNReal.ofReal p) μ` (real scalars, classes of functions).
* "`n`-point subset": an injective family `Fin n → L_p`.
* Target norm: written explicitly as `lpNorm`, a real power of a sum of non-negative terms
  (`|y k|^p` with `p > 1`, no negative rpow base; exponent `1/p` with `p ≠ 0`).
* "The least integer `d`": existence is part of the claim, so I never use `sInf`/`Nat.find`.
  Lower bounds say "every `d` with the property", upper bounds say "some `d` with the property
  satisfies the bound"; since the property is monotone in `d` (pad with zeros), together these
  mean the same as bounds on the least `d`. The limit takes an arbitrary function `dd` of
  least elements (`IsLeast`), vacuous only if no least element exists, which the first two
  theorems exclude.
* `C_{p,D}` is a real number, chosen after `p, D` and before `n`.
* `Real.log n` for `n ≥ 2` is positive; `Real.log (1+2D) > 0`; `log n ^ γ` is an `rpow` with
  non-negative base. `1 - 2/p` has `p > 1`. In the limit, `Real.log (dd n)` with `dd n = 0`
  would be a junk zero, so I add the conjunct `1 ≤ dd n` (true: follows from the lower bounds).
* `⌊(n-1)/4⌋` is `Nat.floor` of the real number `(n-1)/4`, with `n ≥ 9` (no truncation in `n-1`
  since `n` is cast first).
* The limit is stated with value `2` if `D = 1` and `0` if `D > 1` (hypothesis `1 ≤ D`, where
  the text has `D ≥ 1`); for `p = 2` the text does not assert the theorem, so `p ≠ 2`.
-/

end ReaderB
