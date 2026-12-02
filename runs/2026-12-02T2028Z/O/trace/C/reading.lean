import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

/-!
Reading of the quantitative trace-reconstruction paper (one excerpt). Definitions are written from
the text; each claim is a theorem whose proof is `sorry`.
-/

/-- The complete trace of the subset `S` of kept positions: the bits of `x` at the kept
positions, in their original order. -/
def keptWord {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : List Bool :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map x

/-- `𝒟_q(x)(w)`: the probability that the complete trace of `x ∈ {0,1}^n` equals the binary word
`w`. Each bit is deleted independently with probability `q`; the sum runs over the sets `S` of
surviving positions producing `w`, with weight `(1 - q)^{|S|} q^{n - |S|}` (the complement is
written as `univ \ S` to avoid natural-number subtraction). -/
noncomputable def deletionLaw (q : ℝ) (n : ℕ) (x : Fin n → Bool) (w : List Bool) : ℝ :=
  ∑ S ∈ Finset.filter (fun S : Finset (Fin n) => keptWord x S = w) Finset.univ,
    (1 - q) ^ S.card * q ^ (Finset.univ \ S).card

/-- The law `𝒟_q(x)` as a function on finite binary words, valued in `ℝ≥0∞` (no summability
issues: the values are nonnegative and the sums below are in `ℝ≥0∞`). -/
noncomputable def traceLaw (q : ℝ) (n : ℕ) (x : Fin n → Bool) (w : List Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (deletionLaw q n x w)

/-- The success probability of a randomized estimator `K` (a map from `m`-tuples of complete traces
to distributions on `{0,1}^n`) on the input `x`: the probability over `m` independent complete
traces and the estimator's internal randomness that the output is `x`. -/
noncomputable def successProb (q : ℝ) (n m : ℕ)
    (K : (Fin m → List Bool) → PMF (Fin n → Bool)) (x : Fin n → Bool) : ℝ≥0∞ :=
  ∑' t : Fin m → List Bool, (∏ i, traceLaw q n x (t i)) * K t x

/-- There is a randomized estimator, given `n, q` and `m` complete traces, that recovers every
`x ∈ {0,1}^n` with probability at least `s`. -/
def IsSufficientSample (q s : ℝ) (n m : ℕ) : Prop :=
  ∃ K : (Fin m → List Bool) → PMF (Fin n → Bool),
    ∀ x : Fin n → Bool, ENNReal.ofReal s ≤ successProb q n m K x

/-- `T_{q,s}(n)`: the least `m` for which a sufficient estimator exists, and `⊤` if none exists
(the value in `ℕ∞`; the infimum over an empty set is `⊤`, which is the intended value). -/
noncomputable def sampleComplexity (q s : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsSufficientSample q s n m), (m : ℕ∞)

/-- Total variation distance of two laws on finite binary words, `½ ∑_w |P(w) - Q(w)|`; the
absolute value is written `(P w - Q w) + (Q w - P w)` with truncated subtraction in `ℝ≥0∞`. -/
noncomputable def tvDist (P Q : List Bool → ℝ≥0∞) : ℝ≥0∞ :=
  2⁻¹ * ∑' w : List Bool, ((P w - Q w) + (Q w - P w))

/-- The minimum over pairs `x ≠ y` of `TV(𝒟_q(x), 𝒟_q(y))`, as an infimum in `ℝ≥0∞`. -/
noncomputable def minPairTV (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (x : Fin n → Bool) (y : Fin n → Bool) (_ : x ≠ y),
    tvDist (traceLaw q n x) (traceLaw q n y)

/-- Theorem 1.1 (quantitative sample lower bound). Fix `s ∈ (0, 1]` and `0 < c < 1/(4 log 2)`.
Along every sequence of instances `(n_k, q_k)` with `n_k → ∞`, `q_k ∈ (0, 1)`, and
`q_k³ log n_k → ∞`, the bound `T_{q,s}(n) ≥ n^{c log(q³ log n)}` holds eventually. -/
theorem reading_trace_thm11_main (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / (4 * Real.log 2)) :
    ∀ (N : ℕ → ℕ) (Q : ℕ → ℝ), Tendsto N atTop atTop →
      (∀ k, Q k ∈ Set.Ioo (0 : ℝ) 1) →
      Tendsto (fun k => Q k ^ 3 * Real.log (N k : ℝ)) atTop atTop →
      ∀ᶠ k in atTop,
        ENNReal.ofReal ((N k : ℝ) ^ (c * Real.log (Q k ^ 3 * Real.log (N k : ℝ))))
          ≤ ENat.toENNReal (sampleComplexity (Q k) s (N k)) := by
  sorry

/-- Theorem 1.1, the "In particular" sentence: for each fixed `q ∈ (0, 1)` and fixed `s ∈ (0, 1]`,
there are a constant `c > 0` and a threshold `N₀` such that `T_{q,s}(n) ≥ n^{c log log n}` for all
`n ≥ N₀`. -/
theorem reading_trace_thm11_in_particular (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ (c * Real.log (Real.log (n : ℝ))))
        ≤ ENat.toENNReal (sampleComplexity q s n) := by
  sorry

/-- Theorem 1.2 (superpolynomial one-trace indistinguishability): for every fixed `q ∈ (0, 1)` and
every `A > 0`, `n^A · min_{x ≠ y} TV(𝒟_q(x), 𝒟_q(y)) → 0`. -/
theorem reading_trace_thm12_limit (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ A * minPairTV q n) atTop (𝓝 0) := by
  sorry

/-
Ambiguities and choices (comment only):

* Words: a binary word of length `n` is `Fin n → Bool`; a binary word of any length, and a complete
  trace, is `List Bool` (countable, as the text's "countable set of finite binary words").
* Channel: `𝒟_q(x)` is given by the sum over surviving position sets `S`, of weight
  `(1-q)^{|S|} q^{n-|S|}` (written with `(univ \ S).card`), summed over the sets `S` whose kept
  bits form the word `w`. `keptWord` lists the bits of `x` at the positions in `S`, in order.
  The law is a function `List Bool → ℝ` (finite sums), made `ℝ≥0∞`-valued with `ENNReal.ofReal`;
  the values are probabilities for `q ∈ (0,1)`. The `retention` `p = 1 - q` is written as `1 - q`.
* Estimator: a randomized estimator given `n, q` and `m` is a map `K` from `m`-tuples of complete
  traces to a probability mass function on `{0,1}^n` (`PMF`); its internal randomness is the PMF.
  Computational power is unrestricted (no computability condition). Success on `x` is the
  probability over the `m` i.i.d. traces (product of trace laws) and the estimator's randomness:
  `∑' t, (∏ i, 𝒟_q(x)(t i)) · K t x`, a `tsum` in `ℝ≥0∞` (no summability junk). "Recovers every
  `x` with probability at least `s`" is read as: for each `x`, the success probability is `≥ s`
  (not a joint or average success).
* `T_{q,s}(n)`: `⨅ m (_ : sufficient), (m : ℕ∞)`, the least such `m` as a value in `ℕ∞`; `⊤`
  when no `m` is sufficient. The infimum over an empty set is `⊤` in `ℕ∞`, which is intended.
* "Along every sequence of instances": a sequence `k ↦ (N k, Q k)` with `N k → ∞` (in `ℕ`),
  `Q k ∈ (0,1)`, `Q k³ log N k → ∞`. The bound holds for `k` large ("eventually"). The
  logarithm of a nonpositive argument is a junk value (`Real.log` of nonpositive is defined but
  not meaningful here); the eventual statement only concerns the range where `Q k³ log N k` is
  large, so the junk region is excluded from the claim.
* `n^{c log(q³ log n)}` is `(n : ℝ) ^ (c * Real.log (q^3 * Real.log n))` (real `rpow`, positive
  base `n ≥ 1` in the relevant range); compared in `ℝ≥0∞` after `ENNReal.ofReal`, with the
  left side `T` as `ENat.toENNReal` (so `⊤` is above every real bound, as intended).
* "In particular": `n^{Ω(log log n)}` is written as: there exist `c > 0` and `N₀` with
  `n^{c log log n} ≤ T_{q,s}(n)` for every `n ≥ N₀`, for fixed `q ∈ (0,1)`, `s ∈ (0,1]`.
* Interval `0 < c < 1/(4 log 2)` is written `1 / (4 * Real.log 2)`.
* Theorem 1.2 limit: `minPairTV q n` is the infimum over pairs `x ≠ y` in `(Fin n → Bool)`,
  a finite nonempty set for `n ≥ 1` (for `n = 0` there are no pairs and the infimum is `⊤`;
  this does not affect the limit). `TV` is `½ ∑_w |P(w) - Q(w)|` over all finite binary words
  (`List Bool`). `n^A` is `ℝ≥0∞`-valued rpow (`A > 0`), and the limit is `0` in `ℝ≥0∞`.
* Theorem 1.2 last sentence (`T_{q,s}(n)/n^A → ∞`): NOT stated. It is absent from the excerpt
  of `trace.tex` provided to this reader (the excerpt ends with the minimum-TV display).
* Mixed `ℕ`/`ℝ` casts are explicit. No `ℕ` subtraction appears (`(univ \ S).card`, `(n : ℝ) - 7`
  does not occur here). `x / 0`: the only division is `1 / (4 * log 2)`, with a nonzero
  denominator. `sSup`/`sInf` appear only as infima in `ℝ≥0∞` or `ℕ∞` with the intended empty
  value `⊤`. Bochner integrals are not used (all sums are `tsum`s in `ℝ≥0∞`, or finite sums).
-/

end ReaderC
