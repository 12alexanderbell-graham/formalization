import Mathlib

open scoped ENNReal Topology
open Filter

namespace ReaderB

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) : Type := Fin n → Bool

/-- The survivors of `x` when exactly the positions in `S` are retained, concatenated in order. -/
def survivors {n : ℕ} (x : Word n) (S : Finset (Fin n)) : List Bool :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map x

/-- The law `𝒟_q(x)` of a complete trace, as a mass function on finite binary words (lists of bits).
Each position is retained independently with probability `1 - q` and deleted with probability `q`.
The mass of `w` is the sum, over retained sets `S`, of the probability of `S` times the indicator
that the survivors spell `w`. Values are in `ℝ≥0∞` (so no summability side conditions). -/
noncomputable def traceMass (q : ℝ) {n : ℕ} (x : Word n) (w : List Bool) : ℝ≥0∞ :=
  ∑ S : Finset (Fin n),
    (∏ i : Fin n, if i ∈ S then ENNReal.ofReal (1 - q) else ENNReal.ofReal q) *
      (if survivors x S = w then 1 else 0)

/-- A randomized, computationally unrestricted estimator for words of length `n` from `m` complete
traces: for every tuple of traces a probability mass function on `{0,1}^n` (the output law;
internal randomness is integrated out). It may depend on `n`, `q` (through the choice of the
estimator in `Feasible`) and `m`. -/
structure Estimator (n m : ℕ) where
  out : (Fin m → List Bool) → Word n → ℝ≥0∞
  sum_one : ∀ T, ∑ y : Word n, out T y = 1

/-- Probability that the estimator returns the true word `x` when given `m` independent complete
traces from `𝒟_q(x)`: a sum over all (countably many) tuples of traces, of the product mass
times the probability of answering `x`. -/
noncomputable def successProb (q : ℝ) {n m : ℕ} (est : Estimator n m) (x : Word n) : ℝ≥0∞ :=
  ∑' T : Fin m → List Bool, (∏ i : Fin m, traceMass q x (T i)) * est.out T x

/-- `m` samples suffice for success probability at least `s` on every word. -/
def Feasible (n : ℕ) (q s : ℝ) (m : ℕ) : Prop :=
  ∃ est : Estimator n m, ∀ x : Word n, ENNReal.ofReal s ≤ successProb q est x

/-- `T_{q,s}(n)`, the least `m` for which an estimator succeeds, and `+∞` if none does; it takes
values in `ℕ∞ = WithTop ℕ`. The infimum over the empty family is `⊤` in `ℕ∞`, which is exactly
the text's convention (no junk value here). -/
noncomputable def T (q s : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : Feasible n q s m), (m : ℕ∞)

/-- Total variation distance of two trace laws: half the sum over all finite binary words of the
absolute difference of masses. Masses are at most `1` (they sum to `1`), so the real `tsum` is of a
summable family. -/
noncomputable def TV (P Q : List Bool → ℝ≥0∞) : ℝ :=
  (1 / 2) * ∑' w : List Bool, |(P w).toReal - (Q w).toReal|

/-- `min` over pairs `x ≠ y` of `{0,1}^n` of `TV(𝒟_q(x), 𝒟_q(y))`, as an infimum over the finite
index type of such pairs (for `n ≥ 1` this is a genuine minimum of a nonempty finite set; for
`n = 0` there are no pairs and the value `0` is junk, irrelevant for `n → ∞`). -/
noncomputable def minTV (q : ℝ) (n : ℕ) : ℝ :=
  ⨅ p : {p : Word n × Word n // p.1 ≠ p.2}, TV (traceMass q p.1.1) (traceMass q p.1.2)

/-- Theorem 1.1, along every sequence of instances `(n k, q k)`: `n k → ∞`, `q k ∈ (0,1)`,
`(q k)^3 log (n k) → ∞`; the bound `n^{c log (q³ log n)} ≤ T_{q,s}(n)` holds for all large `k`. -/
theorem readingMainBound (s c : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hc0 : 0 < c)
    (hc : c < 1 / (4 * Real.log 2))
    (n : ℕ → ℕ) (q : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hq : ∀ k, 0 < q k ∧ q k < 1)
    (hqn : Tendsto (fun k => (q k) ^ 3 * Real.log (n k)) atTop atTop) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal ((n k : ℝ) ^ (c * Real.log ((q k) ^ 3 * Real.log (n k)))) ≤
        ((T (q k) s (n k) : ℕ∞) : ℝ≥0∞) := by
  sorry

/-- Theorem 1.1, "in particular": for every fixed `q ∈ (0,1)`, `s ∈ (0,1]`, the sample number is
`n^{Ω(log log n)}`: there are a constant `c > 0` and a threshold `N ≥ 3` such that for all `n ≥ N`,
`T_{q,s}(n) ≥ n^{c log log n}`. -/
theorem readingInParticular (q s : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ (c * Real.log (Real.log n))) ≤ ((T q s n : ℕ∞) : ℝ≥0∞) := by
  sorry

/-- Theorem 1.2: for fixed `q ∈ (0,1)` and every `A > 0`,
`n^A · min_{x ≠ y} TV(𝒟_q(x), 𝒟_q(y)) → 0`. -/
theorem readingMinTV (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ A * minTV q n) atTop (𝓝 0) := by
  sorry

/-- Theorem 1.2, last sentence: `T_{q,s}(n) / n^A → ∞`. The excerpt is cut before this sentence, so
the quantifiers are my reading: for every fixed `q ∈ (0,1)`, `s ∈ (0,1]` and `A > 0`. The limit
is in `ℝ≥0∞` (division by `ofReal (n^A)`, which is `≥ 1` for `n ≥ 1`), with limit `⊤`. -/
theorem readingTOverPoly (q s : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n : ℕ => ((T q s n : ℕ∞) : ℝ≥0∞) / ENNReal.ofReal ((n : ℝ) ^ A)) atTop (𝓝 ⊤) := by
  sorry

/-
AMBIGUITIES AND CHOICES

* Words: `Fin n → Bool`. Traces: `List Bool` (length and bits observed, positions not).
* Channel law: explicit mass function over retained subsets `S`; `ℝ≥0∞` masses with `ofReal q`,
  `ofReal (1 - q)` (for `q ∈ (0,1)` these are honest, no truncation junk). Extra: for `q` outside
  `(0,1)` it is meaningless, but all theorems assume `q ∈ (0,1)`.
* Randomized estimator: a kernel `traces ↦ pmf on {0,1}^n` (equivalent to an internal-coin
  algorithm since computation is unrestricted). Dependence on `q`, `n`, `m` is by choosing the
  estimator inside `Feasible n q s m`. The traces are independent: the tuple law is the product.
* Success probability is a sum over all tuples of traces (an `ℝ≥0∞` `tsum`, no summability junk);
  "at least `s`" is `ofReal s ≤ successProb` for every `x` (worst case).
* `T_{q,s}(n)`: type `ℕ∞`; "least m" written as an infimum, `⊤` if empty. (Feasibility is monotone
  in `m`, so the infimum is the least feasible `m`.) Coerced to `ℝ≥0∞` through `ENat.toENNReal`.
* TV: `(1/2) ∑' w |P w - Q w|` in `ℝ`, via `toReal` of masses (all finite, `≤ 1`; the sum is
  summable, so the real `tsum` is not junk).
* "Along every sequence of instances": universally quantified sequences `n : ℕ → ℕ`,
  `q : ℕ → ℝ` with the three hypotheses; conclusion `∀ᶠ k`. The exponent
  `c log (q³ log n)`, `Real.log` and `rpow` are applied to positive arguments eventually
  (`q³ log n → ∞`, `n → ∞`); for finitely many early `k` they may be junk, but "eventually"
  discards those. Base `(n k : ℝ) ≥ 0`, so `rpow` is the honest power.
* "In particular" `n^{Ω(log log n)}`: explicit `c > 0`, `N ≥ 3` (so `log log n > 0`).
* `minTV` as above; `⨅` over a finite nonempty index (n ≥ 1) in `ℝ`, bounded below by `0`.
* Theorem 1.2's last sentence is not in the excerpt (it stops after the display); I guessed it
  as `T_{q,s}(n)/n^A → ∞` for every `s ∈ (0,1]`, `A > 0`, `q ∈ (0,1)` fixed.
* No `Nat.card`, `sSup/sInf` of empty/unbounded sets, ℕ-subtraction or `x/0` are used in a
  load-bearing way (the only division is by `ofReal (n^A)`, nonzero for `n ≥ 1`).
-/

end ReaderB
