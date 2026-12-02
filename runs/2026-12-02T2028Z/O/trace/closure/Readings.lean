import Mathlib
/-! Readings of family trace (readers A, B, C, run 2026-12-02T2028Z), concatenated verbatim without their import lines. -/

-- ===== reader A: runs/2026-12-02T2028Z/O/trace/A/reading.lean

/-!
# Blind reading A of O119: quantitative trace-reconstruction lower bounds

Definitions written from `trace.tex`: the deletion channel on binary words, randomized
estimators from `m` independent complete traces, the sample complexity `T q s n` (valued in
`ℕ∞`, with `⊤` the intended value `+∞`), and the total-variation distance of trace laws as a
sum over all finite binary words. The claims are stated as `sorry` theorems.
-/

open scoped ENNReal BigOperators
open Filter Topology

namespace ReaderA

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The word formed by the bits of `x` at the surviving positions `S`, concatenated in their
original order. -/
def survivors {n : ℕ} (x : Word n) (S : Finset (Fin n)) : List Bool :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map x

/-- The trace law `𝒟_q(x)` as a probability mass function on all finite binary words: each bit
survives independently with probability `1 - q` (is deleted with probability `q`); the complete
trace is the list of surviving bits. The number of deleted bits is the cardinality of the
complement `Sᶜ` (no natural-number subtraction). -/
noncomputable def traceLaw (q : ℝ) {n : ℕ} (x : Word n) (w : List Bool) : ℝ :=
  ∑ S : Finset (Fin n),
    if survivors x S = w then (1 - q) ^ S.card * q ^ Sᶜ.card else 0

/-- Total variation `TV(P,Q) = (1/2) ∑_w |P(w) - Q(w)|`, the sum over all finite binary words.
For trace laws the summand vanishes outside words of length at most `n`, so the series is a
finite sum and `tsum` is not a junk value. -/
noncomputable def TV (P Q : List Bool → ℝ) : ℝ :=
  2⁻¹ * ∑' w : List Bool, |P w - Q w|

/-- A randomized, computationally unrestricted estimator for words of length `n` from `m`
complete traces: any map from the `m`-tuple of observed traces to a probability distribution
on the output word (its internal randomness, independent of the traces). It may depend on
`n` and `q` because it is chosen after them. -/
abbrev Estimator (n m : ℕ) := (Fin m → List Bool) → PMF (Word n)

/-- Probability that the estimator outputs `x` when fed `m` independent complete traces of `x`:
`∑_{w_1,…,w_m} ∏_j 𝒟_q(x)(w_j) · E(w)(x)`, computed in `ℝ≥0∞`. -/
noncomputable def successProb (q : ℝ) {n m : ℕ} (E : Estimator n m) (x : Word n) : ℝ≥0∞ :=
  ∑' ws : Fin m → List Bool, (∏ j, ENNReal.ofReal (traceLaw q x (ws j))) * E ws x

/-- Some estimator with `m` traces recovers every `x ∈ {0,1}^n` with probability at least `s`. -/
def Recovers (q s : ℝ) (n m : ℕ) : Prop :=
  ∃ E : Estimator n m, ∀ x : Word n, ENNReal.ofReal s ≤ successProb q E x

/-- `T_{q,s}(n)`: the least `m` with `Recovers q s n m`, and `⊤ = +∞` if there is none
(the infimum over the empty set in `ℕ∞` is exactly the intended `+∞`). -/
noncomputable def T (q s : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : Recovers q s n m), (m : ℕ∞)

/-- Theorem 1.1. Along every sequence of instances `(n_k, q_k)` with `n_k → ∞`,
`q_k ∈ (0,1)` and `q_k^3 log n_k → ∞`, eventually `T_{q_k,s}(n_k) ≥ n_k^{c log(q_k^3 log n_k)}`. -/
theorem reading_thm_1_1 (s c : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1 / (4 * Real.log 2))
    (n : ℕ → ℕ) (q : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hq : ∀ k, q k ∈ Set.Ioo (0 : ℝ) 1)
    (hql : Tendsto (fun k => q k ^ 3 * Real.log (n k)) atTop atTop) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal ((n k : ℝ) ^ (c * Real.log (q k ^ 3 * Real.log (n k))))
        ≤ ((T (q k) s (n k) : ℕ∞) : ℝ≥0∞) := by
  sorry

/-- Theorem 1.1, "In particular": for fixed `q ∈ (0,1)` and `s ∈ (0,1]`,
`T_{q,s}(n) = n^{Ω(log log n)}`, written as: there are a constant `C > 0` and a threshold
`N ≥ 3` (so that `log log n > 0`) with `T_{q,s}(n) ≥ n^{C log log n}` for all `n ≥ N`. -/
theorem reading_thm_1_1_in_particular (q s : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ENNReal.ofReal ((n : ℝ) ^ (C * Real.log (Real.log n))) ≤ ((T q s n : ℕ∞) : ℝ≥0∞) := by
  sorry

/-- The minimum over pairs `x ≠ y` of words of length `n` of `TV(𝒟_q(x), 𝒟_q(y))`, as an
infimum over the finite type of such pairs. For `n ≥ 1` the type is nonempty and finite, and the
values are nonnegative, so this is the genuine minimum; for `n = 0` it is the junk value `0`,
which does not affect a limit as `n → ∞`. -/
noncomputable def minTV (q : ℝ) (n : ℕ) : ℝ :=
  ⨅ p : {p : Word n × Word n // p.1 ≠ p.2}, TV (traceLaw q p.1.1) (traceLaw q p.1.2)

/-- Theorem 1.2: `lim_{n→∞} n^A min_{x≠y} TV(𝒟_q(x), 𝒟_q(y)) = 0` for every `A > 0`. -/
theorem reading_thm_1_2 (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (A : ℝ) (hA : 0 < A) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ A * minTV q n) atTop (𝓝 0) := by
  sorry

/-- Theorem 1.2's last sentence, `T_{q,s}(n) / n^A → ∞`, written without division:
for every bound `M`, eventually `M · n^A ≤ T_{q,s}(n)`. Here `q ∈ (0,1)`, `s ∈ (0,1]`, `A > 0`
are fixed. -/
theorem reading_thm_1_2_last (q s : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (A : ℝ) (hA : 0 < A) :
    ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (M * (n : ℝ) ^ A) ≤ ((T q s n : ℕ∞) : ℝ≥0∞) := by
  sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Channel. `traceLaw q x w` sums, over the set `S` of surviving positions, the weight
   `(1-q)^|S| q^|Sᶜ|` of the subsets whose surviving bits (in original order, via
   `List.finRange` filtered) spell `w`. The deleted count is `Sᶜ.card`, not `n - |S|`, to avoid
   natural subtraction. A complete trace is a `List Bool` (length and bits, no positions).

2. Estimator and success probability. A randomized estimator with unrestricted computation is
   a map from the `m`-tuple of traces to a `PMF` on `{0,1}^n`; any external random seed
   independent of the traces induces such a kernel, and since the output space is finite no
   measurability is lost. It is chosen after `n` and `q` ("given n, q"), so it may depend on
   them. Success probability is computed in `ℝ≥0∞` as a `tsum` over all `m`-tuples of words
   (independence of the `m` traces is the product of trace laws); `ℝ≥0∞` sums have no
   summability junk. "With probability at least s" is `ENNReal.ofReal s ≤ successProb`.

3. `T q s n : ℕ∞` is the infimum of `m` over `{m | Recovers q s n m}`; an empty set gives
   `⊤`, which is exactly the paper's `+∞`, not a junk value. Comparisons with real bounds are
   made after the coercion `ℕ∞ → ℝ≥0∞`, where `⊤` dominates every real bound, as `+∞` should.

4. "Along every sequence of instances (n,q) with n → ∞, q ∈ (0,1), q^3 log n → ∞, the bound
   holds eventually": universally quantified sequences `n : ℕ → ℕ`, `q : ℕ → ℝ` with
   `Tendsto n atTop atTop`, `q k ∈ (0,1)`, `Tendsto (q^3 log n) atTop atTop`, and the
   conclusion `∀ᶠ k in atTop`. `s` and `c` are fixed before the sequence. `Real.log` of the
   non-positive numbers `q^3 log n` can only occur at finitely many `k` (the argument tends to
   infinity), so it is excluded by "eventually"; `log 0` for `n k = 0` likewise.
   `(n:ℝ)^(...)` is `Real.rpow` with nonnegative base.

5. "n^{Ω(log log n)}" for fixed `q` and `s`: there exist `C > 0` and `N` such that for all
   `n ≥ N`, `T ≥ n^{C log log n}`. I require `N ≥ 3` so that `log log n > 0` on the range.

6. TV is the `tsum` over all finite binary words of `|P w - Q w|`, times one half. For trace
   laws the summand is zero for words longer than `n`, so the series is summable (finite
   support) and the `tsum` is the genuine sum. `TV` is stated for arbitrary real functions on
   words; it is only applied to trace laws.

7. Theorem 1.2: the minimum over `x ≠ y` is an `iInf` over the subtype of pairs with `p.1 ≠ p.2`.
   For `n ≥ 1` this is a finite nonempty set of nonnegative reals, so `iInf` is the minimum; for
   `n = 0` the set is empty and the junk value `0` is irrelevant to the limit. Each fixed
   `A > 0` is a separate instance (stated with `∀ A > 0` as hypotheses).

8. Theorem 1.2's last sentence is not in my excerpt (the excerpt stops at the display); I
   followed the brief: `T_{q,s}(n)/n^A → ∞`, which I take for fixed `q ∈ (0,1)`, fixed
   `s ∈ (0,1]` and every `A > 0`. Written as `∀ M, eventually M n^A ≤ T` to avoid division
   (and `x/0` at `n = 0`).

9. `T_q(n) = T_{q,2/3}(n)` is not used by the stated claims and is not defined.
-/

-- ===== reader B: runs/2026-12-02T2028Z/O/trace/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T2028Z/O/trace/C/reading.lean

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
