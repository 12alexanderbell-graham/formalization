import Mathlib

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
