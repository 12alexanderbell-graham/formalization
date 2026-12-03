import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

noncomputable section

/-! Reader C, family `threestate` (target O152): threestate.tex, the exact reconstruction
threshold for the three-state symmetric channel on the regular b-ary tree and on the
Galton-Watson tree with Poisson offspring. Both models share the observation, the posterior
and the advantage; only the offspring weight differs. -/

/-! ## The channel -/

/-- The channel K_λ on the spin set {1,2,3}, encoded as Fin 3 (index 0, 1, 2 for spin 1, 2, 3).
Entries: diagonal (1 + 2λ)/3, off-diagonal (1 − λ)/3. Nonnegative and rows summing to one for
−1/2 ≤ λ ≤ 1: the diagonal is nonnegative iff λ ≥ −1/2, the off-diagonal iff λ ≤ 1, and each
row has one diagonal and two off-diagonal entries, summing to (1 + 2λ + 2 − 2λ)/3 = 1. -/
def Kchan (lam : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

/-! ## Ordered labelled trees up to depth ℓ

Vertices are finite words over ℕ (the child index at each step: the j-th child is j).
The ordered observation O_ℓ is modelled: the observed tree with its sibling order, and the
spins at depth exactly ℓ. Lemma fnd:ordered (the ordered and unlabelled observations give the
same advantage) is cited in the comments, not stated here.

A labelled tree of depth at most ℓ is a finite set of pairs (word, spin) with one spin per
word, and with spins on all of its vertices. The probability of a labelled tree is the
joint probability of the truncated tree and all its spins: the root spin is uniform, each
non-root spin is drawn through K from its parent's spin, and each vertex at depth below ℓ
has its offspring count weighted by the offspring law.
-/

/-- A finite labelled ordered tree of depth at most ℓ: nonempty, the root is labelled; one
spin per vertex; parents present; depth at most ℓ; children of each vertex are consecutively
indexed 0, 1, …, k − 1 (ordered children). -/
def IsLabelled (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) : Prop :=
  (∃ s : Fin 3, ([], s) ∈ T) ∧
  (∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ T, p.1.length ≤ ℓ) ∧
  (∀ p ∈ T, p.1 ≠ [] → ∃ t : Fin 3, (p.1.dropLast, t) ∈ T) ∧
  (∀ v ∈ T.image Prod.fst, ∀ i j : ℕ, v ++ [j] ∈ T.image Prod.fst → i < j →
    v ++ [i] ∈ T.image Prod.fst)

/-- Number of children of the vertex v in the labelled tree T. -/
def kids (T : Finset (List ℕ × Fin 3)) (v : List ℕ) : ℕ :=
  ((T.image Prod.fst).filter fun u => u ≠ [] ∧ u.dropLast = v).card

/-- Probability of the labelled tree T (joint probability of the truncated ordered tree and
all its spins), for an offspring weight `off` (the probability of k children at a vertex of
depth below ℓ) and channel parameter lam:
(1/3) · ∏_{v of depth < ℓ} off(k_v) · ∏_{non-root v} K(parent spin, spin of v).
The parent spin factor is written as a sum over the labelled vertex that is the parent; it has
exactly one nonzero term for a labelled tree. -/
def weight (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) (T : Finset (List ℕ × Fin 3)) : ℝ :=
  (1 / 3 : ℝ) *
    (∏ p ∈ T.filter (fun p => p.1.length < ℓ), off (kids T p.1)) *
    (∏ p ∈ T.filter (fun p => p.1 ≠ []),
        ∑ q ∈ T, if q.1 = p.1.dropLast then Kchan lam q.2 p.2 else 0)

/-- The observation O_ℓ: the shape of the tree through depth ℓ together with the spins at
depth exactly ℓ (no interior spins, no root spin). -/
def obs (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) : Finset (List ℕ) × Finset (List ℕ × Fin 3) :=
  (T.image Prod.fst, T.filter fun p => p.1.length = ℓ)

/-- Posterior P(σ_ρ = s | O_ℓ) at the observation of T. Computed as the ratio of the
probability of {root spin s and observation} over the probability of the observation, both
summed over labelled trees with the same observation (ENNReal tsums). When the observation
has probability zero the posterior is uniform (1/3), a choice that affects nothing, since
such atoms carry no probability in the advantage. The denominators are at most one (they are
probabilities of disjoint events of total mass one), so toReal is applied to finite values. -/
def post (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) (T : Finset (List ℕ × Fin 3)) (s : Fin 3) : ℝ :=
  if (∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T},
        ENNReal.ofReal (weight ℓ off lam T'.1)) = 0 then 1 / 3 else
    ((∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T ∧ (([] : List ℕ), s) ∈ T'.1},
        ENNReal.ofReal (weight ℓ off lam T'.1)) /
      (∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T},
        ENNReal.ofReal (weight ℓ off lam T'.1))).toReal

/-- The advantage a_ℓ: the expectation, over the tree and all spins together (no conditioning
on survival, so extinct trees count), of the total variation distance between the posterior
and the uniform law. Half the ℓ¹ distance is the convention. The sum is over all labelled
trees of depth at most ℓ, a countable set; it is an ENNReal tsum, so no summability is
assumed, and it is a real number in [0, 1] by the model. -/
def advantage (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  ∑' T : {T : Finset (List ℕ × Fin 3) // IsLabelled ℓ T},
    ENNReal.ofReal (weight ℓ off lam T.1) *
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ s : Fin 3, |post ℓ off lam T.1 s - 1 / 3|)

/-- Regular model: b-ary tree, offspring count exactly b, so the weight is the indicator of
k = b. The branching parameter is d = b. -/
def advRegular (b : ℕ) (lam : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  advantage ℓ (fun k => if k = b then (1 : ℝ) else 0) lam

/-- Poisson model: Galton-Watson tree with independent Pois(d) offspring counts, d real and
greater than one. The weight is the Poisson mass exp(−d) d^k / k!. -/
def advPoisson (d : ℝ) (lam : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  advantage ℓ (fun k => Real.exp (-d) * d ^ k / (k.factorial : ℝ)) lam

/-! ## Reconstruction and non-reconstruction -/

/-- Reconstruction: the advantage converges to a positive real limit. -/
def Recon (a : ℕ → ℝ≥0∞) : Prop :=
  ∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 (ENNReal.ofReal L))

/-- Non-reconstruction: the advantage converges to zero. -/
def NonRecon (a : ℕ → ℝ≥0∞) : Prop :=
  Tendsto a atTop (𝓝 0)

/-! ## Claims (threestate.tex) -/

/-- The printed existence of the limit and Proposition fnd:limit (monotonicity), regular
model, for every integer b ≥ 2 and every admissible λ. -/
theorem regular_limit_exists (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ∃ L : ℝ≥0∞, Tendsto (advRegular b lam) atTop (𝓝 L) ∧ Antitone (advRegular b lam) := by
  sorry

/-- The printed existence of the limit and Proposition fnd:limit, Poisson model, for every
real d > 1 and every admissible λ. -/
theorem poisson_limit_exists (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ∃ L : ℝ≥0∞, Tendsto (advPoisson d lam) atTop (𝓝 L) ∧ Antitone (advPoisson d lam) := by
  sorry

/-- Theorem thm:threshold, regular model: for every integer b ≥ 2 and admissible λ,
reconstruction when b λ² > 1, non-reconstruction when b λ² ≤ 1 (equality included), and the
iff as printed. -/
theorem regular_threshold (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    (1 < (b : ℝ) * lam ^ 2 → Recon (advRegular b lam)) ∧
    ((b : ℝ) * lam ^ 2 ≤ 1 → NonRecon (advRegular b lam)) ∧
    (Recon (advRegular b lam) ↔ 1 < (b : ℝ) * lam ^ 2) := by
  sorry

/-- Theorem thm:threshold, Poisson model: for every real d > 1 and admissible λ,
reconstruction when d λ² > 1, non-reconstruction when d λ² ≤ 1 (equality included), and the
iff as printed. -/
theorem poisson_threshold (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    (1 < d * lam ^ 2 → Recon (advPoisson d lam)) ∧
    (d * lam ^ 2 ≤ 1 → NonRecon (advPoisson d lam)) ∧
    (Recon (advPoisson d lam) ↔ 1 < d * lam ^ 2) := by
  sorry

/-- The sentence after thm:threshold, regular model: for −1/2 ≤ λ < 0, reconstruction exactly
when d > 4 and λ < −d^{−1/2}, with d = b. In particular λ = −1/2 at branching parameter four
is non-reconstructible. The power d^{−1/2} is a real power of a positive base. -/
theorem regular_negative_side (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam < 0) :
    Recon (advRegular b lam) ↔
      (4 < (b : ℝ) ∧ lam < -((b : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  sorry

theorem regular_four_nonrecon :
    NonRecon (advRegular 4 (-1 / 2)) := by
  sorry

/-- The sentence after thm:threshold, Poisson model: for −1/2 ≤ λ < 0 and real d > 1,
reconstruction exactly when d > 4 and λ < −d^{−1/2}. -/
theorem poisson_negative_side (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam < 0) :
    Recon (advPoisson d lam) ↔ (4 < d ∧ lam < -(d ^ (-(1 / 2 : ℝ)))) := by
  sorry

theorem poisson_four_nonrecon :
    NonRecon (advPoisson 4 (-1 / 2)) := by
  sorry

/-! ## Comment block: ambiguities and choices

Spins and channel.
1. Spin set {1,2,3} is Fin 3 (index 0, 1, 2 for spins 1, 2, 3).
2. K_λ (Kchan) for −1/2 ≤ λ ≤ 1: diagonal (1 + 2λ)/3 ≥ 0 iff λ ≥ −1/2; off-diagonal (1 − λ)/3
   ≥ 0 iff λ ≤ 1; row sums (1 + 2λ)/3 + 2(1 − λ)/3 = 1. Each claim carries the λ hypothesis.
3. The hypothesis −1/2 ≤ λ ≤ 1 is an explicit hypothesis of every claim.

Trees.
4. Regular model: b integer ≥ 2, offspring count exactly b, so d = b; the offspring weight is
   the indicator of k = b (the tree is deterministic, only spins are random).
5. Poisson model: real d > 1, offspring i.i.d. Pois(d) with mass exp(−d) d^k / k!. The
   extinction is not removed (all probabilities are unconditional).
6. Vertices are finite words over ℕ (the child index at each step); the j-th child of a vertex
   is the word extended by j. Ordered children are consecutive from 0, which is the
   construction of fnd lines 21-31 (ordered children, offspring drawn at each vertex and then
   the spins of children through K).
7. The labelled finite tree is a Finset of (word, spin) pairs, one spin per vertex, with IsLabelled
   for validity. The weight of a labelled tree is the probability of the truncated ordered tree
   together with all its spins: root uniform (1/3), offspring weight for each vertex of depth
   below ℓ, and K for each non-root spin. The probability of extinction and deeper vertices is not
   needed: vertices at depth ℓ contribute no offspring factor.
8. Summability. advantage is an ENNReal tsum over the countable set of labelled trees, so no
   summability is assumed. Products in weight are finite products over finite trees.

Observation and posterior.
9. The model is the ORDERED observation O_ℓ (observed tree with sibling order, spins at depth ℓ
   only, no interior and no root spin). Lemma fnd:ordered says the ordered and the unlabelled
   depth observations give the same advantage; that lemma is cited, not stated.
10. The posterior is the ratio of two ENNReal tsums over labelled trees with the same
    observation (obs equality), for root spin s and for all root spins. When the observation
    has probability zero (denominator zero), the posterior is the uniform 1/3, a convention that
    affects nothing since the expectation weights such atoms by zero.
11. The denominators are probabilities of disjoint events of total mass one, so they are finite;
    toReal is applied only to finite values (fact of the model, not restated).
12. The total variation convention is half the ℓ¹ distance (fnd lines 152-161).

Advantage and limits.
13. a_ℓ is an expectation over tree and spins together, without conditioning on survival, so
    extinct trees count: a sum over all labelled trees of depth at most ℓ, with weight and TV.
14. Reconstruction: Recon a means there is a real L > 0 with a → ofReal L in ENNReal, a limit
    that is positive and finite. Non-reconstruction: a → 0. Both are Tendsto (never limUnder or
    lim). The printed "the limit exists" is stated as a separate theorem, with the
    nonincreasing property of Proposition fnd:limit.
15. The threshold theorem is stated in three parts (reconstruction direction, non-reconstruction
    direction including the equality case, and the iff as printed), in each model separately.
    Proposition fnd:supercritical is not stated separately (it is the reconstruction direction).
16. The negative-side sentence: for −1/2 ≤ λ < 0 reconstruction iff d > 4 and λ < −d^{−1/2};
    d^{−1/2} is Real.rpow with exponent −(1/2) on a positive base. The λ = −1/2 at branching four
    statement is its own theorem in each model.
17. Not stated: the proofs, the companion-level facts (first-moment bounds, information degradation
    as a separate lemma), and the remark that the regular and Poisson models share the observation.
-/

end

end ReaderC
