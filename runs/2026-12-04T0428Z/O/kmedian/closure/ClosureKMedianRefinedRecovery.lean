import Readings.kmedian
import ComparatorChallenges.KMedianRefinedRecovery

/-!
# Closure, family kmedian, module 4 of 4: challenge KMedianRefinedRecovery (ref:recovery)

Links in this module.
* `ReaderA.reading_recovery_refined`: open, named bridge `BridgeA_refined` (frozen theorem implies the
  reading), closed modulo it from `OAI.MetricKMedianRecovery.RefinedRecovery.refined_recovery`
  (`closure_A_recovery_refined`). At the level of what is claimed they agree: the polynomial bound, `ε`, `L₀`,
  `μ` (with `0 < μ ≤ min(1/4, ε/12)`) quantified first, then one algorithm, then instance, anchor `S`, `ζ`, and
  the certificate (comparison centers with `|O| = |S|`, positive cost, good centers, injective proxies into
  `S`, the proxy inequality with `μ` times the comparison cost, at most `L₀ log N` bad centers with the natural
  logarithm and `N = |D| + |F|`); clusters by nearest center with ties to the smallest index (the frozen
  `assign` minimizes `toLex (distance, index)`; reader A's facility indices keep their order under
  `finSumFinEquiv`); `Ŝ ⊆ F`, `|Ŝ| ≤ h` on every coin string (reader A also asks `Ŝ` nonempty: under a
  certificate the clients are nonempty, `frozen_cert_clients_nonempty`, so the frozen `Feasible` gives it);
  success probability at least `1 - ζ` for `cost(Ŝ) ≤ (1 + 2/e + ε)·cost(O)`. Remaining encoding link: reader A
  gives `ζ` as a binary rational (time bound `c(N + log(1/ζ) + 1)^e + c·|enc ζ|`), the frozen algorithm gets
  `⌈log₂(1/ζ)⌉` in unary (`precision`, `queryBits`) with work `c(N + 1)^d (1 + log(1/ζ))^d`; the translator
  computes the precision from the binary `ζ`; the frozen exact budget `anchor.card = budget` is met by setting
  the budget to `|S|`.
* `ReaderB.reading_recovery`: open, no bridge named, because the reading is STRONGER than
  the frozen theorem in two ways and I believe it false as stated:
  (1) the certificate carries an arbitrary tie-breaking priority `π` (any injective priority on `O`), while the
  frozen clusters use the index order; the guarantee is required for every certificate, a larger hypothesis
  class, and the frozen theorem gives nothing for other priorities (one algorithm must serve all of them);
  (2) the running-time bound `P(N, clog₂⌈1/ζ⌉)` does not grow with the bit length of `ζ`, `μ`, `L₀` given in
  binary on the input; Mathlib's `TM2OutputsInTime` halts in `haltList`, where every stack except the output
  stack is empty, so the machine must pop its whole input; a `ζ` close to one with a long binary numerator
  and denominator has `clog₂⌈1/ζ⌉ = 1` and arbitrarily long encoding. The missing fact to make (2) a proved gap
  is a per-step bound on the number of stack elements a `FinTM2` step can pop (finitely many labels, each a
  finite statement), not in Mathlib; not attempted in the time box.
* `ReaderC.reading_refined_recovery`: gap proved in module 1 (false at the constant encoding `encIn`, on
  instances satisfying the hypothesis). Reader C's time bound `p(N + size⌈1/ζ⌉)` has the same defect as (2).

Findings about the frozen statement KMedianRefinedRecovery (proved here).
* `frozen_cert_clients_nonempty`: a certificate forces a client (the cost of the empty client set is zero), so
  `Feasible` gives a nonempty output on every coin string whenever the probability clause is not vacuous.
* `frozen_output_subset`: outputs are decoded inside the facilities.
-/

namespace KMedianClosureRefined

open OAI.MetricKMedianRecovery in
open OAI.MetricKMedianRecovery.RefinedRecovery in
theorem frozen_cert_clients_nonempty (I : Input) (μ : ℚ) (L₀ : ℝ) (C : Certificate I μ L₀) :
    I.metric.clients.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := C.positive_cost
  unfold RationalMetricInput.cost at this
  split_ifs at this <;> simp [h] at this

open OAI.MetricKMedianRecovery.RefinedRecovery in
theorem frozen_output_subset (A : OAI.MetricKMedianRecovery.BinaryRandomizedAlgorithm) (I : Input)
    (ζ : ℝ) (s : Seed A I ζ) : output A I ζ s ⊆ I.metric.facilities :=
  Finset.filter_subset _ _

/-- Named bridge for reader A (encoding link: binary `ζ` versus unary precision, normalized instance on
`Fin nc ⊕ Fin nf` versus `RationalMetricInput` with disjoint clients and facilities). -/
def BridgeA_refined : Prop :=
  (type_of% @OAI.MetricKMedianRecovery.RefinedRecovery.refined_recovery) →
    type_of% @ReaderA.reading_recovery_refined

theorem closure_A_recovery_refined (h : BridgeA_refined) :
    type_of% @ReaderA.reading_recovery_refined :=
  h OAI.MetricKMedianRecovery.RefinedRecovery.refined_recovery

end KMedianClosureRefined

#print axioms KMedianClosureRefined.frozen_cert_clients_nonempty
#print axioms KMedianClosureRefined.frozen_output_subset
#print axioms KMedianClosureRefined.closure_A_recovery_refined
