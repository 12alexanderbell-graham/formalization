import Readings.kmedian
import ComparatorChallenges.KMedianRecovery

/-!
# Closure, family kmedian, module 3 of 4: challenge KMedianRecovery (main:theorem, global application)

Links in this module.
* `ReaderA.reading_recovery_global`: open, named bridge `BridgeA_global` (frozen claim implies the reading),
  closed modulo it from `OAI.MetricKMedianRecovery.global_application` (`closure_A_recovery_global`). At the level
  of what is claimed the two agree: sigma quantified first, then every real `a > 0`, one algorithm; fair coin
  strings of a length fixed by the input; probability as the fraction of coin strings with
  `1 - (|D| + |F| + 2)^(-a)` (`Real.rpow` of a positive base on both sides, `size = |clients| + |facilities|`);
  the expectation clause for the same algorithm; feasibility on every coin string. Reader A's instances
  (separate client and facility index types, a pseudometric, `k ≥ 1`, at least one facility) are exactly the
  frozen `RationalMetricInput`s with disjoint clients and facilities; the frozen model also allows a point to be
  both (reader A then duplicates it at distance zero, which the pseudometric allows). What remains is the
  encoding link: reader A's encoding `RInst.enc` versus `RationalMetricInput.bits`, the coin string being
  `p.eval |enc|` bits that also bound the time (a frozen algorithm uses `randomBits.eval |bits|` coins; extra
  coins are ignored without changing fractions), and a nonempty output when there is no client (the frozen
  `Feasible` allows the empty set then; replacing it by one facility does not change the cost zero).
* `ReaderB.reading_global`: same, `BridgeB_global`, `closure_B_recovery_global`.
* `ReaderC.reading_global_application`: gap proved in module 1 (false at the constant encoding).

Findings about the frozen statement KMedianRecovery (proved here).
* `frozen_decode_subset`: the output decoder keeps only facilities, so `S ⊆ F` in `Feasible` holds for every
  output whatever the machine prints; feasibility is a condition on the budget and on nonemptiness only.
* `frozen_optimum_le`: the frozen optimum is a lower bound of the cost of every comparison set (no junk:
  `comparisonSets` is nonempty by the frozen lemma `comparisonSets_nonempty`).
-/

namespace KMedianClosureRecovery

open OAI.MetricKMedianRecovery in
theorem frozen_decode_subset (I : RationalMetricInput) (out : List Bool) :
    I.decodeOutput out ⊆ I.facilities :=
  Finset.filter_subset _ _

open OAI.MetricKMedianRecovery in
theorem frozen_optimum_le (I : RationalMetricInput) (S : Finset (Fin I.pointCount))
    (hS : S ∈ I.comparisonSets) : I.optimum ≤ I.cost S :=
  Finset.inf'_le _ hS

/-- Named bridge for reader A (encoding and coin-string link, see the module doc). -/
def BridgeA_global : Prop :=
  OAI.MetricKMedianRecovery.globalApplicationClaim → type_of% @ReaderA.reading_recovery_global

theorem closure_A_recovery_global (h : BridgeA_global) : type_of% @ReaderA.reading_recovery_global :=
  h OAI.MetricKMedianRecovery.global_application

/-- Named bridge for reader B (encoding and coin-string link, `k` given in binary). -/
def BridgeB_global : Prop :=
  OAI.MetricKMedianRecovery.globalApplicationClaim → type_of% @ReaderB.reading_global

theorem closure_B_recovery_global (h : BridgeB_global) : type_of% @ReaderB.reading_global :=
  h OAI.MetricKMedianRecovery.global_application

end KMedianClosureRecovery

#print axioms KMedianClosureRecovery.frozen_decode_subset
#print axioms KMedianClosureRecovery.frozen_optimum_le
#print axioms KMedianClosureRecovery.closure_A_recovery_global
#print axioms KMedianClosureRecovery.closure_B_recovery_global
