import Mathlib
import Readings.Matroid
import ComparatorChallenges.InfiniteMatroidCorollaries
import Closure.MatroidCorLemmas

/-! # Target O, family O37 (the infinite matroid packing/covering conjecture): closures against the second
challenge `InfiniteMatroidCorollaries` (run 2026-12-10T1028Z). Frozen statement taken with `type_of%`, never
retyped: `partitional_intersection_counterexample` — on E = ℤ × (Σ m, (Fin m → Bool) → Bool), countable and
infinite, two self-dual partitional matroids (`rayMatroid Q false/true`) with ground set univ, no independent
covering, no packing/covering partition, and no intersection (`HasIntersection`, the source's definition with
closure union equal to `M₀.E`). The second frozen statement `separate_covering_packing_counterexamples` is not
needed: no reading states the separate covering/packing conjectures.

Closed: the Corollary 1.4 readings (A: `reading_intersection`, `reading_MIC_false`, `reading_joo_question`; B:
`readingMatroidCor`; C: `reading_cor_1_4`, `reading_cor_1_4_explicit`), and again the Theorem 1.1 readings (A:
`reading_main`, `reading_conjecture_false`; B: `readingMatroidMain`; C: `reading_main`,
`reading_no_independent_covering`, `reading_no_packing_covering_partition`), which this frozen statement also
implies, so that this line is complete without importing the first challenge. Reader A's `IsPartitional`
(partition into parts with uniform restrictions, independence partwise, uniform = basis exchange) is derived from
the frozen one (`mapEquiv` of a `Matroid.sigma` of matroids in which every subset is independent or spanning) in
`Closure.MatroidCorLemmas.partA_of_part`. -/

open Matroid Set

namespace TargetO.MatroidCor

open OAI.InfiniteMatroidCounterexample

theorem pcA {M₀ M₁ : Matroid E} (h0 : M₀.E = univ) (h1 : M₁.E = univ) (hpc : ¬ HasPackingCovering M₀ M₁) :
    ¬ ReaderA.HasPackingCoveringPartition univ (fun i : Fin 2 => if i = 0 then M₀ else M₁) := by
  rintro ⟨P, C, S, I, hPC, hU, hS, hI, hd, hcl, hin, hIU⟩
  apply hpc
  refine pc_of h0 h1 hPC hU (hS 0) (hS 1) (hd 0 1 (by decide)) (hcl 0) (hcl 1) (hI 0) (hI 1) (hin 0) (hin 1) ?_
  rw [← hIU]; ext x; simp [Fin.exists_fin_two]

theorem pcB {M₀ M₁ : Matroid E} (h0 : M₀.E = univ) (h1 : M₁.E = univ) (hpc : ¬ HasPackingCovering M₀ M₁) :
    ¬ ReaderB.HasPCPartition (fun b : Bool => if b then M₁ else M₀) := by
  rintro ⟨P, C, S, I, hPC, hU, hS, hI, hd, hcl, hin, hIU⟩
  apply hpc
  have hin' : ∀ b : Bool, ((if b then M₁ else M₀).dual.restrict C).dual.Indep (I b) := by
    intro b
    have := hin b
    unfold ReaderB.contractOnto at this
    rwa [contract_eq _ (by cases b <;> simp [h0, h1])] at this
  refine pc_of h0 h1 hPC hU (hS false) (hS true) (hd false true (by decide)) (hcl false) (hcl true)
    (hI false) (hI true) (hin' false) (hin' true) ?_
  rw [← hIU]; ext x; simp

theorem pcC {M₀ M₁ : Matroid E} (h0 : M₀.E = univ) (h1 : M₁.E = univ) (hpc : ¬ HasPackingCovering M₀ M₁) :
    ¬ ∃ P C : Set E, ∃ S I : Fin 2 → Set E, ReaderC.readingIsPCPartition ![M₀, M₁] P C S I := by
  rintro ⟨P, C, S, I, hU, hPC, hS, hd, hcl, hI, hin, hIU⟩
  apply hpc
  refine pc_of h0 h1 hPC hU (hS 0) (hS 1) (hd 0 1 (by decide)) (hcl 0) (hcl 1) (hI 0) (hI 1) (hin 0) (hin 1) ?_
  rw [← hIU]; ext x; simp [Fin.exists_fin_two]

theorem pairC {M₀ M₁ : Matroid E} (hc : Countable E) (hi : Infinite E) (h0 : M₀.E = univ) (h1 : M₁.E = univ)
    (d0 : M₀.dual = M₀) (d1 : M₁.dual = M₁) : ReaderC.readingPairConditions E ![M₀, M₁] :=
  ⟨hc, hi, fun i => by fin_cases i <;> simp [h0, h1], fun i => by fin_cases i <;> simp [d0, d1]⟩

theorem explicit {M₀ M₁ : Matroid E} (h0 : M₀.E = univ) (hint : ¬ HasIntersection M₀ M₁) :
    ∀ J J₀ J₁ : Set E, M₀.Indep J → M₁.Indep J → Disjoint J₀ J₁ → J₀ ∪ J₁ = J →
      M₀.closure J₀ ∪ M₁.closure J₁ ≠ univ := by
  intro J J₀ J₁ hJ0 hJ1 hd hu hcl
  exact hint ⟨J, J₀, J₁, hJ0, hJ1, hd, hu, by rw [hcl, h0]⟩

/-! ## Reader A -/

theorem closure_A_reading_intersection :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderA.reading_intersection) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, p0, p1, hcov, hpc, hint⟩ := core hF
  exact ⟨E, univ, M₀, M₁, ⟨countable_univ, infinite_univ, h0, h1, d0, d1, hcov, pcA h0 h1 hpc⟩,
    partA_of_part _ p0, partA_of_part _ p1, explicit h0 hint⟩

theorem closure_A_reading_MIC_false :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderA.reading_MIC_false) := by
  intro hF hall
  obtain ⟨-, -, M₀, M₁, h0, h1, -, -, -, -, -, -, hint⟩ := core hF
  exact hint (hall E M₀ M₁ (h0.trans h1.symm))

theorem closure_A_reading_joo_question :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderA.reading_joo_question) := by
  intro hF hall
  obtain ⟨hc, -, M₀, M₁, h0, h1, -, -, p0, p1, -, -, hint⟩ := core hF
  exact hint (hall E M₀ M₁ (h0.trans h1.symm) (by rw [h0]; exact countable_univ)
    (partA_of_part _ p0) (partA_of_part _ p1))

theorem closure_A_reading_main :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderA.reading_main) := by
  intro hF
  obtain ⟨α, F, M0, M1, h, -⟩ := closure_A_reading_intersection hF
  exact ⟨α, F, M0, M1, h⟩

theorem closure_A_reading_conjecture_false :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderA.reading_conjecture_false) := by
  intro h hall
  obtain ⟨α, F, M0, M1, -, -, h0, h1, -, -, -, hpc⟩ := closure_A_reading_main h
  exact hpc (hall α F (Fin 2) _ (fun i => by
    by_cases hi : i = 0
    · simp only [hi, ite_true]; exact h0
    · simp only [hi, ite_false]; exact h1))

/-! ## Reader B -/

theorem closure_B_readingMatroidCor :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderB.readingMatroidCor) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, -, -, hcov, hpc, hint⟩ := core hF
  refine ⟨E, hc, hi, M₀, M₁, h0, h1, d0, d1, hcov, pcB h0 h1 hpc, ?_, explicit h0 hint⟩
  rintro ⟨J, hJ0, hJ1, JM, JN, hd, hu, hcl⟩
  exact hint ⟨J, JM, JN, hJ0, hJ1, hd, hu, hcl⟩

theorem closure_B_readingMatroidMain :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderB.readingMatroidMain) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, -, -, hcov, hpc, -⟩ := core hF
  exact ⟨E, hc, hi, M₀, M₁, h0, h1, d0, d1, hcov, pcB h0 h1 hpc⟩

/-! ## Reader C -/

theorem closure_C_reading_main :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderC.reading_main) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, -, -, hcov, hpc, -⟩ := core hF
  exact ⟨E, ![M₀, M₁], pairC hc hi h0 h1 d0 d1, hcov, pcC h0 h1 hpc⟩

theorem closure_C_reading_no_independent_covering :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderC.reading_no_independent_covering) := by
  intro h
  obtain ⟨α, M, hp, hcov, -⟩ := closure_C_reading_main h
  exact ⟨α, M, hp, hcov⟩

theorem closure_C_reading_no_packing_covering_partition :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderC.reading_no_packing_covering_partition) := by
  intro h
  obtain ⟨α, M, hp, -, hpc⟩ := closure_C_reading_main h
  exact ⟨α, M, hp, hpc⟩

theorem closure_C_reading_cor_1_4 :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderC.reading_cor_1_4) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, -, -, -, -, hint⟩ := core hF
  refine ⟨E, ![M₀, M₁], pairC hc hi h0 h1 d0 d1, ?_⟩
  rintro ⟨J, J₁, J₂, hJ0, hJ1, hd, hu, hcl⟩
  exact hint ⟨J, J₁, J₂, hJ0, hJ1, hd, hu, hcl⟩

theorem closure_C_reading_cor_1_4_explicit :
    (type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) →
    (type_of% @ReaderC.reading_cor_1_4_explicit) := by
  intro hF
  obtain ⟨hc, hi, M₀, M₁, h0, h1, d0, d1, -, -, -, -, hint⟩ := core hF
  exact ⟨E, ![M₀, M₁], pairC hc hi h0 h1 d0 d1, explicit h0 hint⟩

end TargetO.MatroidCor

#print axioms TargetO.MatroidCor.closure_A_reading_intersection
#print axioms TargetO.MatroidCor.closure_A_reading_MIC_false
#print axioms TargetO.MatroidCor.closure_A_reading_joo_question
#print axioms TargetO.MatroidCor.closure_A_reading_main
#print axioms TargetO.MatroidCor.closure_A_reading_conjecture_false
#print axioms TargetO.MatroidCor.closure_B_readingMatroidCor
#print axioms TargetO.MatroidCor.closure_B_readingMatroidMain
#print axioms TargetO.MatroidCor.closure_C_reading_main
#print axioms TargetO.MatroidCor.closure_C_reading_no_independent_covering
#print axioms TargetO.MatroidCor.closure_C_reading_no_packing_covering_partition
#print axioms TargetO.MatroidCor.closure_C_reading_cor_1_4
#print axioms TargetO.MatroidCor.closure_C_reading_cor_1_4_explicit
