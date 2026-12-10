import Mathlib
import Readings.Matroid
import ComparatorChallenges.InfiniteMatroidCorollaries

/-! # Target O, family O37: helper lemmas for the closures against the second challenge
(`InfiniteMatroidCorollaries`, run 2026-12-10T1028Z). Depends only on that challenge (not on
`ComparatorChallenges.InfiniteMatroid`, whose names clash with it).

* `pc_of`, `contract_eq`: the two bridges of `Closure.Matroid` (run 2026-11-27T0628Z), copied: a reader's
  packing/covering partition gives the frozen `HasPackingCovering`; reader B's contraction `M ／ (E \ C)` is
  `(M✶ ↾ C)✶`.
* `uniformA_of_uniform`: the frozen `IsUniform` (every subset of the ground set is independent or spanning)
  implies reader A's basis-exchange uniformity.
* `uniformA_map`: reader A's uniformity is preserved by an injective `Matroid.map`.
* `partA_of_part`: the frozen `IsPartitional` (a `mapEquiv` of a `Matroid.sigma` of uniform matroids) implies
  reader A's `IsPartitional` (a partition of the ground set into parts, each restriction uniform, independence
  checked partwise), with parts the images of the summands.
* `core`: the frozen statement `partitional_intersection_counterexample` unpacked with its `let` removed. -/

open Matroid Set Function

namespace TargetO.MatroidCor

open OAI.InfiniteMatroidCounterexample

theorem pc_of {α : Type*} {M₀ M₁ : Matroid α} (h0 : M₀.E = univ) (h1 : M₁.E = univ)
    {P C S₀ S₁ I₀ I₁ : Set α} (hPC : Disjoint P C) (hU : P ∪ C = univ) (hS₀ : S₀ ⊆ P) (hS₁ : S₁ ⊆ P)
    (hd : Disjoint S₀ S₁) (hc₀ : (M₀.restrict P).closure S₀ = P) (hc₁ : (M₁.restrict P).closure S₁ = P)
    (hI₀ : I₀ ⊆ C) (hI₁ : I₁ ⊆ C) (hi₀ : (M₀.dual.restrict C).dual.Indep I₀)
    (hi₁ : (M₁.dual.restrict C).dual.Indep I₁) (hIU : I₀ ∪ I₁ = C) : HasPackingCovering M₀ M₁ := by
  refine ⟨P, C, S₀, S₁, I₀, I₁, hPC, by rw [hU, h0], by rw [h1, h0], hS₀, hS₁, hd, ?_, ?_, hI₀, hI₁,
    hi₀, hi₁, hIU⟩
  · exact ⟨by rw [hc₀]; rfl, hS₀⟩
  · exact ⟨by rw [hc₁]; rfl, hS₁⟩

theorem contract_eq {α : Type*} (M : Matroid α) {C : Set α} (hC : C ⊆ M.E) :
    M.contract (M.E \ C) = (M.dual.restrict C).dual := by
  rw [← dual_delete_dual, delete_eq_restrict, dual_ground, sdiff_sdiff_cancel_left hC]

theorem uniformA_of_uniform {α : Type*} (M : Matroid α) (h : IsUniform M) : ReaderA.IsUniform M := by
  intro B hB x hx y hy
  have hyB : y ∉ B := hy.2
  have hBE : B \ {x} ⊆ M.E := sdiff_subset.trans hB.subset_ground
  have hX : insert y (B \ {x}) ⊆ M.E := insert_subset hy.1 hBE
  rcases h _ hX with hi | hs
  · exact hB.exchange_isBase_of_indep hyB hi
  · refine hs.isBase_of_indep ?_
    have hBx : M.Indep (B \ {x}) := hB.indep.subset sdiff_subset
    rw [hBx.insert_indep_iff_of_notMem (fun h => hyB h.1)]
    refine ⟨hy.1, fun hcl => ?_⟩
    apply hB.indep.notMem_closure_sdiff_of_mem hx
    have hsub : M.closure (insert y (B \ {x})) ⊆ M.closure (B \ {x}) :=
      closure_subset_closure_of_subset_closure (insert_subset hcl (M.subset_closure _ hBE))
    apply hsub
    rw [hs.closure_eq]
    exact hB.subset_ground hx

theorem uniformA_map {α β : Type*} (N : Matroid α) (f : α → β) (hf : Injective f)
    (h : ReaderA.IsUniform N) : ReaderA.IsUniform (N.map f hf.injOn) := by
  intro B hB x hx y hy
  rw [map_isBase_iff] at hB ⊢
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨⟨y₀, hy₀E, rfl⟩, hyB⟩ := hy
  refine ⟨insert y₀ (B₀ \ {x₀}), h B₀ hB₀ x₀ hx₀ y₀ ⟨hy₀E, fun h => hyB ⟨y₀, h, rfl⟩⟩, ?_⟩
  rw [image_insert_eq, image_sdiff hf, image_singleton]

theorem partA_of_part {α : Type} (M : Matroid α) (h : IsPartitional M) : ReaderA.IsPartitional M := by
  obtain ⟨ι, β, N, e, hU, rfl⟩ := h
  let g : ∀ k, β k → α := fun k b => e ⟨k, b⟩
  have hg : ∀ k, Injective (g k) := fun k a b hab => sigma_mk_injective (e.injective hab)
  have hres : ∀ k, ((Matroid.sigma N).mapEquiv e).restrict (g k '' (N k).E) =
      (N k).map (g k) (hg k).injOn := by
    intro k
    refine ext_indep rfl ?_
    intro I hIR
    rw [restrict_indep_iff, map_indep_iff, mapEquiv_indep_iff, sigma_indep_iff]
    constructor
    · rintro ⟨hi, -⟩
      refine ⟨g k ⁻¹' I, ?_, ?_⟩
      · have := hi k
        rw [Equiv.image_symm_eq_preimage] at this
        exact this
      · exact (image_preimage_eq_of_subset (hIR.trans (image_subset_range _ _))).symm
    · rintro ⟨I₀, hI₀, rfl⟩
      refine ⟨fun i => ?_, hIR⟩
      simp only [Equiv.image_symm_eq_preimage]
      by_cases hik : i = k
      · subst hik
        have : Sigma.mk i ⁻¹' (e ⁻¹' (g i '' I₀)) = I₀ := preimage_image_eq _ (hg i)
        rw [this]; exact hI₀
      · refine (N i).empty_indep.subset ?_
        rintro a ⟨b, -, hb⟩
        exact hik (congrArg Sigma.fst (e.injective hb)).symm
  refine ⟨ι, fun k => g k '' (N k).E, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact hkl (congrArg Sigma.fst (e.injective hb)).symm
  · ext x
    simp only [mem_iUnion, mem_image, mapEquiv_ground_eq, sigma_ground_eq, mem_sigma_iff, mem_univ,
      true_and, Sigma.exists, g]
  · intro k
    rw [hres]
    exact uniformA_map _ _ (hg k) (uniformA_of_uniform _ (hU k))
  · intro I hI
    constructor
    · intro hI' k
      exact ⟨hI'.subset inter_subset_left, inter_subset_right⟩
    · intro h
      rw [mapEquiv_indep_iff, sigma_indep_iff]
      intro i
      have hi := (h i).1
      rw [mapEquiv_indep_iff, sigma_indep_iff] at hi
      refine (hi i).subset ?_
      intro a ha
      simp only [Equiv.image_symm_eq_preimage, mem_preimage] at ha ⊢
      refine ⟨ha, ?_⟩
      obtain ⟨s, hs, hse⟩ := hI ha
      have hs' : s = ⟨i, a⟩ := e.injective hse
      subst hs'
      exact ⟨a, hs.2, rfl⟩

theorem core (hF : type_of% @OAI.InfiniteMatroidCounterexample.partitional_intersection_counterexample) :
    Countable E ∧ Infinite E ∧ ∃ M₀ M₁ : Matroid E,
      M₀.E = univ ∧ M₁.E = univ ∧ M₀.dual = M₀ ∧ M₁.dual = M₁ ∧
      IsPartitional M₀ ∧ IsPartitional M₁ ∧
      (∀ I₀ I₁ : Set E, M₀.Indep I₀ → M₁.Indep I₁ → I₀ ∪ I₁ ≠ univ) ∧
      ¬ HasPackingCovering M₀ M₁ ∧ ¬ HasIntersection M₀ M₁ := by
  obtain ⟨hc, hi, Q, -, -, -, h⟩ := hF
  exact ⟨hc, hi, rayMatroid Q false, rayMatroid Q true, h⟩

end TargetO.MatroidCor
