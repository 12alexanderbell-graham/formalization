import Readings.entropy
import ComparatorChallenges.MetricEntropyDuality

/-! # Target O, family O78 (scope document 329): counterexamples to Pietsch's metric-entropy duality conjecture.
Closures against the frozen comparator statement
`OAI.MetricEntropyDuality.exists_entropy_duality_counterexample_with_covers` (run 2026-12-02T0028Z).

Reader C (`Fin n → ℝ`, covering number as an `ℕ∞` infimum): the frozen `Coverable` makes the frozen `sInf` the reader's
infimum (`coverNum_eq`); the cube, polar and body notions agree; Theorem 1.1 and the sentence "the upper bound fails
for every proposed pair" (with `L` the cube, which is proved an origin-symmetric convex body) follow. -/

open OAI.MetricEntropyDuality
open scoped Pointwise

namespace TargetO.Entropy

variable {n : ℕ}

theorem covers_iff {A B : Set (Fin n → ℝ)} {M : ℕ} (c : Fin M → (Fin n → ℝ)) :
    Covers A B c ↔ A ⊆ ⋃ i, (fun x => c i + x) '' B := by
  constructor
  · intro h x hx
    obtain ⟨j, hj⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨j, x - c j, hj, by simp⟩
  · intro h x hx
    obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp (h hx)
    exact ⟨j, by simpa using hy⟩

theorem coverNum_eq {A B : Set (Fin n → ℝ)} (h : Coverable A B) :
    ReaderC.coverNum A B = (coveringNumber A B : ℕ∞) := by
  set S := {M : ℕ | ∃ centers : Fin M → (Fin n → ℝ), Covers A B centers}
  have hS : S.Nonempty := h
  apply le_antisymm
  · have hm : sInf S ∈ S := Nat.sInf_mem hS
    obtain ⟨c, hc⟩ := hm
    refine iInf_le_of_le (coveringNumber A B) (iInf_le_of_le c (iInf_le_of_le ((covers_iff c).1 hc) le_rfl))
  · refine le_iInf fun k => le_iInf fun t => le_iInf fun ht => ?_
    have hk : k ∈ S := ⟨t, (covers_iff t).2 ht⟩
    exact_mod_cast Nat.sInf_le hk

theorem cubeC : ReaderC.cube n = cube (Fin n) := by
  ext x; simp only [ReaderC.cube, cube, Set.mem_univ_pi, Set.mem_Icc, Set.mem_setOf_eq, abs_le]

theorem polarC (K : Set (Fin n → ℝ)) : ReaderC.polar K = polar K := rfl

theorem bodyC {K : Set (Fin n → ℝ)} (h : IsSymmetricConvexBody K) : ReaderC.IsOriginSymConvexBody K :=
  ⟨h.isCompact, h.convex, h.interior_nonempty, fun x hx => (h.symmetric x).1 hx⟩

theorem cube_body : ReaderC.IsOriginSymConvexBody (ReaderC.cube n) := by
  refine ⟨isCompact_univ_pi fun _ => isCompact_Icc, convex_pi fun _ _ => convex_Icc _ _, ⟨0, ?_⟩, ?_⟩
  · rw [ReaderC.cube, interior_pi_set Set.finite_univ]
    simp
  · intro x hx
    simp only [ReaderC.cube, Set.mem_univ_pi, Set.mem_Icc] at hx ⊢
    simp only [Pi.neg_apply]
    intro i
    exact ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩

theorem closure_C_main (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderC.reading_entropy_main := by
  intro a b ha hb
  obtain ⟨n, hn, K, hK, hc1, hc2, hlt⟩ := hF a b ha hb
  refine ⟨n, K, hn, bodyC hK, ?_, ?_, ?_⟩
  · rw [cubeC, coverNum_eq hc1]; exact ENat.coe_ne_top _
  · rw [polarC, cubeC, polarC, coverNum_eq hc2]; exact ENat.coe_ne_top _
  · unfold ReaderC.logN
    rw [cubeC, polarC, polarC, coverNum_eq hc1, coverNum_eq hc2, ENat.toNat_coe, ENat.toNat_coe]
    exact hlt

theorem closure_C_fails (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderC.reading_entropy_upper_bound_fails := by
  intro a b ha hb hall
  obtain ⟨n, K, -, hK, -, -, hlt⟩ := closure_C_main hF a b ha hb
  have := hall n K (ReaderC.cube n) hK cube_body
  linarith

end TargetO.Entropy

#print axioms TargetO.Entropy.closure_C_main
#print axioms TargetO.Entropy.closure_C_fails
