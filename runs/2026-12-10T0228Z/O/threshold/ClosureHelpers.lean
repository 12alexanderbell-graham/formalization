import Readings.threshold

/-! # Target O, family O85: reader B's two helper facts about `p_a(P)` (run 2026-12-10T0228Z).

Row O85 left reader B's `readingThresholdSetNonempty` and `readingThresholdSetBddBelow` open (statement-level coverage
3/5 on O-threshold): reader-side lemmas that make `sInf` the genuine infimum. Both are elementary and are proved here
outright, from reader B's definitions alone (no frozen statement is used): the set is bounded below by `0`, and it
contains `p = 1`, since a nonempty increasing family contains the complete graph, whose weight at `p = 1` is `1`. -/

namespace TargetO.ThresholdHelpers

open ReaderB.Threshold

theorem closure_B_bddBelow : type_of% @ReaderB.Threshold.readingThresholdSetBddBelow := by
  intro n P a
  exact ⟨0, fun p hp => hp.1.1⟩

theorem closure_B_nonempty : type_of% @ReaderB.Threshold.readingThresholdSetNonempty := by
  classical
  intro n _ P _ hinc hnt a _ ha1
  obtain ⟨x, hx⟩ := hnt.1
  have htop : (fun _ => true : Config n) ∈ P := hinc x _ (fun _ _ => rfl) hx
  refine ⟨1, ⟨le_refl _ |>.trans' zero_le_one, le_refl _⟩, ?_⟩
  have hnn : ∀ y ∈ Finset.univ.filter (fun y : Config n => y ∈ P),
      0 ≤ ∏ e : Edge n, (if y e = true then (1 : ℝ) else 1 - 1) := by
    intro y _
    refine Finset.prod_nonneg fun e _ => ?_
    split_ifs <;> norm_num
  have h1 : ∏ e : Edge n, (if (fun _ => true : Config n) e = true then (1 : ℝ) else 1 - 1) = 1 := by
    simp
  have hle := Finset.single_le_sum hnn (Finset.mem_filter.2 ⟨Finset.mem_univ _, htop⟩)
  rw [h1] at hle
  unfold mu
  linarith

end TargetO.ThresholdHelpers

#print axioms TargetO.ThresholdHelpers.closure_B_bddBelow
#print axioms TargetO.ThresholdHelpers.closure_B_nonempty
