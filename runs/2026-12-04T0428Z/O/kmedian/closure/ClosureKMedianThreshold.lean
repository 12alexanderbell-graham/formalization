import Readings.kmedian
import ComparatorChallenges.KMedianThreshold

/-!
# Closure, family kmedian, module 2 of 4: challenge KMedianThreshold (corollary cor:threshold)

Links in this module.
* `ReaderA.reading_threshold_cor`: closed modulo two named bridges, from `OAI.MetricKMedian.threshold`
  (`closure_A_threshold_cor`): `BridgeA_classes` (reader A's classes P and NP equal OpenAI's
  `Complexity.P` and `Complexity.NP`; the P part is the same definition up to `Nonempty` versus data, the NP
  part differs by the pairing `selfDelim x ++ w` versus `encodeNat |x| ++ x ++ w`, a polynomial-time
  translation) and `BridgeA_factors` (reader A's achievable factors equal `approximationFactors`; an encoding
  link plus the restriction of a frozen instance to the points carrying a client or a facility, since reader A
  requires `J ∪ F = univ`; cost and optimum agree exactly, see module 1).
* `ReaderB.reading_threshold_cor_glb` and `ReaderB.reading_threshold_cor_sInf`: closed modulo
  `BridgeB_classes` and `BridgeB_factors` (encoding links of the same kind: five-letter alphabet), from
  `OAI.MetricKMedian.threshold`; reader B's restriction to factors at least one is harmless
  (`isGLB_inter_Ici_one`, proved).
* `ReaderC.reading_threshold_corollary`: see module 1 (gap proved).

Findings about the frozen statement KMedianThreshold (proved here).
* `frozen_threshold_isGLB`: the frozen `sInf` statement is not a junk value: it forces `approximationFactors`
  to be nonempty and bounded below (`sInf` of an empty or unbounded set of reals is `0`, and `1 + 2/e ≠ 0`), so
  it is exactly the greatest-lower-bound statement, with no attainment claimed.
* `frozen_factors_upward`: `approximationFactors` is upward closed (the optimum is nonnegative,
  `frozen_optimum_nonneg`), so the set is an interval `[1 + 2/e, ∞)` or `(1 + 2/e, ∞)` under the hypothesis.
-/

namespace KMedianClosureThreshold

open OAI.MetricKMedian in
theorem frozen_threshold_isGLB (h : Complexity.PNeNP) :
    IsGLB approximationFactors (1 + 2 / Real.exp 1) := by
  have hs := threshold h
  have hpos : (0 : ℝ) < 1 + 2 / Real.exp 1 := by positivity
  have hne : approximationFactors.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Real.sInf_empty] at hs
    linarith
  have hbdd : BddBelow approximationFactors := by
    by_contra hc
    rw [Real.sInf_of_not_bddBelow hc] at hs
    linarith
  rw [← hs]
  exact isGLB_csInf hne hbdd

open OAI.MetricKMedian in
theorem frozen_nearest_nonneg (I : Instance) (j : Fin I.n) (S : Finset (Fin I.n)) :
    0 ≤ nearest I j S := by
  unfold nearest
  split_ifs with h
  · apply Finset.le_min'
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact_mod_cast I.distance_nonneg j i
  · exact le_rfl

open OAI.MetricKMedian in
theorem frozen_optimum_nonneg (I : Instance) : 0 ≤ optimum I := by
  unfold optimum
  split_ifs with h
  · apply Finset.le_min'
    intro y hy
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.sum_nonneg fun j _ => frozen_nearest_nonneg I j S
  · exact le_rfl

open OAI.MetricKMedian in
theorem frozen_factors_upward {α β : ℝ} (hα : α ∈ approximationFactors) (hαβ : α ≤ β) :
    β ∈ approximationFactors := by
  obtain ⟨alg, hP, hc⟩ := hα
  refine ⟨alg, hP, fun I => ?_⟩
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := hc I
  exact ⟨S, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hαβ (frozen_optimum_nonneg I))⟩

theorem isGLB_inter_Ici_one {S : Set ℝ} {a : ℝ} (h : IsGLB S a) (ha : 1 ≤ a) :
    IsGLB (S ∩ Set.Ici 1) a := by
  refine ⟨fun x hx => h.1 hx.1, fun b hb => ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs, hle, hlt⟩ := h.exists_between (show a < a + ε by linarith)
  exact lt_of_le_of_lt (hb ⟨hs, le_trans ha hle⟩) hlt

theorem one_le_threshold : (1 : ℝ) ≤ 1 + 2 / Real.exp 1 := by
  have : 0 ≤ 2 / Real.exp 1 := by positivity
  linarith

/-! ## Reader A -/

/-- Model link (named bridge): reader A's classes P and NP are OpenAI's. -/
def BridgeA_classes : Prop :=
  ReaderA.ClassP = OAI.MetricKMedian.Complexity.P ∧ ReaderA.ClassNP = OAI.MetricKMedian.Complexity.NP

/-- Encoding link (named bridge): reader A's achievable factors are OpenAI's. -/
def BridgeA_factors : Prop := ReaderA.achievableFactors = OAI.MetricKMedian.approximationFactors

theorem closure_A_threshold_cor (hC : BridgeA_classes) (hF : BridgeA_factors) :
    type_of% @ReaderA.reading_threshold_cor := by
  intro hPNP
  have h : OAI.MetricKMedian.Complexity.PNeNP := by
    unfold OAI.MetricKMedian.Complexity.PNeNP
    rw [← hC.1, ← hC.2]
    exact hPNP
  rw [hF]
  exact frozen_threshold_isGLB h

/-! ## Reader B -/

/-- Model link (named bridge): reader B's classes P and NP are OpenAI's. -/
def BridgeB_classes : Prop :=
  {L | ReaderB.InP L} = OAI.MetricKMedian.Complexity.P ∧
    {L | ReaderB.InNP L} = OAI.MetricKMedian.Complexity.NP

/-- Encoding link (named bridge): a factor is achieved in reader B's model iff it is achieved in OpenAI's. -/
def BridgeB_factors : Prop :=
  ∀ α : ℝ, α ∈ ReaderB.Factors ↔ (α ∈ OAI.MetricKMedian.approximationFactors ∧ α ∈ Set.Ici 1)

theorem factorsB_eq (hF : BridgeB_factors) :
    ReaderB.Factors = OAI.MetricKMedian.approximationFactors ∩ Set.Ici 1 :=
  Set.ext hF

theorem pnp_of_B (hC : BridgeB_classes) (h : ReaderB.PneNP) : OAI.MetricKMedian.Complexity.PNeNP := by
  unfold OAI.MetricKMedian.Complexity.PNeNP
  rw [← hC.1, ← hC.2]
  exact h

theorem closure_B_threshold_cor_glb (hC : BridgeB_classes) (hF : BridgeB_factors) :
    type_of% @ReaderB.reading_threshold_cor_glb := by
  intro h
  rw [factorsB_eq hF]
  exact isGLB_inter_Ici_one (frozen_threshold_isGLB (pnp_of_B hC h)) one_le_threshold

theorem closure_B_threshold_cor_sInf (hC : BridgeB_classes) (hF : BridgeB_factors) :
    type_of% @ReaderB.reading_threshold_cor_sInf := by
  intro h
  have hglb := closure_B_threshold_cor_glb hC hF h
  have hglb0 := frozen_threshold_isGLB (pnp_of_B hC h)
  have hne : ReaderB.Factors.Nonempty := by
    obtain ⟨s, hs, hle, -⟩ := hglb0.exists_between
      (show 1 + 2 / Real.exp 1 < 1 + 2 / Real.exp 1 + 1 by linarith)
    exact ⟨s, (hF s).2 ⟨hs, le_trans one_le_threshold hle⟩⟩
  exact ⟨hne, ⟨1, fun x hx => ((hF x).1 hx).2⟩, hglb.csInf_eq hne⟩

end KMedianClosureThreshold

#print axioms KMedianClosureThreshold.frozen_threshold_isGLB
#print axioms KMedianClosureThreshold.frozen_optimum_nonneg
#print axioms KMedianClosureThreshold.frozen_factors_upward
#print axioms KMedianClosureThreshold.isGLB_inter_Ici_one
#print axioms KMedianClosureThreshold.closure_A_threshold_cor
#print axioms KMedianClosureThreshold.closure_B_threshold_cor_glb
#print axioms KMedianClosureThreshold.closure_B_threshold_cor_sInf
