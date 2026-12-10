-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/Compact.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniBaseLib
import Closure.EpniSummableLib
import Closure.EpniEntropyBLib
import Closure.EpniBridgeALib
import Closure.EpniSpectralLib

namespace EpniCompact

open OAI.EntropyPhotonNumber Finset Filter Topology

noncomputable section

/-- A positive operator has a self-adjoint square root (generic Hilbert space, so that the
continuous functional calculus instances are found). -/
theorem exists_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : T.IsPositive) :
    ∃ A : E →L[ℂ] E, IsSelfAdjoint A ∧ A.comp A = T := by
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  refine ⟨CFC.sqrt T, (CFC.sqrt_nonneg T).isSelfAdjoint, ?_⟩
  have := CFC.sqrt_mul_sqrt_self T h0
  exact this

variable {n : ℕ}

/-- Parseval in the number basis, any vector. -/
lemma parseval (v : Fock n) :
    HasSum (fun k => Complex.normSq (inner ℂ (numberKet k) v)) (‖v‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) v
  have e : ((2 : ENNReal).toReal) = (2 : ℕ) := by norm_num
  rw [e, Real.rpow_natCast] at this
  convert this using 1
  funext k
  unfold numberKet
  rw [lp.inner_single_left, Complex.normSq_eq_norm_sq]
  simp

lemma numberKet_orthonormal : Orthonormal ℂ (fun k : NumberIndex n => numberKet k) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact EpniClosure.inner_numberKet i j

/-- Rank-`|F|` truncation `x ↦ ∑_{k ∈ F} ⟨k|A x⟩ |k⟩`. -/
def trunc (A : Fock n →L[ℂ] Fock n) (F : Finset (NumberIndex n)) : Fock n →L[ℂ] Fock n :=
  ∑ k ∈ F, (ContinuousLinearMap.toSpanSingleton ℂ (numberKet k)).comp
    ((innerSL ℂ (numberKet k)).comp A)

lemma trunc_apply (A : Fock n →L[ℂ] Fock n) (F : Finset (NumberIndex n)) (x : Fock n) :
    trunc A F x = ∑ k ∈ F, inner ℂ (numberKet k) (A x) • numberKet k := by
  simp [trunc, innerSL_apply_apply]

lemma trunc_compact (A : Fock n →L[ℂ] Fock n) (F : Finset (NumberIndex n)) :
    IsCompactOperator (trunc A F) := by
  classical
  unfold trunc
  induction F using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | insert k F hk ih =>
    rw [sum_insert hk]
    have h1 : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ (numberKet k)).comp
        ((innerSL ℂ (numberKet k)).comp A)) :=
      (isCompactOperator_of_locallyCompactSpace_dom ((innerSL ℂ (numberKet k)).comp A)).clm_comp
        (ContinuousLinearMap.toSpanSingleton ℂ (numberKet k))
    exact h1.add ih

/-- Tail bound: `‖(A - P_F A) x‖² ≤ (1 - ∑_{k∈F} ‖A k‖²) ‖x‖²` when `∑_k ‖A k‖² = 1`. -/
lemma trunc_bound (A : Fock n →L[ℂ] Fock n) (hA : IsSelfAdjoint A)
    (hHS : HasSum (fun k => ‖A (numberKet k)‖ ^ 2) 1) (F : Finset (NumberIndex n))
    (x : Fock n) :
    ‖(A - trunc A F) x‖ ^ 2 ≤ (1 - ∑ k ∈ F, ‖A (numberKet k)‖ ^ 2) * ‖x‖ ^ 2 := by
  have hsym : ∀ u v, inner ℂ (A u) v = inner ℂ u (A v) := fun u v => hA.isSymmetric u v
  set v := A x
  have hsplit := EpniEntropyB.split_form (ContinuousLinearMap.id ℂ (Fock n)) (fun u w => rfl)
    numberKet_orthonormal (fun _ => 1) F (fun i _ => by simp) v
  have hn : ∀ y : Fock n, (inner ℂ y y).re = ‖y‖ ^ 2 := fun y => inner_self_eq_norm_sq (𝕜 := ℂ) y
  simp only [ContinuousLinearMap.id_apply, one_mul] at hsplit
  rw [hn, hn] at hsplit
  have hw : (A - trunc A F) x = v - ∑ k ∈ F, inner ℂ (numberKet k) v • numberKet k := by
    rw [ContinuousLinearMap.sub_apply, trunc_apply]
  rw [hw]
  -- pointwise Cauchy–Schwarz
  have hcs : ∀ k, Complex.normSq (inner ℂ (numberKet k) v) ≤ ‖A (numberKet k)‖ ^ 2 * ‖x‖ ^ 2 := by
    intro k
    rw [Complex.normSq_eq_norm_sq, show v = A x from rfl, ← hsym, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hg : HasSum (fun k => ‖A (numberKet k)‖ ^ 2 * ‖x‖ ^ 2 -
      Complex.normSq (inner ℂ (numberKet k) v)) (1 * ‖x‖ ^ 2 - ‖v‖ ^ 2) :=
    (hHS.mul_right _).sub (parseval v)
  have hle := sum_le_hasSum F (fun k _ => sub_nonneg.2 (hcs k)) hg
  rw [sum_sub_distrib, ← sum_mul] at hle
  linarith

theorem stateCompact : EpniSpectral.StateCompact := by
  intro n S
  obtain ⟨A, hA, hAA⟩ := exists_sqrt S.op S.positive
  have hsym : ∀ u v, inner ℂ (A u) v = inner ℂ u (A v) := fun u v => hA.isSymmetric u v
  -- `∑_k ‖A k‖² = ∑_k ⟨k|ρ|k⟩ = 1`
  have hHS : HasSum (fun k => ‖A (numberKet k)‖ ^ 2) 1 := by
    convert S.trace_one using 1
    funext k
    have h1 : (inner ℂ (A (numberKet k)) (A (numberKet k))).re = ‖A (numberKet k)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h1, hsym, ← ContinuousLinearMap.comp_apply, hAA]
    rfl
  set t : Finset (NumberIndex n) → ℝ := fun F => 1 - ∑ k ∈ F, ‖A (numberKet k)‖ ^ 2
  have ht0 : ∀ F, 0 ≤ t F := fun F =>
    sub_nonneg.2 (sum_le_hasSum F (fun k _ => sq_nonneg _) hHS)
  have hnorm : ∀ F, ‖A - trunc A F‖ ≤ Real.sqrt (t F) := by
    intro F
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hb := trunc_bound A hA hHS F x
    rw [← Real.sqrt_sq (norm_nonneg ((A - trunc A F) x)), ← Real.sqrt_sq (norm_nonneg x),
      ← Real.sqrt_mul (ht0 F)]
    exact Real.sqrt_le_sqrt hb
  have htt : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto (fun F : Finset (NumberIndex n) => ∑ k ∈ F, ‖A (numberKet k)‖ ^ 2)
        atTop (𝓝 1) := hHS
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa [t] using this
  have hsq : Tendsto (fun F => Real.sqrt (t F)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp htt
    rw [Real.sqrt_zero] at this
    exact this
  have hlim : Tendsto (trunc A) atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun F => norm_nonneg _) (fun F => ?_) hsq
    rw [norm_sub_rev]
    exact hnorm F
  have hAc : IsCompactOperator A :=
    isCompactOperator_of_tendsto hlim (Eventually.of_forall fun F => trunc_compact A F)
  have := hAc.comp_clm A
  rw [← hAA]
  exact this

theorem positiveTraceOneHasEigenDecomp : EpniBridgeA.PositiveTraceOneHasEigenDecomp :=
  EpniSpectral.decomp_of_compact stateCompact

theorem closure_A_thm_epni_uncond : type_of% @ReaderA.EPNI.reading_thm_epni :=
  EpniSpectral.closure_A_thm_epni_of_compact stateCompact

theorem closure_A_abstract_epni_uncond : type_of% @ReaderA.EPNI.reading_abstract_epni :=
  EpniSpectral.closure_A_abstract_epni_of_compact stateCompact

end

end EpniCompact

#print axioms EpniCompact.stateCompact
#print axioms EpniCompact.positiveTraceOneHasEigenDecomp
#print axioms EpniCompact.closure_A_thm_epni_uncond
#print axioms EpniCompact.closure_A_abstract_epni_uncond
