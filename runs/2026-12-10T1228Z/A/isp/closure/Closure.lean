import Mathlib
import Challenge
import Readings.ISPA
import Readings.ISPB
import Readings.ISPC

/-!
Closure of the three blind readings of Anthropic's isp-hilbert-spaces claim (run 2026-12-10T1228Z)
from the frozen statements `Solution.onL2`, `Solution.not_ISP` (taken as hypotheses, never retyped).

* `reading_main`: from `Solution.onL2`; reader A's iff adds the trivial converse (⊥, ⊤ are closed
  and invariant).
* `reading_norm`: from `Solution.onL2` by scaling, `T' = (‖T‖ + 1)⁻¹ • T` has the same invariant
  subspaces as `T` and `‖T'‖ ≤ 1`.
* `reading_isp_negative`: from `Solution.not_ISP`. Reader A states it in an arbitrary universe `u`:
  the frozen ISP (universe 0) is derived from the universe-`u` one by transporting each
  `H : Type` to `ULift.{u} H` with the inner product induced through `ULift.down`
  (separability, completeness and infinite dimension carry over along `ContinuousLinearEquiv.ulift`).
-/

namespace TargetA.ISP

open Statement

universe u

/-! ### Helpers -/

/-- The inner product space structure on `ULift H` induced by `ULift.down` (Mathlib has the
normed-space structure `ULift.normedSpace` but no inner product on `ULift`). -/
noncomputable def uliftIPS (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{u} H) where
  __ := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- The frozen (universe-0) ISP follows from the same statement in any universe `u`. -/
theorem isp_of_univ (h : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E], ¬ FiniteDimensional ℂ E →
    ∀ T : E →L[ℂ] E, ∃ M : Submodule ℂ E,
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M) : ISP := by
  intro H _ _ _ _ hfd T
  letI : InnerProductSpace ℂ (ULift.{u} H) := uliftIPS H
  let e : ULift.{u} H ≃L[ℂ] H := ContinuousLinearEquiv.ulift
  haveI : TopologicalSpace.SeparableSpace (ULift.{u} H) :=
    e.symm.surjective.denseRange.separableSpace e.symm.continuous
  have hfd' : ¬ FiniteDimensional ℂ (ULift.{u} H) := fun hf =>
    hfd (e.toLinearEquiv.finiteDimensional)
  obtain ⟨M', hc, hbot, htop, hinv⟩ := h (ULift.{u} H) hfd'
    ((e.symm : H →L[ℂ] ULift.{u} H).comp (T.comp (e : ULift.{u} H →L[ℂ] H)))
  have hmem : ∀ x : H, x ∈ M'.comap (e.symm : H →ₗ[ℂ] ULift.{u} H) ↔ e.symm x ∈ M' :=
    fun x => Iff.rfl
  refine ⟨M'.comap (e.symm : H →ₗ[ℂ] ULift.{u} H), hc.preimage e.symm.continuous, ?_, ?_, ?_⟩
  · intro hM
    apply hbot
    rw [eq_bot_iff]
    intro y hy
    have : e y ∈ M'.comap (e.symm : H →ₗ[ℂ] ULift.{u} H) := by
      rw [hmem]; simpa using hy
    rw [hM, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    simpa using congrArg e.symm this
  · intro hM
    apply htop
    rw [eq_top_iff]
    intro y _
    have : e y ∈ M'.comap (e.symm : H →ₗ[ℂ] ULift.{u} H) := by rw [hM]; trivial
    rw [hmem] at this
    simpa using this
  · intro x hx
    rw [hmem] at hx ⊢
    have key : ((e.symm : H →L[ℂ] ULift.{u} H).comp (T.comp (e : ULift.{u} H →L[ℂ] H)))
        (e.symm x) = e.symm (T x) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
    rw [← key]
    exact hinv _ hx

/-- ⊥ and ⊤ are closed and invariant. -/
theorem trivial_closed_inv (T : L2 →L[ℂ] L2) (M : Submodule ℂ L2) (h : M = ⊥ ∨ M = ⊤) :
    IsClosed (M : Set L2) ∧ ∀ x ∈ M, T x ∈ M := by
  rcases h with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [Submodule.bot_coe]; exact isClosed_singleton
    · intro x hx
      rw [Submodule.mem_bot] at hx ⊢
      simp [hx]
  · exact ⟨by rw [Submodule.top_coe]; exact isClosed_univ, fun _ _ => trivial⟩

/-- Scaling: from `OnL2`, an operator of norm `≤ 1` with the same property. -/
theorem norm_le_one_of_onL2 (H : OnL2) : ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ ∀ M : Submodule ℂ L2,
    IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  obtain ⟨T, hT⟩ := H
  have hpos : (0 : ℝ) < ‖T‖ + 1 := by positivity
  set c : ℂ := (((‖T‖ + 1)⁻¹ : ℝ) : ℂ) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]; exact_mod_cast (inv_ne_zero hpos.ne')
  refine ⟨c • T, ?_, ?_⟩
  · rw [norm_smul, hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
      inv_mul_le_iff₀ hpos, mul_one]
    linarith
  · intro M hc hinv
    apply hT M hc
    intro x hx
    have h1 : c • T x ∈ M := hinv x hx
    have h2 : c⁻¹ • (c • T x) ∈ M := M.smul_mem _ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2

/-! ### Reader A -/

theorem A_reading_main (H : type_of% @Solution.onL2) : type_of% @ReaderISPA.reading_main := by
  obtain ⟨T, hT⟩ := H
  exact ⟨T, fun M => ⟨fun h => hT M h.1 h.2, fun h => trivial_closed_inv T M h⟩⟩

theorem A_reading_isp_negative (H : type_of% @Solution.not_ISP) :
    type_of% @ReaderISPA.reading_isp_negative.{u} := by
  intro hA
  apply H
  apply isp_of_univ.{u}
  intro E _ _ _ _ hfd T
  obtain ⟨M, ⟨hc, hinv⟩, hb, ht⟩ := hA E hfd T
  exact ⟨M, hc, hb, ht, hinv⟩

theorem A_reading_norm (H : type_of% @Solution.onL2) : type_of% @ReaderISPA.reading_norm := by
  obtain ⟨T, hn, hT⟩ := norm_le_one_of_onL2 H
  exact ⟨T, hn, fun M => ⟨fun h => hT M h.1 h.2, fun h => trivial_closed_inv T M h⟩⟩

/-! ### Reader B -/

theorem B_reading_main (H : type_of% @Solution.onL2) : type_of% @ReaderISPB.reading_main := H

theorem B_reading_isp_negative (H : type_of% @Solution.not_ISP) :
    type_of% @ReaderISPB.reading_isp_negative := by
  intro hB
  apply H
  intro E _ _ _ _ hfd T
  obtain ⟨M, ⟨hc, hinv⟩, hb, ht⟩ := hB E hfd T
  exact ⟨M, hc, hb, ht, hinv⟩

theorem B_reading_norm (H : type_of% @Solution.onL2) : type_of% @ReaderISPB.reading_norm :=
  norm_le_one_of_onL2 H

/-! ### Reader C -/

theorem C_reading_main (H : type_of% @Solution.onL2) : type_of% @ReaderISPC.reading_main := H

theorem C_reading_isp_negative (H : type_of% @Solution.not_ISP) :
    type_of% @ReaderISPC.reading_isp_negative := H

theorem C_reading_norm (H : type_of% @Solution.onL2) : type_of% @ReaderISPC.reading_norm :=
  norm_le_one_of_onL2 H

end TargetA.ISP

#print axioms TargetA.ISP.A_reading_main
#print axioms TargetA.ISP.A_reading_isp_negative
#print axioms TargetA.ISP.A_reading_norm
#print axioms TargetA.ISP.B_reading_main
#print axioms TargetA.ISP.B_reading_isp_negative
#print axioms TargetA.ISP.B_reading_norm
#print axioms TargetA.ISP.C_reading_main
#print axioms TargetA.ISP.C_reading_isp_negative
#print axioms TargetA.ISP.C_reading_norm
