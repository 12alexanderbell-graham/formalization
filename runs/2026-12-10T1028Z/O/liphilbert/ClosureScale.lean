import Readings.liphilbert
import ComparatorChallenges.LipschitzHilbert
import Closure.LipHilbert
import Closure.LipHilbertScaleLemmas
set_option autoImplicit false

/-! # Target O, family O102: the scaled form of Theorem 1.1 (run 2026-12-10T1028Z)

Closes the readings the manuscript derives from Theorem 1.1 by scaling ("the same constant at outer length
`a_*/L_v`"): reader A's `reading_liphilbert_scaled` (both displays, truncation with `MemLp`, principal value with
`L²` and weak-(2,2) bounds, at `a_*/L_v`, together with Theorem 1.1 itself at `a_*`) and reader C's
`reading_O102_scaled_truncation` from the frozen `OAI.LipschitzHilbert.main`; reader B's
`reading_liphilbert_scaled` (from its own hypothesis `TruncBound a C`) and `reading_liphilbert_scaling_identity`
need no frozen statement. The scaling lemmas are in `Closure.LipHilbertScaleLemmas`; the unscaled clauses are the
case `L = 1` of `A_scaled`. Only the Lipschitz bound `Lip(v) ≤ L_v` is used from `Lip(v) = L_v` (and, for B's
`IsLipConst vt 1`, minimality). -/

open MeasureTheory Set OAI.LipschitzHilbert TargetO.LipHilbertScale
open scoped ENNReal NNReal

namespace TargetO.LipHilbertScale

theorem closure_A_scaled (hF : type_of% @main) : type_of% @ReaderA.reading_liphilbert_scaled := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, -, hS⟩ := hF
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv1 => ?_, fun v Lv hvU hL hpos => A_scaled a ha0 C hS v hvU hpos hL.2.1⟩
  have h := A_scaled a ha0 C hS v hvU.1 one_pos (by rw [Real.toNNReal_one]; exact hv1)
  rw [div_one] at h
  exact h

theorem C_lip_toNNReal (v : Plane → Plane) (L : ℝ) (hL0 : 0 ≤ L) (h : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) :
    LipschitzWith (Real.toNNReal L) v :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]; exact h x y

theorem closure_C_scaled_truncation (hF : type_of% @main) :
    type_of% @ReaderC.reading_O102_scaled_truncation := by
  obtain ⟨a, ⟨ha0, ha1⟩, C, -, hS⟩ := hF
  have key : ∀ (v : Plane → Plane) (L : ℝ), ReaderC.IsUnitField v → 0 < L →
      (∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) → ∀ f : SchwartzMap Plane ℂ, ∀ ε : ℝ, 0 < ε → ε < a / L →
        eLpNorm (ReaderC.truncHilbert v (a / L) ε f) 2 volume ≤ ENNReal.ofReal C * eLpNorm (⇑f) 2 volume := by
    intro v L hvU hL hLip f ε hε hεa
    have h := ((A_scaled a ha0 C hS v hvU hL (C_lip_toNNReal v L hL.le hLip)).1 f ε hε hεa).2
    have heq : ReaderC.truncHilbert v (a / L) ε f = ReaderA.truncHilbert v (a / L) ε (f : Plane → ℂ) :=
      funext fun x => TargetO.LipHilbert.C_trunc v f (a / L) ε hε x
    rw [heq]; exact h
  refine ⟨a, C, ha0, ha1, C.2, fun v hvU hv f ε hε hεa => ?_,
    fun v LV hvU hL hpos f ε hε hεa => key v LV hvU hpos hL.1.2 f ε hε hεa⟩
  have h := key v 1 hvU one_pos (fun x y => by rw [one_mul]; exact hv x y) f ε hε (by rwa [div_one])
  rw [div_one] at h
  exact h

theorem closure_B_scaling_identity : type_of% @ReaderB.reading_liphilbert_scaling_identity := by
  intro v vt hv L hL hpos hvt f ft hft a ε ha hε
  have hL' : (0 : ℝ) < L := hpos
  refine ⟨B_isLipConst_scaled v vt L hL hpos hvt, fun x => B_trunc_scale v vt f ft hL' hvt hft a ε x, ?_⟩
  have e : (ft : Plane → ℝ) = fun X => f ((L : ℝ)⁻¹ • X) := funext hft
  rw [e, eLpNorm_comp_smul _ (inv_pos.2 hL'), inv_inv]

theorem closure_B_scaled : type_of% @ReaderB.reading_liphilbert_scaled := by
  intro a C ha h v hv L hL hpos f ε hε hεa
  have hL' : (0 : ℝ) < L := hpos
  set w : Plane → Plane := fun X => v ((L : ℝ)⁻¹ • X)
  have hw1 : LipschitzWith 1 w :=
    scale_field_lip v hL' (by rw [Real.toNNReal_coe]; exact hL.1)
  set g := scaleS (L : ℝ)⁻¹ (inv_ne_zero hL'.ne') f
  have hLε : (L : ℝ) * ε < a := by rwa [lt_div_iff₀' hL'] at hεa
  have hb := h w (fun x => hv _) hw1 g ((L : ℝ) * ε) (mul_pos hL' hε) hLε
  have heq : ReaderB.truncHilbert v (a / (L : ℝ)) ε f =
      fun x => ReaderB.truncHilbert w a ((L : ℝ) * ε) g ((L : ℝ) • x) :=
    funext fun x => B_trunc_scale v w f g hL' (fun X => rfl) (fun X => scaleS_apply _ _ f X) a ε x
  rw [heq, eLpNorm_comp_smul _ hL']
  calc ENNReal.ofReal (L : ℝ)⁻¹ * eLpNorm (ReaderB.truncHilbert w a ((L : ℝ) * ε) g) 2 volume
      ≤ ENNReal.ofReal (L : ℝ)⁻¹ * (ENNReal.ofReal C * eLpNorm (g : Plane → ℝ) 2 volume) := by gcongr
    _ = ENNReal.ofReal C * eLpNorm (f : Plane → ℝ) 2 volume *
          (ENNReal.ofReal (L : ℝ)⁻¹ * ENNReal.ofReal (L : ℝ)) := by rw [eLpNorm_scaleS hL' f]; ring
    _ = _ := by rw [ofReal_inv_cancel hL', mul_one]

end TargetO.LipHilbertScale

#print axioms TargetO.LipHilbertScale.closure_A_scaled
#print axioms TargetO.LipHilbertScale.closure_B_scaled
#print axioms TargetO.LipHilbertScale.closure_B_scaling_identity
#print axioms TargetO.LipHilbertScale.closure_C_scaled_truncation
