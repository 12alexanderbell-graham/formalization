-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/EntropySummable.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality

/-!
# O141 bridge `EntropySummable` (run 2026-12-03T1428Z, auditor under run 1228Z's locks)

Frozen `entropy ρ = ∑' k, (entry (cfc f ρ.op) k k).re` with `f z = -(re z · log (re z))` is a
`tsum`, whose value is the junk `0` when the diagonal is not summable. Run 0828Z named the fact
that it is summable for every finite-energy state (`EntropySummable`) and did not prove it.

Proof (no spectral decomposition, no trace-class theory): the spectrum of the positive operator
`ρ` lies in `[0, ‖ρ‖]`; on it, with `M = ‖ρ‖` and any `t > 0`,

  (1 - M) x ≤ -x log x ≤ (-log t - 1) x + t        (`log x ≤ x - 1`, twice),

so by monotonicity of the continuous functional calculus and diagonal matrix elements,

  (1 - M) ρ_kk ≤ (f ρ)_kk ≤ (-log t_k - 1) ρ_kk + t_k.

With `t_k = exp (-(N_k + 1))` (`N_k` the total number) the right side is `N_k ρ_kk + exp (-(N_k+1))`,
summable by finite energy and by `∑_{k ∈ ℕⁿ} exp (-N_k) = (1 - e⁻¹)⁻ⁿ`; the left side is summable
because `ρ` has trace one. A sequence between two summable ones is summable.
-/

namespace EpniSummable

open OAI.EntropyPhotonNumber
open scoped ComplexConjugate

noncomputable section

/-- The real function the frozen `cfc` applies (on real arguments). -/
def fR (x : ℝ) : ℝ := -(x * Real.log x)

theorem fR_upper (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 0 ≤ x) :
    fR x ≤ (-Real.log t - 1) * x + t := by
  unfold fR
  rcases hx.eq_or_lt with h | h
  · subst h; simp; linarith
  · -- x log (t/x) ≤ t - x
    have h1 : Real.log (t / x) ≤ t / x - 1 := Real.log_le_sub_one_of_pos (div_pos ht h)
    have h2 : Real.log (t / x) = Real.log t - Real.log x :=
      Real.log_div ht.ne' h.ne'
    have h3 : x * (t / x - 1) = t - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

theorem fR_lower (M x : ℝ) (hx : 0 ≤ x) (hxM : x ≤ M) : (1 - M) * x ≤ fR x := by
  unfold fR
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos h
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le, mul_le_mul_of_nonneg_left hxM h.le]

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem re_inner_mono {A B : E →L[ℂ] E} (h : A ≤ B) (x : E) :
    (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re := by
  have := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  rw [show (B - A) x = B x - A x from rfl, inner_sub_right] at this
  have h2 : (inner ℂ x (B x) - inner ℂ x (A x)).re = (inner ℂ x (B x)).re - (inner ℂ x (A x)).re :=
    Complex.sub_re _ _
  have h3 : RCLike.re (inner ℂ x (B x) - inner ℂ x (A x)) =
      (inner ℂ x (B x) - inner ℂ x (A x)).re := rfl
  linarith

theorem cfc_affine (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (c d : ℝ) :
    cfc (fun x : ℝ => c * x + d) T = c • T + algebraMap ℝ (E →L[ℂ] E) d := by
  rw [cfc_add (a := T) (fun x : ℝ => c * x) (fun _ => d), cfc_const_mul_id c T hT, cfc_const d T hT]

theorem re_inner_affine (T : E →L[ℂ] E) (c d : ℝ) (x : E) (hx : ‖x‖ = 1) :
    (inner ℂ x ((c • T + algebraMap ℝ (E →L[ℂ] E) d) x)).re = c * (inner ℂ x (T x)).re + d := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right]
  rw [Complex.add_re]
  congr 1
  · rw [← Complex.coe_smul, inner_smul_right]; simp
  · rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]; simp

/-- The frozen complex `cfc` equals the real `cfc` of `fR` on a self-adjoint operator. -/
theorem cfc_frozen_eq (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T = cfc fR T := by
  rw [cfc_complex_eq_real _ (fun x _ => by simp [Complex.conj_ofReal]) hT]
  congr 1
  funext x
  simp [fR]

theorem diag_upper (T : E →L[ℂ] E) (hT : T.IsPositive) (x : E) (hx : ‖x‖ = 1) (t : ℝ) (ht : 0 < t) :
    (inner ℂ x (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T x)).re ≤
      (-Real.log t - 1) * (inner ℂ x (T x)).re + t := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [cfc_frozen_eq T hsa, ← re_inner_affine T _ _ x hx, ← cfc_affine T hsa]
  apply re_inner_mono
  exact cfc_mono (hf := (Real.continuous_mul_log.neg).continuousOn) (hg := by fun_prop)
    (fun y hy => fR_upper t ht y (spectrum_nonneg_of_nonneg h0 hy))

theorem diag_lower [Nontrivial E] (T : E →L[ℂ] E) (hT : T.IsPositive) (x : E) (hx : ‖x‖ = 1) :
    (1 - ‖T‖) * (inner ℂ x (T x)).re ≤
      (inner ℂ x (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) T x)).re := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have h0 : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  rw [cfc_frozen_eq T hsa]
  have h1 := re_inner_affine T (1 - ‖T‖) 0 x hx
  rw [add_zero] at h1
  rw [← h1, ← cfc_affine T hsa]
  apply re_inner_mono
  exact cfc_mono (hf := by fun_prop) (hg := (Real.continuous_mul_log.neg).continuousOn)
    (fun y hy => by
      have hy0 := spectrum_nonneg_of_nonneg h0 hy
      have hyM : ‖y‖ ≤ ‖T‖ := spectrum.norm_le_norm_of_mem hy
      rw [Real.norm_of_nonneg hy0] at hyM
      simpa using fR_lower ‖T‖ y hy0 hyM)

end Generic

theorem norm_numberKet {n : ℕ} (k : NumberIndex n) : ‖numberKet k‖ = 1 := by
  simp [numberKet]

instance (n : ℕ) : Nontrivial (Fock n) :=
  ⟨⟨numberKet 0, 0, fun h => by simpa [h] using norm_numberKet (n := n) 0⟩⟩

theorem summable_pow_total (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    Summable (fun k : Fin n → ℕ => r ^ (∑ j, k j)) := by
  induction n with
  | zero =>
    haveI : Finite (Fin 0 → ℕ) := inferInstance
    exact Summable.of_finite
  | succ n ih =>
    have hp : Summable (fun p : ℕ × (Fin n → ℕ) => r ^ p.1 * r ^ (∑ j, p.2 j)) :=
      Summable.mul_of_nonneg (f := fun i : ℕ => r ^ i) (g := fun k : Fin n → ℕ => r ^ (∑ j, k j))
        (summable_geometric_of_lt_one h0 h1) ih
        (fun _ => pow_nonneg h0 _) (fun _ => pow_nonneg h0 _)
    have he : (fun p : ℕ × (Fin n → ℕ) => r ^ p.1 * r ^ (∑ j, p.2 j)) =
        (fun k : Fin (n + 1) → ℕ => r ^ (∑ j, k j)) ∘ (fun p => Fin.cons p.1 p.2) := by
      funext p
      simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
    rw [he] at hp
    exact (Equiv.summable_iff (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ))).mp (by
      refine hp.congr (fun p => ?_)
      rfl)

theorem summable_exp_total (n : ℕ) :
    Summable (fun k : NumberIndex n => Real.exp (-((totalNumber k : ℝ) + 1))) := by
  have h := (summable_pow_total (Real.exp (-1)) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num)) n).mul_left (Real.exp (-1))
  refine h.congr (fun k => ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [totalNumber, Nat.cast_sum]
  ring

/-- **`EntropySummable`** (run 0828Z's named Prop, `Closure.lean` line 421, stated verbatim): the
frozen entropy `tsum` is summable for every finite-energy state, so `entropy` is never the junk `0`
on the inputs of the frozen theorem. -/
theorem entropySummable (n : ℕ) (S : State n) (hE : FiniteEnergy S) :
    Summable fun k => (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re := by
  set d := fun k => (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re
  set L := fun k : NumberIndex n => (1 - ‖S.op‖) * (entry S.op k k).re
  set U := fun k : NumberIndex n =>
    (totalNumber k : ℝ) * (entry S.op k k).re + Real.exp (-((totalNumber k : ℝ) + 1))
  have hL : Summable L := S.trace_one.summable.mul_left _
  have hU : Summable U := hE.add (summable_exp_total n)
  have hdL : ∀ k, L k ≤ d k := fun k =>
    diag_lower S.op S.positive (numberKet k) (norm_numberKet k)
  have hdU : ∀ k, d k ≤ U k := fun k => by
    have h := diag_upper S.op S.positive (numberKet k) (norm_numberKet k)
      (Real.exp (-((totalNumber k : ℝ) + 1))) (Real.exp_pos _)
    rw [Real.log_exp] at h
    have e : -(-((totalNumber k : ℝ) + 1)) - 1 = (totalNumber k : ℝ) := by ring
    rw [e] at h
    exact h
  have hdiff : Summable (fun k => d k - L k) :=
    Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (hdL k))
      (fun k => sub_le_sub_right (hdU k) _) (hU.sub hL)
  exact (hdiff.add hL).congr (fun k => by ring)

/-- The named Prop of run 0828Z's closure, restated here verbatim (the closure module is not imported). -/
def EntropySummable : Prop :=
  ∀ (n : ℕ) (S : State n), FiniteEnergy S →
    Summable fun k => (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re

theorem entropySummable_holds : EntropySummable := entropySummable

end

end EpniSummable

#print axioms EpniSummable.entropySummable_holds
