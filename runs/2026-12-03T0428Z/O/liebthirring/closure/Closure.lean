import Readings.liebthirring
import ComparatorChallenges.LiebThirring

/-!
# Closure of the `liebthirring` readings against `OAI.SharpLiebThirring.sharp_lieb_thirring`

Run 2026-12-03T0428Z, target O, challenge `LiebThirring` (scope document 262). Only frozen theorem
used: `OAI.SharpLiebThirring.sharp_lieb_thirring` (its six conjuncts). Standard axioms only; the
`sorryAx` in `#print axioms` is the frozen theorem's own `sorry`.

## Bridges proved here
* `lcl_integral`, `lcl_eq`, `sharp_eq`: `(2π)⁻¹ ∫ (1-ξ²)_+^γ = Γ(γ+1)/(2√π Γ(γ+3/2))` for `γ > 0`
  (substitution `t = ξ²`, Mathlib's beta density), so all readers' constants equal `sharpConstant`.
* `weak_complex_of_real` / `pairA_of_H1` (= `audit_H1_real_tests`): weak derivative against real
  test functions ⇔ against complex ones; reader A's `IsH1Pair` ⇔ frozen `H1`.
* Eigenfunction bridges: A (`eigA_to_F`, `eigF_to_A`; conjugation slot differs, only `mul_comm`),
  B (`eigB_to_F`, `eigF_to_B`; `Lp` classes, conjugate-linear slot swapped via `S_conj`/`P_conj`,
  a.e. congruence `S_congr`/`P_congr`), C (`toF`/`ofF`, `eigC_to_F`). Energies `E = -k²`,
  `|E|^γ = k^{2γ}` (`termEq`).
* Moments: `negA_le`/`neg_le_A` (A's `negMoment = negativeMoment` for every `W`),
  `TrB_le` (always), `neg_le_TrB` (given integrability of `W conj a b` on `H1`; proved for bounded
  `W`, in particular the equality potential, `int_bounded_W`/`eqPot_bdd`), `sysC_le` (every complete
  system of C sums to at most `negativeMoment`), one-state versions `lowestA_le`, `oneState_le_A`,
  `Tr1B_le` (normalisation via `smulH`), `oneState_le_Tr1B`, `oneC_le`.
* Potentials: `mass_eq_ofReal`, `potA_eq`, `wnorm_eq`, `momentC_eq`, `mass_pos`,
  `not_ae_zero_of_mass_pos`, a.e.-invariance in `W` (`eig_congr`, `oneState_congr`, `mass_congr`;
  used with `W⁺ = max W 0` because A and B ask `0 ≤ W` everywhere), equality potentials
  (`eqA_eq`, `eqB_eq`, `eqC_eq`).

## Reader theorem → status
Reader A (all closed):
* `reading_main_inequality` → `closure_A_main_inequality` (conjunct 1).
* `reading_constant_optimal` → `closure_A_constant_optimal` (conjuncts 2, 4, 5, 6).
* `reading_constant_eq_oneBound` → `closure_A_constant_eq_oneBound` (conjunct 3).
* `reading_equality_attained` → `closure_A_equality_attained` (conjuncts 4–6).
* `reading_Lcl_forms` → `closure_A_Lcl_forms` (pure analysis, `lcl_eq`).
* `reading_abstract` → `closure_A_abstract`.
Reader B:
* `reading_main_inequality`, `reading_optimal`, `reading_equality_attained`, `reading_Lcl_forms`:
  closed (`closure_B_*`).
* `reading_equals_one_bound_state`, `reading_abstract`: OPEN (c), proved modulo the named Prop
  `H1EssBounded` (`closure_B_equals_one_bound_state_of`, `closure_B_abstract_of`); the half
  `Lone ≤ C` is closed unconditionally (`closure_B_one_bound_le`). Missing bridge: B's `IsEigen`
  demands integrability of `W conj(v) u` for every `u ∈ H¹`; for an arbitrary admissible (unbounded)
  `W` this needs the 1-D Sobolev embedding `H¹(ℝ) ⊂ L^∞(ℝ)` (then `W ≤ 1 + W^{γ+1/2}` gives it,
  `int_W_form`). Mathlib has no absolutely continuous representative of a weakly differentiable
  `L²` function (du Bois-Reymond lemma + FTC), so `H1EssBounded` is stated, not proved.
Reader C:
* `reading_main_inequality`, `reading_lcl_two_forms`: closed.
* `reading_form_well_defined`: OPEN (c), proved modulo `H1EssBounded`
  (`closure_C_form_well_defined_of`).
* `reading_constant_optimal`, `reading_equality_attained`: OPEN (c), proved modulo `CSystemAt γ W`
  at the equality potential (existence of a complete `NegEigSystem` reaching `negativeMoment`:
  orthonormal bases of the negative eigenspaces; C's `H1` is a bare structure, no module, no
  closed-subspace/ONB machinery available). `Lopt ≤ C` closed (`closure_C_upper_bounds`).
* `reading_constant_equals_one_bound`, `reading_abstract_optimal_is_one_bound`: OPEN (c), modulo
  `CLowestSystem` (a ground state plus a complete system containing it) and `CSystemAt`;
  `Lone ≤ C` closed (`closure_C_upper_bounds`). C's trace is a relation over complete systems, so
  its `∃`/`≥` claims need existence; if no system existed, C's `Lopt`, `Lone` would be `0`.

## Audit of the frozen statement (task questions)
* `negativeMoment`: equals reader A's multiplicity-counted supremum for every `W` (`negA_le`,
  `neg_le_A`): the frozen weak-eigenfunction notion is the standard form-sense eigenvalue equation.
  Junk: the Bochner integral `∫ W conj v u` is honest for admissible `W` and `1/2 ≤ γ` modulo
  `H1EssBounded` (`audit_form_integrable`); without that bridge the frozen definition could in
  principle accept a "weak eigenfunction" whose `W`-term is junk `0` — that would only enlarge
  `negativeMoment`, i.e. make the frozen bound stronger, never weaker.
* `oneStateMoment` is the supremum of `k^{2γ}` over normalised eigenfunctions = `|λ₁|^γ` (lowest
  eigenvalue), `≤ negativeMoment` (`oneState_le_neg`), same as readers A/B.
* `sharpConstant` is the printed constant (`audit_sharpConstant_printed`).
* `equalityPotential`: admissible with `0 < mass < ⊤` (`audit_oneState_and_mass`), pointwise
  nonnegative and bounded by `r + 1` (`eqPot_nonneg`, `eqPot_bdd`).
* `H1`: the weak-derivative condition with complex test functions and `deriv` is the usual one:
  its integrands are integrable (`weak_integrands_integrable`) and it is equivalent to the
  real-test-function version (`audit_H1_real_tests`). No non-`H¹` pair satisfies it.
* Scope document 262's title reads "Sharp finite-matrix Lieb–Thirring inequalities and all
  equality cases", which does not match the paper or the frozen statement (one-dimensional
  Schrödinger operators, one explicit optimiser, no classification of equality cases); its body
  matches `MainClaim`. Every reading is covered by `MainClaim` (the `L^cl` identity is pure
  analysis, proved here).
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace LTClosure

/-! ## 0. Generic analysis -/

lemma cd_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : ContDiff ℝ ∞ f) : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp h).1

lemma cd_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp h).2

/-- `L²` times a continuous compactly supported function is integrable. -/
lemma int_L2_test {v φ : ℝ → ℂ} (hv : MemLp v 2 volume) (hc : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun x => v x * φ x) volume :=
  hv.integrable_mul (q := 2) (hc.memLp_of_hasCompactSupport hs)

lemma ofReal_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun x => (φ x : ℂ)) ∧ HasCompactSupport (fun x => (φ x : ℂ)) ∧
      ∀ x, deriv (fun x => (φ x : ℂ)) x = ((deriv φ x : ℝ) : ℂ) :=
  ⟨by simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hφ, hs.comp_left Complex.ofReal_zero,
    fun x => ((cd_diff hφ x).hasDerivAt.ofReal_comp).deriv⟩

set_option maxHeartbeats 800000 in
lemma weak_aux {v w : ℝ → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ →
      ∫ x, v x * ((deriv φ x : ℝ) : ℂ) = -∫ x, w x * (φ x : ℂ))
    (φ : ℝ → ℂ) (φr φi : ℝ → ℝ) (hr : ContDiff ℝ ∞ φr) (hi : ContDiff ℝ ∞ φi)
    (hrs : HasCompactSupport φr) (his : HasCompactSupport φi)
    (hp : ∀ x, φ x = ((φr x : ℝ) : ℂ) + ((φi x : ℝ) : ℂ) * Complex.I)
    (hd : ∀ x, deriv φ x = ((deriv φr x : ℝ) : ℂ) + ((deriv φi x : ℝ) : ℂ) * Complex.I) :
    ∫ x, v x * deriv φ x = -∫ x, w x * φ x := by
  have cR : ∀ g : ℝ → ℝ, Continuous g → Continuous (fun x => (g x : ℂ)) :=
    fun g hg => Complex.continuous_ofReal.comp hg
  have hdr : Integrable (fun x => v x * ((deriv φr x : ℝ) : ℂ)) volume :=
    int_L2_test hv (cR _ (cd_deriv hr).continuous) (hrs.deriv.comp_left Complex.ofReal_zero)
  have hdi : Integrable (fun x => v x * ((deriv φi x : ℝ) : ℂ)) volume :=
    int_L2_test hv (cR _ (cd_deriv hi).continuous) (his.deriv.comp_left Complex.ofReal_zero)
  have hwr : Integrable (fun x => w x * ((φr x : ℝ) : ℂ)) volume :=
    int_L2_test hw (cR _ hr.continuous) (hrs.comp_left Complex.ofReal_zero)
  have hwi : Integrable (fun x => w x * ((φi x : ℝ) : ℂ)) volume :=
    int_L2_test hw (cR _ hi.continuous) (his.comp_left Complex.ofReal_zero)
  have e1 : (fun x => v x * deriv φ x) = fun x => v x * ((deriv φr x : ℝ) : ℂ) +
      (v x * ((deriv φi x : ℝ) : ℂ)) * Complex.I := by
    funext x; rw [hd x]; ring
  have e2 : (fun x => w x * φ x) = fun x => w x * ((φr x : ℝ) : ℂ) +
      (w x * ((φi x : ℝ) : ℂ)) * Complex.I := by
    funext x; rw [hp x]; ring
  rw [e1, e2, integral_add hdr (hdi.mul_const _), integral_add hwr (hwi.mul_const _),
    integral_mul_const, integral_mul_const, h φr ⟨hr, hrs⟩, h φi ⟨hi, his⟩]
  ring

/-- Real test functions suffice: a weak derivative against real smooth compactly supported test
functions is one against complex ones (split `φ = Re φ + i Im φ`). -/
lemma weak_complex_of_real {v w : ℝ → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ →
      ∫ x, v x * ((deriv φ x : ℝ) : ℂ) = -∫ x, w x * (φ x : ℂ))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) :
    ∫ x, v x * deriv φ x = -∫ x, w x * φ x := by
  have hr : ContDiff ℝ ∞ (fun x => (φ x).re) := by
    simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hφ
  have hi : ContDiff ℝ ∞ (fun x => (φ x).im) := by
    simpa [Function.comp_def] using Complex.imCLM.contDiff.comp hφ
  have hrs : HasCompactSupport (fun x => (φ x).re) := hφs.comp_left Complex.zero_re
  have his : HasCompactSupport (fun x => (φ x).im) := hφs.comp_left Complex.zero_im
  refine weak_aux hv hw h φ (fun x => (φ x).re) (fun x => (φ x).im) hr hi hrs his
    (fun x => (Complex.re_add_im _).symm) (fun x => ?_)
  have hφd : HasDerivAt φ (deriv φ x) x := (cd_diff hφ x).hasDerivAt
  have h1 : HasDerivAt (fun x => (φ x).re) (deriv φ x).re x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hφd
  have h2 : HasDerivAt (fun x => (φ x).im) (deriv φ x).im x := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hφd
  rw [h1.deriv, h2.deriv]; exact (Complex.re_add_im _).symm

lemma termEq {k γ : ℝ} (hk : 0 ≤ k) (hγ : 0 ≤ γ) :
    ENNReal.ofReal k ^ (2 * γ) = ENNReal.ofReal ((k ^ 2) ^ γ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hk (by linarith), Real.rpow_mul hk, Real.rpow_two]

/-! ## 1. The semiclassical constant: `(2π)⁻¹ ∫ (1-ξ²)_+^γ = Γ(γ+1)/(2√π Γ(γ+3/2))` -/

lemma beta_half (γ : ℝ) (hγ : 0 < γ) :
    ∫ t in Set.Ioo (0:ℝ) 1, t ^ ((1/2:ℝ) - 1) * (1 - t) ^ ((γ + 1) - 1)
      = ProbabilityTheory.beta (1/2) (γ + 1) := by
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one (α := 1/2) (β := γ+1) (by norm_num)
    (by linarith)
  rw [ProbabilityTheory.lintegral_betaPDF] at h
  set B := ProbabilityTheory.beta (1/2) (γ+1) with hBdef
  have hB : 0 < B := ProbabilityTheory.beta_pos (by norm_num) (by linarith)
  set f : ℝ → ℝ := fun t => t ^ ((1/2:ℝ) - 1) * (1 - t) ^ ((γ + 1) - 1) with hf
  have hnn : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have e : ∀ t, ENNReal.ofReal (1 / B * t ^ ((1/2:ℝ) - 1) * (1 - t) ^ ((γ + 1) - 1)) =
      ENNReal.ofReal (1 / B) * ENNReal.ofReal (f t) := by
    intro t; rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
  simp_rw [e] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h2 : ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal B := by
    have h0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
    have ht : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [one_div, ENNReal.ofReal_inv_of_pos hB] at h
    calc ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (f t)
        = (ENNReal.ofReal B * (ENNReal.ofReal B)⁻¹) * ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (f t) := by
          rw [ENNReal.mul_inv_cancel h0 ht, one_mul]
      _ = ENNReal.ofReal B * ((ENNReal.ofReal B)⁻¹ * ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (f t)) :=
          mul_assoc _ _ _
      _ = ENNReal.ofReal B := by rw [h, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae, h2, ENNReal.toReal_ofReal hB.le]
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hnn)
  · exact (by fun_prop : Measurable f).aestronglyMeasurable

lemma lcl_integral (γ : ℝ) (hγ : 0 < γ) :
    ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ =
      Real.sqrt Real.pi * Real.Gamma (γ + 1) / Real.Gamma (γ + 3 / 2) := by
  have h1 : ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ =
      2 * ∫ ξ in Set.Ioi (0:ℝ), (max (1 - ξ ^ 2) 0) ^ γ := by
    rw [← integral_comp_abs (f := fun ξ => (max (1 - ξ ^ 2) 0) ^ γ)]
    simp only [sq_abs]
  have himg : (fun ξ : ℝ => ξ ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t; constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact pow_pos (show (0:ℝ) < ξ from hξ) 2
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.2 ht, Real.sq_sqrt (le_of_lt ht)⟩
  have hinj : Set.InjOn (fun ξ : ℝ => ξ ^ 2) (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha' : (0:ℝ) < a := ha
    have hb' : (0:ℝ) < b := hb
    have hab' : a ^ 2 = b ^ 2 := hab
    exact le_antisymm (by nlinarith) (by nlinarith)
  have h2 : ∫ t in Set.Ioi (0:ℝ), t ^ ((1/2:ℝ) - 1) * (max (1 - t) 0) ^ γ
      = ∫ ξ in Set.Ioi (0:ℝ), 2 * (max (1 - ξ ^ 2) 0) ^ γ := by
    have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := fun ξ : ℝ => ξ ^ 2) (f' := fun ξ => 2 * ξ)
      (fun ξ _ => by simpa using (hasDerivAt_pow 2 ξ).hasDerivWithinAt) hinj
      (fun t => t ^ ((1/2:ℝ) - 1) * (max (1 - t) 0) ^ γ)
    rw [himg] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ' : (0:ℝ) < ξ := hξ
    have hp : (ξ ^ 2) ^ ((1/2:ℝ) - 1) = ξ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ'.le]
      norm_num [Real.rpow_neg_one]
    have hξ0 : ξ ≠ 0 := hξ'.ne'
    simp only [smul_eq_mul, hp, abs_of_pos (by linarith : (0:ℝ) < 2 * ξ)]
    field_simp
  have h3 : ∫ t in Set.Ioi (0:ℝ), t ^ ((1/2:ℝ) - 1) * (max (1 - t) 0) ^ γ =
      ∫ t in Set.Ioo (0:ℝ) 1, t ^ ((1/2:ℝ) - 1) * (1 - t) ^ ((γ + 1) - 1) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioo_subset_Ioi_self)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      simp only [max_eq_left (by linarith [ht.2] : (0:ℝ) ≤ 1 - t), add_sub_cancel_right]
    · intro t ht
      have h1t : 1 ≤ t := by
        by_contra hc; exact ht.2 ⟨ht.1, lt_of_not_ge hc⟩
      simp only [max_eq_right (by linarith : 1 - t ≤ 0), Real.zero_rpow hγ.ne', mul_zero]
  rw [h3, beta_half γ hγ, integral_const_mul] at h2
  rw [h1, show (∫ ξ in Set.Ioi (0:ℝ), (max (1 - ξ ^ 2) 0) ^ γ) =
      ProbabilityTheory.beta (1/2) (γ + 1) / 2 by linarith]
  unfold ProbabilityTheory.beta
  rw [Real.Gamma_one_half_eq, show (1/2 : ℝ) + (γ + 1) = γ + 3/2 by ring]
  ring

lemma lcl_eq (γ : ℝ) (hγ : 0 < γ) :
    (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ =
      OAI.SharpLiebThirring.semiclassicalConstant γ := by
  unfold OAI.SharpLiebThirring.semiclassicalConstant
  rw [lcl_integral γ hγ]
  have hG : 0 < Real.Gamma (γ + 3/2) := Real.Gamma_pos_of_pos (by linarith)
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  set s := Real.sqrt Real.pi
  rw [hpi]
  first | (field_simp; ring) | field_simp

section Frozen
open OAI.SharpLiebThirring

lemma sharp_eq (γ : ℝ) (hγ : 0 < γ) :
    2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) *
      ((1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ) = sharpConstant γ := by
  rw [lcl_eq γ hγ]; rfl

/-! ## 2. Generic facts about the frozen definitions -/

lemma S_conj (W : ℝ → ℝ) (t u : H1) : conj (schrodingerForm W t u) = schrodingerForm W u t := by
  unfold schrodingerForm
  rw [map_sub, ← integral_conj, ← integral_conj]
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_) <;>
    simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.conj_ofReal] <;> ring

lemma P_conj (t u : H1) : conj (l2Pairing t u) = l2Pairing u t := by
  unfold l2Pairing
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.star_def, map_mul, Complex.conj_conj]; ring

lemma S_congr {W : ℝ → ℝ} {t t' u u' : H1} (hv : t.val =ᵐ[volume] t'.val)
    (hg : t.grad =ᵐ[volume] t'.grad) (hv' : u.val =ᵐ[volume] u'.val)
    (hg' : u.grad =ᵐ[volume] u'.grad) : schrodingerForm W t u = schrodingerForm W t' u' := by
  unfold schrodingerForm
  congr 1
  · exact integral_congr_ae (by filter_upwards [hg, hg'] with x h1 h2; rw [h1, h2])
  · exact integral_congr_ae (by filter_upwards [hv, hv'] with x h1 h2; rw [h1, h2])

lemma P_congr {t t' u u' : H1} (hv : t.val =ᵐ[volume] t'.val) (hv' : u.val =ᵐ[volume] u'.val) :
    l2Pairing t u = l2Pairing t' u' :=
  integral_congr_ae (by filter_upwards [hv, hv'] with x h1 h2; rw [h1, h2])

/-- Changing `W` on a null set does not change the eigenfunction predicate. -/
lemma eig_congr {W W' : ℝ → ℝ} (h : W =ᵐ[volume] W') :
    IsNegativeEigenfunction W = IsNegativeEigenfunction W' := by
  have hf : ∀ t u, schrodingerForm W t u = schrodingerForm W' t u := by
    intro t u; unfold schrodingerForm; congr 1
    exact integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])
  funext k u; simp only [IsNegativeEigenfunction, hf]

lemma oneState_congr {γ : ℝ} {W W' : ℝ → ℝ} (h : W =ᵐ[volume] W') :
    oneStateMoment γ W = oneStateMoment γ W' := by
  unfold oneStateMoment; rw [eig_congr h]

lemma mass_congr {γ : ℝ} {W W' : ℝ → ℝ} (h : W =ᵐ[volume] W') :
    potentialMass γ W = potentialMass γ W' :=
  lintegral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

/-- Scalar multiple of an `H1` element. -/
def smulH (c : ℂ) (u : H1) : H1 where
  val := fun x => c * u.val x
  grad := fun x => c * u.grad x
  val_memLp := u.val_memLp.const_mul c
  grad_memLp := u.grad_memLp.const_mul c
  weak_derivative := fun φ hφ hs => by
    have := u.weak_derivative φ hφ hs
    simp only [mul_assoc, integral_const_mul]; rw [this]; ring

lemma eig_smul {W : ℝ → ℝ} {k : ℝ} {u : H1} (h : IsNegativeEigenfunction W k u) (c : ℂ) :
    IsNegativeEigenfunction W k (smulH c u) := by
  refine ⟨h.1, fun t => ?_⟩
  have := h.2 t
  unfold schrodingerForm l2Pairing at *
  dsimp only [smulH]
  have e1 : ∫ x, star (t.grad x) * (c * u.grad x) = c * ∫ x, star (t.grad x) * u.grad x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x, (W x : ℂ) * star (t.val x) * (c * u.val x) =
      c * ∫ x, (W x : ℂ) * star (t.val x) * u.val x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e3 : ∫ x, star (t.val x) * (c * u.val x) = c * ∫ x, star (t.val x) * u.val x := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, e2, e3]
  linear_combination c * this

lemma P_smul (c : ℂ) (u : H1) :
    l2Pairing (smulH c u) (smulH c u) = star c * c * l2Pairing u u := by
  unfold l2Pairing; dsimp only [smulH]
  rw [← integral_const_mul]; congr 1; funext x; rw [star_mul']; ring

/-- A normalised weak eigenfunction is counted by `negativeMoment` (a one-element family):
`oneStateMoment ≤ negativeMoment`. -/
lemma oneState_le_neg (γ : ℝ) (W : ℝ → ℝ) : oneStateMoment γ W ≤ negativeMoment γ W := by
  refine iSup_le fun u => iSup_le fun k => iSup_le fun hn => iSup_le fun he => ?_
  refine le_iSup_of_le 1 (le_iSup_of_le (fun _ => u) (le_iSup_of_le (fun _ => k)
    (le_iSup_of_le (fun i j => ?_) (le_iSup_of_le (fun _ => he) ?_))))
  · rw [if_pos (Subsingleton.elim i j)]; exact hn
  · simp

lemma mass_eq_ofReal {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ} (hW0 : ∀ᵐ x ∂volume, 0 ≤ W x)
    (hW : MemLp W (ENNReal.ofReal (γ + 1 / 2)) volume) :
    potentialMass γ W = ENNReal.ofReal (∫ x, W x ^ (γ + 1 / 2)) ∧
      Integrable (fun x => W x ^ (γ + 1 / 2)) volume := by
  have hi : Integrable (fun x => W x ^ (γ + 1 / 2)) volume := by
    have := hW.integrable_norm_rpow (ENNReal.ofReal_pos.2 hγ).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hγ.le] at this
    refine this.congr ?_
    filter_upwards [hW0] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg hx]
  refine ⟨?_, hi⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (by filter_upwards [hW0] with x hx; exact Real.rpow_nonneg hx _)]
  unfold potentialMass
  exact lintegral_congr_ae (by
    filter_upwards [hW0] with x hx; exact ENNReal.ofReal_rpow_of_nonneg hx hγ.le)

lemma mass_pos {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ} (hW0 : ∀ᵐ x ∂volume, 0 ≤ W x)
    (hm : AEStronglyMeasurable W volume) (hne : ¬ W =ᵐ[volume] 0) : 0 < potentialMass γ W := by
  refine pos_iff_ne_zero.2 fun h0 => hne ?_
  have hae : AEMeasurable (fun x => ENNReal.ofReal (W x) ^ (γ + 1 / 2)) volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hm.aemeasurable).pow_const _
  unfold potentialMass at h0
  rw [lintegral_eq_zero_iff' hae] at h0
  filter_upwards [h0, hW0] with x hx hx0
  simp only [Pi.zero_apply] at hx ⊢
  rcases ENNReal.rpow_eq_zero_iff.1 hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact le_antisymm (ENNReal.ofReal_eq_zero.1 h1) hx0
  · exact absurd h1 ENNReal.ofReal_ne_top

lemma not_ae_zero_of_mass_pos {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ}
    (h : 0 < potentialMass γ W) : ¬ W =ᵐ[volume] 0 := by
  intro h0
  rw [mass_congr h0] at h
  have hz : potentialMass γ (0 : ℝ → ℝ) = 0 := by
    unfold potentialMass
    simp only [Pi.zero_apply, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hγ, lintegral_zero]
  rw [hz] at h; exact lt_irrefl _ h

lemma eqPot_nonneg {γ : ℝ} (hγ : 1 / 2 < γ) (x : ℝ) : 0 ≤ equalityPotential γ x := by
  have : 0 < (γ - 1 / 2)⁻¹ := inv_pos.2 (by linarith)
  simp only [equalityPotential]
  positivity

lemma eqPot_bdd {γ : ℝ} (hγ : 1 / 2 < γ) (x : ℝ) :
    ‖(equalityPotential γ x : ℂ)‖ ≤ (γ - 1 / 2)⁻¹ + 1 := by
  have h0 : 0 < (γ - 1 / 2)⁻¹ := inv_pos.2 (by linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eqPot_nonneg hγ x)]
  simp only [equalityPotential]
  have hc : 1 ≤ Real.cosh ((γ - 1 / 2)⁻¹ * x) := Real.one_le_cosh _
  have hi0 : 0 ≤ (Real.cosh ((γ - 1 / 2)⁻¹ * x))⁻¹ := by positivity
  have hi1 : (Real.cosh ((γ - 1 / 2)⁻¹ * x))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; exact Or.inr hc
  have : (Real.cosh ((γ - 1 / 2)⁻¹ * x))⁻¹ ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- For a bounded `W`, `W · conj a · b` is integrable for all `a b ∈ H1`. -/
lemma int_bounded_W {W : ℝ → ℝ} (hm : AEStronglyMeasurable W volume) {C : ℝ}
    (hC : ∀ x, ‖(W x : ℂ)‖ ≤ C) (a b : H1) :
    Integrable (fun x => (W x : ℂ) * conj (a.val x) * b.val x) volume := by
  have hs : MemLp (fun x => conj (a.val x)) 2 volume := a.val_memLp.star
  have hab : Integrable (fun x => conj (a.val x) * b.val x) volume :=
    hs.integrable_mul (q := 2) b.val_memLp
  simp only [mul_assoc]
  exact hab.bdd_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)
    (Filter.Eventually.of_forall hC)

/-! ### The missing bridge: the one-dimensional Sobolev embedding `H¹(ℝ) ⊂ L^∞(ℝ)` -/

/-- **Missing bridge (named, not proved here).** Every frozen `H1` element is essentially bounded
(`|u(x)|² ≤ ‖u‖₂ ‖u'‖₂`). True; its proof needs the absolutely continuous representative of a
weakly differentiable `L²` function (du Bois-Reymond lemma + FTC), which Mathlib lacks. -/
def H1EssBounded : Prop :=
  ∀ u : H1, ∃ C : ℝ, ∀ᵐ x ∂volume, ‖u.val x‖ ≤ C

lemma pointwise_bound {w a b A B p : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A)
    (hB : b ≤ B) (hp : 1 ≤ p) : w * (a * b) ≤ a * b + A * B * w ^ p := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hAB : a * b ≤ A * B := mul_le_mul hA hB hb (ha.trans hA)
  rcases le_or_gt w 1 with h1 | h1
  · have h0 : 0 ≤ A * B * w ^ p :=
      mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (Real.rpow_nonneg hw p)
    nlinarith [mul_le_mul_of_nonneg_right h1 hab]
  · have hwp : w ≤ w ^ p := Real.self_le_rpow_of_one_le h1.le hp
    have : w * (a * b) ≤ w ^ p * (A * B) :=
      mul_le_mul hwp hAB hab (Real.rpow_nonneg hw p)
    nlinarith

/-- Modulo `H1EssBounded`: for admissible `W` (`γ ≥ 1/2`) and `a b ∈ H1`, `W |a| |b|` is
integrable, so the frozen `schrodingerForm` is never the Bochner junk value `0`. -/
lemma int_W_norm (hS : H1EssBounded) {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : Admissible γ W) (a b : H1) :
    Integrable (fun x => W x * (‖a.val x‖ * ‖b.val x‖)) volume := by
  obtain ⟨A, hA⟩ := hS a
  obtain ⟨B, hB⟩ := hS b
  have hp : 0 < γ + 1 / 2 := by linarith
  have hab : Integrable (fun x => ‖a.val x‖ * ‖b.val x‖) volume :=
    a.val_memLp.norm.integrable_mul (q := 2) b.val_memLp.norm
  have hWp := (mass_eq_ofReal hp hW.1 hW.2).2
  have hg : Integrable (fun x => ‖a.val x‖ * ‖b.val x‖ + A * B * W x ^ (γ + 1 / 2)) volume :=
    hab.add (hWp.const_mul _)
  refine hg.mono' ?_ ?_
  · exact hW.2.aestronglyMeasurable.mul hab.aestronglyMeasurable
  · filter_upwards [hA, hB, hW.1] with x h1 h2 h3
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 (by positivity))]
    exact pointwise_bound h3 (norm_nonneg _) (norm_nonneg _) h1 h2 (by linarith)

lemma int_W_form (hS : H1EssBounded) {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : Admissible γ W) (a b : H1) :
    Integrable (fun x => (W x : ℂ) * conj (a.val x) * b.val x) volume := by
  refine (int_W_norm hS hγ hW a b).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hW.2.aestronglyMeasurable).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable a.val_memLp.aestronglyMeasurable)).mul
      b.val_memLp.aestronglyMeasurable
  · filter_upwards [hW.1] with x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_conj]
    exact le_of_eq (by ring)

/-- Audit: the integrands of `H1.weak_derivative` are integrable, so that condition is the honest
weak-derivative identity (no Bochner junk). -/
lemma weak_integrands_integrable (u : H1) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) :
    Integrable (fun x => u.val x * deriv φ x) volume ∧
      Integrable (fun x => u.grad x * φ x) volume :=
  ⟨int_L2_test u.val_memLp (cd_deriv hφ).continuous hs.deriv,
    int_L2_test u.grad_memLp hφ.continuous hs⟩

/-! ## 3. Reader A -/

section A
open ReaderA.LiebThirring

/-- A reader-A `H¹` pair (real test functions) is a frozen `H1` element. -/
def ofPairA {v w : ℝ → ℂ} (h : IsH1Pair v w) : H1 where
  val := v
  grad := w
  val_memLp := h.1
  grad_memLp := h.2.1
  weak_derivative := weak_complex_of_real h.1 h.2.1 (fun φ hφ => h.2.2 φ hφ)

lemma pairA_of_H1 (u : H1) : IsH1Pair u.val u.grad := by
  refine ⟨u.val_memLp, u.grad_memLp, fun φ hφ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ofReal_test hφ.1 hφ.2
  have := u.weak_derivative _ h1 h2
  simpa only [h3] using this

lemma formA_eq (W : ℝ → ℝ) (t u : H1) :
    formSesq W u.val u.grad t.val t.grad = schrodingerForm W t u := by
  unfold formSesq schrodingerForm
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_) <;>
    simp only [Complex.star_def] <;> ring

lemma l2A_eq (t u : H1) : l2inner u.val t.val = l2Pairing t u := by
  unfold l2inner l2Pairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.star_def]; ring

lemma eigA_to_F {W : ℝ → ℝ} {v : ℝ → ℂ} {E : ℝ} (h : IsNegEigenpair W v E) :
    ∃ u : H1, u.val = v ∧ IsNegativeEigenfunction W (Real.sqrt (-E)) u := by
  obtain ⟨hE, v', hp, heq⟩ := h
  refine ⟨ofPairA hp, rfl, Real.sqrt_pos.2 (by linarith), fun t => ?_⟩
  have := heq t.val t.grad (pairA_of_H1 t)
  rw [← formA_eq, ← l2A_eq, Real.sq_sqrt (by linarith)]
  rw [Complex.ofReal_neg, neg_neg]
  exact this

lemma eigF_to_A {W : ℝ → ℝ} {k : ℝ} {u : H1} (h : IsNegativeEigenfunction W k u) :
    IsNegEigenpair W u.val (-(k ^ 2)) := by
  obtain ⟨hk, heq⟩ := h
  refine ⟨by nlinarith, u.grad, pairA_of_H1 u, fun φ φ' hp => ?_⟩
  have := heq (ofPairA hp)
  rw [← formA_eq, ← l2A_eq] at this
  rw [Complex.ofReal_neg]
  exact this

lemma negA_le (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : negMoment γ W ≤ negativeMoment γ W := by
  unfold negMoment negativeMoment
  refine iSup_le fun n => iSup_le fun v => iSup_le fun E => iSup_le fun ⟨ho, he⟩ => ?_
  choose u hu1 hu2 using fun i => eigA_to_F (he i)
  refine le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le (fun i => Real.sqrt (-E i))
    (le_iSup_of_le ?_ (le_iSup_of_le hu2 (le_of_eq ?_)))))
  · intro i j
    rw [← l2A_eq, hu1 i, hu1 j, ho j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [(he i).1]),
      abs_of_neg (he i).1]

lemma neg_le_A (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : negativeMoment γ W ≤ negMoment γ W := by
  unfold negMoment negativeMoment
  refine iSup_le fun n => iSup_le fun u => iSup_le fun k => iSup_le fun ho => iSup_le fun he => ?_
  refine le_iSup_of_le n (le_iSup_of_le (fun i => (u i).val) (le_iSup_of_le
    (fun i => -(k i ^ 2)) (le_iSup_of_le ⟨fun i j => ?_, fun i => eigF_to_A (he i)⟩
      (le_of_eq ?_))))
  · rw [l2A_eq (u j) (u i), ho j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [termEq (he i).1.le hγ, abs_neg, abs_of_nonneg (sq_nonneg _)]

lemma lowestA_le (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : lowestMoment γ W ≤ oneStateMoment γ W := by
  unfold lowestMoment oneStateMoment
  refine iSup_le fun v => iSup_le fun E => iSup_le fun ⟨hn, he⟩ => ?_
  obtain ⟨u, hu1, hu2⟩ := eigA_to_F he
  refine le_iSup_of_le u (le_iSup_of_le _ (le_iSup_of_le ?_ (le_iSup_of_le hu2 (le_of_eq ?_))))
  · rw [← l2A_eq, hu1]; exact hn
  · rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [he.1]), abs_of_neg he.1]

lemma oneState_le_A (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : oneStateMoment γ W ≤ lowestMoment γ W := by
  unfold lowestMoment oneStateMoment
  refine iSup_le fun u => iSup_le fun k => iSup_le fun hn => iSup_le fun he => ?_
  refine le_iSup_of_le u.val (le_iSup_of_le (-(k ^ 2)) (le_iSup_of_le
    ⟨by rw [l2A_eq]; exact hn, eigF_to_A he⟩ (le_of_eq ?_)))
  rw [termEq he.1.le hγ, abs_neg, abs_of_nonneg (sq_nonneg _)]

lemma potA_eq {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ} (hW0 : ∀ᵐ x ∂volume, 0 ≤ W x) :
    potIntegral γ W = potentialMass γ W := by
  unfold potIntegral potentialMass
  exact lintegral_congr_ae (by
    filter_upwards [hW0] with x hx; exact (ENNReal.ofReal_rpow_of_nonneg hx hγ.le).symm)

lemma mainA_eq (γ : ℝ) (hγ : 0 < γ) : mainConst γ = sharpConstant γ := sharp_eq γ hγ

lemma eqA_eq (γ : ℝ) : eqPotential γ = equalityPotential γ := by
  funext x; simp only [eqPotential, equalityPotential, one_div]

end A

theorem closure_A_main_inequality :
    type_of% @ReaderA.LiebThirring.reading_main_inequality := by
  intro γ hγ₁ hγ₂ W hW
  have hF : Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
  rw [mainA_eq γ (by linarith), potA_eq (by linarith) hF.1]
  exact (negA_le γ (by linarith) W).trans ((sharp_lieb_thirring γ hγ₁ hγ₂).1 W hF)

/-- Shared: `ofReal C ≤ X / mass` at the equality potential, from the frozen equality case. -/
lemma C_le_ratio {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    ENNReal.ofReal (sharpConstant γ) =
      negativeMoment γ (equalityPotential γ) / potentialMass γ (equalityPotential γ) := by
  obtain ⟨-, -, -, hadm, hpos, heq⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  have hfin : potentialMass γ (equalityPotential γ) ≠ ⊤ := by
    rw [(mass_eq_ofReal (by linarith) hadm.1 hadm.2).1]; exact ENNReal.ofReal_ne_top
  rw [heq, ENNReal.mul_div_cancel_right hpos.ne' hfin]

theorem closure_A_constant_optimal :
    type_of% @ReaderA.LiebThirring.reading_constant_optimal := by
  intro γ hγ₁ hγ₂
  obtain ⟨-, hopt, -, hadm, hpos, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [mainA_eq γ (by linarith)]
  apply le_antisymm
  · rw [← hopt]
    refine iSup_le fun W => iSup_le fun hW => iSup_le fun hne => ?_
    have hF : Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
    have hp := mass_pos (γ := γ) (by linarith) hF.1 hW.2.aestronglyMeasurable hne
    rw [potA_eq (by linarith) hF.1]
    refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hF (le_iSup_of_le hp le_rfl)))
    gcongr
    exact negA_le γ (by linarith) W
  · rw [C_le_ratio hγ₁ hγ₂]
    have hadmA : ReaderA.LiebThirring.IsAdmissible γ (equalityPotential γ) :=
      ⟨eqPot_nonneg hγ₁, hadm.2⟩
    refine le_trans ?_ (le_iSup_of_le (equalityPotential γ) (le_iSup_of_le hadmA
      (le_iSup_of_le (not_ae_zero_of_mass_pos (by linarith) hpos) le_rfl)))
    rw [potA_eq (by linarith) hadm.1]
    gcongr
    exact neg_le_A γ (by linarith) _

lemma oneA_eq {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    ReaderA.LiebThirring.oneBoundConst γ = ENNReal.ofReal (sharpConstant γ) := by
  obtain ⟨-, -, hone, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hone]
  apply le_antisymm
  · refine iSup_le fun W => iSup_le fun hW => iSup_le fun hne => ?_
    have hF : Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
    have hp := mass_pos (γ := γ) (by linarith) hF.1 hW.2.aestronglyMeasurable hne
    rw [potA_eq (by linarith) hF.1]
    refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hF (le_iSup_of_le hp le_rfl)))
    gcongr
    exact lowestA_le γ (by linarith) W
  · refine iSup_le fun W => iSup_le fun hW => iSup_le fun hp => ?_
    let Wp : ℝ → ℝ := fun x => max (W x) 0
    have hae : W =ᵐ[volume] Wp := by
      filter_upwards [hW.1] with x hx; exact (max_eq_left hx).symm
    have hadmA : ReaderA.LiebThirring.IsAdmissible γ Wp :=
      ⟨fun x => le_max_right _ _, hW.2.ae_eq hae⟩
    have hp' : 0 < potentialMass γ Wp := by rwa [mass_congr hae] at hp
    rw [oneState_congr hae, mass_congr hae]
    refine le_trans ?_ (le_iSup_of_le Wp (le_iSup_of_le hadmA
      (le_iSup_of_le (not_ae_zero_of_mass_pos (by linarith) hp') le_rfl)))
    rw [potA_eq (by linarith) (Filter.Eventually.of_forall hadmA.1)]
    gcongr
    exact oneState_le_A γ (by linarith) Wp

theorem closure_A_constant_eq_oneBound :
    type_of% @ReaderA.LiebThirring.reading_constant_eq_oneBound := by
  intro γ hγ₁ hγ₂
  rw [oneA_eq hγ₁ hγ₂, mainA_eq γ (by linarith)]

theorem closure_A_equality_attained :
    type_of% @ReaderA.LiebThirring.reading_equality_attained := by
  intro γ hγ₁ hγ₂
  obtain ⟨-, -, -, hadm, hpos, heq⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [eqA_eq, mainA_eq γ (by linarith), potA_eq (by linarith) hadm.1]
  refine ⟨⟨eqPot_nonneg hγ₁, hadm.2⟩, not_ae_zero_of_mass_pos (by linarith) hpos, ?_⟩
  rw [← heq]
  exact le_antisymm (negA_le γ (by linarith) _) (neg_le_A γ (by linarith) _)

theorem closure_A_Lcl_forms : type_of% @ReaderA.LiebThirring.reading_Lcl_forms := by
  intro γ hγ
  exact lcl_eq γ hγ

theorem closure_A_abstract : type_of% @ReaderA.LiebThirring.reading_abstract := by
  intro γ hγ₁ hγ₂
  rw [oneA_eq hγ₁ hγ₂, closure_A_constant_optimal γ hγ₁ hγ₂, mainA_eq γ (by linarith)]
  refine ⟨rfl, fun W hW => ?_⟩
  have := closure_A_main_inequality γ hγ₁ hγ₂ W hW
  rwa [mainA_eq γ (by linarith)] at this

/-! ## 4. Reader B -/

section B
open ReaderB

lemma innerB (f g : L2R) : inner ℂ f g = ∫ x, star ((f : ℝ → ℂ) x) * (g : ℝ → ℂ) x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, Complex.star_def]; ring

/-- A reader-B `L²` class with an `L²` weak derivative is a frozen `H1` element. -/
noncomputable def ofLpB {v w : L2R} (h : WeakDeriv v w) : H1 := ⟨v, w, Lp.memLp v, Lp.memLp w, h⟩

lemma weakB_of_H1 (t : H1) :
    WeakDeriv (MemLp.toLp t.val t.val_memLp) (MemLp.toLp t.grad t.grad_memLp) := by
  intro φ hφ hs
  have e1 : ∫ x, ((MemLp.toLp t.val t.val_memLp : L2R) : ℝ → ℂ) x * deriv φ x =
      ∫ x, t.val x * deriv φ x :=
    integral_congr_ae (by filter_upwards [t.val_memLp.coeFn_toLp] with x hx; rw [hx])
  have e2 : ∫ x, ((MemLp.toLp t.grad t.grad_memLp : L2R) : ℝ → ℂ) x * φ x =
      ∫ x, t.grad x * φ x :=
    integral_congr_ae (by filter_upwards [t.grad_memLp.coeFn_toLp] with x hx; rw [hx])
  rw [e1, e2]; exact t.weak_derivative φ hφ hs

lemma formB_eq (W : ℝ → ℝ) {v w a z : L2R} (hw : WeakDeriv v w) (hz : WeakDeriv a z) :
    inner ℂ w z - ∫ x, (W x : ℂ) * (starRingEnd ℂ) ((v : ℝ → ℂ) x) * (a : ℝ → ℂ) x =
      schrodingerForm W (ofLpB hw) (ofLpB hz) := by
  rw [innerB]; rfl

lemma innerP_eq {v w a z : L2R} (hw : WeakDeriv v w) (hz : WeakDeriv a z) :
    inner ℂ v a = l2Pairing (ofLpB hw) (ofLpB hz) := by
  rw [innerB]; rfl

lemma eigB_to_F {W : ℝ → ℝ} {l : ℝ} {v : L2R} (hl : l < 0) (h : IsEigen W l v) :
    ∃ u : H1, u.val = (v : ℝ → ℂ) ∧ IsNegativeEigenfunction W (Real.sqrt (-l)) u := by
  obtain ⟨w, hw, heq⟩ := h
  refine ⟨ofLpB hw, rfl, Real.sqrt_pos.2 (by linarith), fun t => ?_⟩
  obtain ⟨-, he⟩ := heq _ _ (weakB_of_H1 t)
  rw [formB_eq W hw (weakB_of_H1 t), innerP_eq hw (weakB_of_H1 t)] at he
  have hc := congrArg (starRingEnd ℂ) he
  rw [S_conj, map_mul, P_conj, Complex.conj_ofReal] at hc
  have e1 : schrodingerForm W (ofLpB (weakB_of_H1 t)) (ofLpB hw) = schrodingerForm W t (ofLpB hw) :=
    S_congr t.val_memLp.coeFn_toLp t.grad_memLp.coeFn_toLp (Filter.EventuallyEq.refl _ _)
      (Filter.EventuallyEq.refl _ _)
  have e2 : l2Pairing (ofLpB (weakB_of_H1 t)) (ofLpB hw) = l2Pairing t (ofLpB hw) :=
    P_congr t.val_memLp.coeFn_toLp (Filter.EventuallyEq.refl _ _)
  rw [e1, e2] at hc
  rw [Real.sq_sqrt (by linarith), Complex.ofReal_neg, neg_neg]
  exact hc

lemma eigF_to_B {W : ℝ → ℝ} {k : ℝ} {u : H1} (h : IsNegativeEigenfunction W k u)
    (hint : ∀ a b : H1, Integrable (fun x => (W x : ℂ) * conj (a.val x) * b.val x) volume) :
    IsEigen W (-(k ^ 2)) (MemLp.toLp u.val u.val_memLp) := by
  refine ⟨MemLp.toLp u.grad u.grad_memLp, weakB_of_H1 u, fun a z haz => ⟨?_, ?_⟩⟩
  · refine (hint u (ofLpB haz)).congr ?_
    filter_upwards [u.val_memLp.coeFn_toLp] with x hx
    show (W x : ℂ) * conj (u.val x) * (a : ℝ → ℂ) x =
      (W x : ℂ) * conj ((MemLp.toLp u.val u.val_memLp : L2R) x) * (a : ℝ → ℂ) x
    rw [hx]
  · rw [formB_eq W (weakB_of_H1 u) haz, innerP_eq (weakB_of_H1 u) haz]
    have hc := congrArg (starRingEnd ℂ) (h.2 (ofLpB haz))
    rw [S_conj, map_mul, P_conj, map_neg, Complex.conj_ofReal] at hc
    have e1 : schrodingerForm W (ofLpB (weakB_of_H1 u)) (ofLpB haz) =
        schrodingerForm W u (ofLpB haz) :=
      S_congr u.val_memLp.coeFn_toLp u.grad_memLp.coeFn_toLp (Filter.EventuallyEq.refl _ _)
        (Filter.EventuallyEq.refl _ _)
    have e2 : l2Pairing (ofLpB (weakB_of_H1 u)) (ofLpB haz) = l2Pairing u (ofLpB haz) :=
      P_congr u.val_memLp.coeFn_toLp (Filter.EventuallyEq.refl _ _)
    rw [e1, e2, Complex.ofReal_neg]
    exact hc

lemma TrB_le (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : Tr γ W ≤ negativeMoment γ W := by
  unfold Tr negativeMoment
  refine iSup_le fun n => iSup_le fun v => iSup_le fun l => iSup_le fun ⟨ho, hl⟩ => ?_
  choose u hu1 hu2 using fun i => eigB_to_F (hl i).1 (hl i).2
  refine le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le (fun i => Real.sqrt (-l i))
    (le_iSup_of_le ?_ (le_iSup_of_le hu2 (le_of_eq ?_)))))
  · intro i j
    unfold l2Pairing; rw [hu1 i, hu1 j, ← innerB]
    exact orthonormal_iff_ite.1 ho i j
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [(hl i).1])]

lemma neg_le_TrB (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ)
    (hint : ∀ a b : H1, Integrable (fun x => (W x : ℂ) * conj (a.val x) * b.val x) volume) :
    negativeMoment γ W ≤ Tr γ W := by
  unfold Tr negativeMoment
  refine iSup_le fun n => iSup_le fun u => iSup_le fun k => iSup_le fun ho => iSup_le fun he => ?_
  refine le_iSup_of_le n (le_iSup_of_le (fun i => MemLp.toLp (u i).val (u i).val_memLp)
    (le_iSup_of_le (fun i => -(k i ^ 2)) (le_iSup_of_le ⟨?_, fun i =>
      ⟨neg_lt_zero.2 (pow_pos (he i).1 2), eigF_to_B (he i) hint⟩⟩ (le_of_eq ?_))))
  · rw [orthonormal_iff_ite]; intro i j
    rw [innerB, ← ho i j]; unfold l2Pairing
    exact integral_congr_ae (by
      filter_upwards [(u i).val_memLp.coeFn_toLp, (u j).val_memLp.coeFn_toLp] with x h1 h2
      rw [h1, h2])
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_neg, termEq (he i).1.le hγ]

lemma Tr1B_le (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ) : Tr1 γ W ≤ oneStateMoment γ W := by
  unfold Tr1 oneStateMoment
  refine iSup_le fun l => iSup_le fun v => iSup_le fun ⟨hl, hv, he⟩ => ?_
  obtain ⟨u, hu1, hu2⟩ := eigB_to_F hl he
  have hP : l2Pairing u u = (‖v‖ : ℂ) ^ 2 := by
    unfold l2Pairing; rw [hu1, ← innerB]; exact inner_self_eq_norm_sq_to_K v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine le_iSup_of_le (smulH ((‖v‖⁻¹ : ℝ) : ℂ) u) (le_iSup_of_le _ (le_iSup_of_le ?_
    (le_iSup_of_le (eig_smul hu2 _) (le_of_eq ?_))))
  · rw [P_smul, hP, Complex.star_def, Complex.conj_ofReal]
    have : (‖v‖⁻¹ * ‖v‖⁻¹ * ‖v‖ ^ 2 : ℝ) = 1 := by field_simp
    exact_mod_cast this
  · rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith)]

lemma oneState_le_Tr1B (γ : ℝ) (hγ : 0 ≤ γ) (W : ℝ → ℝ)
    (hint : ∀ a b : H1, Integrable (fun x => (W x : ℂ) * conj (a.val x) * b.val x) volume) :
    oneStateMoment γ W ≤ Tr1 γ W := by
  unfold Tr1 oneStateMoment
  refine iSup_le fun u => iSup_le fun k => iSup_le fun hn => iSup_le fun he => ?_
  have hv : MemLp.toLp u.val u.val_memLp ≠ 0 := by
    intro h0
    have : inner ℂ (MemLp.toLp u.val u.val_memLp) (MemLp.toLp u.val u.val_memLp) =
        l2Pairing u u := by
      rw [innerB]; unfold l2Pairing
      exact integral_congr_ae (by
        filter_upwards [u.val_memLp.coeFn_toLp] with x hx; rw [hx])
    rw [hn, h0, inner_zero_left] at this
    exact zero_ne_one this
  refine le_iSup_of_le (-(k ^ 2)) (le_iSup_of_le (MemLp.toLp u.val u.val_memLp)
    (le_iSup_of_le ⟨neg_lt_zero.2 (pow_pos he.1 2), hv, eigF_to_B he hint⟩ (le_of_eq ?_)))
  rw [neg_neg, termEq he.1.le hγ]

lemma wnorm_eq {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ} (hW : ReaderB.Admissible γ W) :
    ENNReal.ofReal (Wnorm γ W) = potentialMass γ W :=
  (mass_eq_ofReal hγ (Filter.Eventually.of_forall hW.1) hW.2).1.symm

lemma sharp_nonneg {γ : ℝ} (hγ : 1 / 2 < γ) : 0 ≤ sharpConstant γ := by
  unfold sharpConstant semiclassicalConstant
  have h1 := Real.Gamma_pos_of_pos (show 0 < γ + 1 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < γ + 3 / 2 by linarith)
  have h3 : 0 ≤ ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) :=
    Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have h4 := Real.sqrt_nonneg Real.pi
  exact mul_nonneg (mul_nonneg zero_le_two h3)
    (div_nonneg h1.le (mul_nonneg (mul_nonneg zero_le_two h4) h2.le))

lemma CmainB_eq (γ : ℝ) (hγ : 0 < γ) : Cmain γ = sharpConstant γ := sharp_eq γ hγ

lemma eqB_eq (γ : ℝ) : Wopt γ = equalityPotential γ := by
  funext x; simp only [Wopt, equalityPotential, one_div]

lemma hint_eqPot {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) (a b : H1) :
    Integrable (fun x => (equalityPotential γ x : ℂ) * conj (a.val x) * b.val x) volume := by
  obtain ⟨-, -, -, hadm, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  exact int_bounded_W hadm.2.aestronglyMeasurable (eqPot_bdd hγ₁) a b

lemma LoptB_eq {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    Lopt γ = ENNReal.ofReal (sharpConstant γ) := by
  obtain ⟨-, hopt, -, hadm, hpos, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  apply le_antisymm
  · rw [← hopt]
    refine iSup_le fun W => iSup_le fun ⟨hW, hWp⟩ => ?_
    have hF : OAI.SharpLiebThirring.Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
    rw [wnorm_eq (by linarith) hW]
    have hp : 0 < potentialMass γ W := by
      rw [← wnorm_eq (by linarith) hW]; exact ENNReal.ofReal_pos.2 hWp
    refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hF (le_iSup_of_le hp le_rfl)))
    gcongr
    exact TrB_le γ (by linarith) W
  · rw [C_le_ratio hγ₁ hγ₂]
    have hadmB : ReaderB.Admissible γ (equalityPotential γ) := ⟨eqPot_nonneg hγ₁, hadm.2⟩
    have hWp : 0 < Wnorm γ (equalityPotential γ) := by
      rw [← ENNReal.ofReal_pos, wnorm_eq (by linarith) hadmB]; exact hpos
    refine le_trans ?_ (le_iSup_of_le (equalityPotential γ) (le_iSup_of_le ⟨hadmB, hWp⟩ le_rfl))
    rw [wnorm_eq (by linarith) hadmB]
    gcongr
    exact neg_le_TrB γ (by linarith) _ (hint_eqPot hγ₁ hγ₂)

lemma LoneB_le {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    Lone γ ≤ ENNReal.ofReal (sharpConstant γ) := by
  obtain ⟨-, -, hone, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hone]
  refine iSup_le fun W => iSup_le fun ⟨hW, hWp⟩ => ?_
  have hF : OAI.SharpLiebThirring.Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
  rw [wnorm_eq (by linarith) hW]
  have hp : 0 < potentialMass γ W := by
    rw [← wnorm_eq (by linarith) hW]; exact ENNReal.ofReal_pos.2 hWp
  refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hF (le_iSup_of_le hp le_rfl)))
  gcongr
  exact Tr1B_le γ (by linarith) W

/-- Modulo the missing bridge `H1EssBounded`. -/
lemma LoneB_ge (hS : H1EssBounded) {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    ENNReal.ofReal (sharpConstant γ) ≤ Lone γ := by
  obtain ⟨-, -, hone, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hone]
  refine iSup_le fun W => iSup_le fun hW => iSup_le fun hp => ?_
  let Wp : ℝ → ℝ := fun x => max (W x) 0
  have hae : W =ᵐ[volume] Wp := by
    filter_upwards [hW.1] with x hx; exact (max_eq_left hx).symm
  have hadmB : ReaderB.Admissible γ Wp := ⟨fun x => le_max_right _ _, hW.2.ae_eq hae⟩
  have hF : OAI.SharpLiebThirring.Admissible γ Wp :=
    ⟨Filter.Eventually.of_forall hadmB.1, hadmB.2⟩
  have hp' : 0 < potentialMass γ Wp := by rwa [mass_congr hae] at hp
  have hWp : 0 < Wnorm γ Wp := by
    rw [← ENNReal.ofReal_pos, wnorm_eq (by linarith) hadmB]; exact hp'
  rw [oneState_congr hae, mass_congr hae]
  refine le_trans ?_ (le_iSup_of_le Wp (le_iSup_of_le ⟨hadmB, hWp⟩ le_rfl))
  rw [wnorm_eq (by linarith) hadmB]
  gcongr
  exact oneState_le_Tr1B γ (by linarith) Wp (int_W_form hS hγ₁.le hF)

end B

theorem closure_B_main_inequality : type_of% @ReaderB.reading_main_inequality := by
  intro γ h1 h2 W hW
  have hF : Admissible γ W := ⟨Filter.Eventually.of_forall hW.1, hW.2⟩
  rw [ENNReal.ofReal_mul (by rw [CmainB_eq γ (by linarith)]; exact sharp_nonneg h1),
    wnorm_eq (by linarith) hW, CmainB_eq γ (by linarith)]
  exact (TrB_le γ (by linarith) W).trans ((sharp_lieb_thirring γ h1 h2).1 W hF)

theorem closure_B_optimal : type_of% @ReaderB.reading_optimal := by
  intro γ h1 h2
  rw [LoptB_eq h1 h2, CmainB_eq γ (by linarith)]

theorem closure_B_equality_attained : type_of% @ReaderB.reading_equality_attained := by
  intro γ h1 h2
  obtain ⟨-, -, -, hadm, hpos, heq⟩ := sharp_lieb_thirring γ h1 h2
  rw [eqB_eq]
  have hadmB : ReaderB.Admissible γ (equalityPotential γ) := ⟨eqPot_nonneg h1, hadm.2⟩
  refine ⟨hadmB, ?_, ?_⟩
  · rw [← ENNReal.ofReal_pos, wnorm_eq (by linarith) hadmB]; exact hpos
  · rw [ENNReal.ofReal_mul (by rw [CmainB_eq γ (by linarith)]; exact sharp_nonneg h1),
      wnorm_eq (by linarith) hadmB, CmainB_eq γ (by linarith), ← heq]
    exact le_antisymm (TrB_le γ (by linarith) _)
      (neg_le_TrB γ (by linarith) _ (hint_eqPot h1 h2))

theorem closure_B_Lcl_forms : type_of% @ReaderB.reading_Lcl_forms := by
  intro γ h
  exact lcl_eq γ (by linarith)

/-- Reader B's one-bound-state constant, modulo `H1EssBounded` (B's eigenfunctions carry an
integrability conjunct for `W conj(v) u` over all of `H¹`). -/
theorem closure_B_equals_one_bound_state_of (hS : H1EssBounded) :
    type_of% @ReaderB.reading_equals_one_bound_state := by
  intro γ h1 h2
  rw [CmainB_eq γ (by linarith)]
  exact le_antisymm (LoneB_ge hS h1 h2) (LoneB_le h1 h2)

theorem closure_B_abstract_of (hS : H1EssBounded) : type_of% @ReaderB.reading_abstract := by
  intro γ h1 h2
  have hL : ReaderB.Lone γ = ENNReal.ofReal (sharpConstant γ) :=
    le_antisymm (LoneB_le h1 h2) (LoneB_ge hS h1 h2)
  refine ⟨by rw [LoptB_eq h1 h2, hL], fun W hW => ?_⟩
  have := closure_B_main_inequality γ h1 h2 W hW
  rwa [ENNReal.ofReal_mul (by rw [CmainB_eq γ (by linarith)]; exact sharp_nonneg h1),
    CmainB_eq γ (by linarith), ← hL] at this

/-- Unconditional half of B's one-bound-state claim: `L^{(1)} ≤ C`. -/
theorem closure_B_one_bound_le : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 →
    ReaderB.Lone γ ≤ ENNReal.ofReal (ReaderB.Cmain γ) := by
  intro γ h1 h2
  rw [CmainB_eq γ (by linarith)]; exact LoneB_le h1 h2

/-! ## 5. Reader C -/

section C
open ReaderC

def toF (u : ReaderC.H1) : OAI.SharpLiebThirring.H1 :=
  ⟨u.val, u.der, u.memL2, u.memL2der, u.weak⟩

def ofF (u : OAI.SharpLiebThirring.H1) : ReaderC.H1 :=
  ⟨u.val, u.grad, u.val_memLp, u.grad_memLp, u.weak_derivative⟩

lemma bForm_eq (W : ℝ → ℝ) (u φ : ReaderC.H1) :
    bForm W u φ = schrodingerForm W (toF φ) (toF u) := by
  unfold bForm schrodingerForm toF
  congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_) <;>
    simp only [Complex.star_def] <;> ring

lemma ip_eq (u φ : ReaderC.H1) : ip u φ = l2Pairing (toF φ) (toF u) := by
  unfold ip l2Pairing toF
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Complex.star_def]; ring

lemma eigC_to_F {W : ℝ → ℝ} {μ : ℝ} {u : ReaderC.H1} (hμ : μ < 0)
    (h : ∀ φ : ReaderC.H1, bForm W u φ = (μ : ℂ) * ip u φ) :
    IsNegativeEigenfunction W (Real.sqrt (-μ)) (toF u) := by
  refine ⟨Real.sqrt_pos.2 (by linarith), fun t => ?_⟩
  have := h (ofF t)
  rw [bForm_eq, ip_eq] at this
  rw [Real.sq_sqrt (by linarith), Complex.ofReal_neg, neg_neg]
  exact this

lemma sysC_le (γ : ℝ) (hγ : 0 ≤ γ) {W : ℝ → ℝ} {ι : Type} (S : NegEigSystem W ι) :
    ∑' i, ENNReal.ofReal (|S.eval i| ^ γ) ≤ negativeMoment γ W := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let e := s.equivFin
  let idx : Fin s.card → ι := fun j => (e.symm j : ι)
  have hidx : Function.Injective idx := fun a b h => e.symm.injective (Subtype.ext h)
  refine le_iSup_of_le s.card (le_iSup_of_le (fun j => toF (S.efun (idx j)))
    (le_iSup_of_le (fun j => Real.sqrt (-S.eval (idx j))) (le_iSup_of_le ?_ (le_iSup_of_le
      (fun j => eigC_to_F (S.neg _) (S.eig _)) (le_of_eq ?_)))))
  · intro a b
    rw [← ip_eq, S.orth]
    by_cases hab : a = b
    · subst hab; simp
    · have : idx b ≠ idx a := fun h => hab (hidx h).symm
      simp [hab, this]
  · rw [← Finset.sum_coe_sort s,
      ← e.symm.sum_comp (fun i : s => ENNReal.ofReal (|S.eval i| ^ γ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [S.neg (idx j)]),
      abs_of_neg (S.neg (idx j))]

lemma oneC_le (γ : ℝ) (hγ : 0 ≤ γ) {W : ℝ → ℝ} {T : ℝ≥0∞} (hT : OneBoundTerm γ W T) :
    T ≤ oneStateMoment γ W := by
  obtain ⟨ι, S, i, -, rfl⟩ := hT
  classical
  refine le_iSup_of_le (toF (S.efun i)) (le_iSup_of_le _ (le_iSup_of_le ?_
    (le_iSup_of_le (eigC_to_F (S.neg i) (S.eig i)) (le_of_eq ?_))))
  · rw [← ip_eq, S.orth]; simp
  · rw [termEq (Real.sqrt_nonneg _) hγ, Real.sq_sqrt (by linarith [S.neg i]), abs_of_neg (S.neg i)]

lemma momentC_eq {γ : ℝ} (hγ : 0 < γ + 1 / 2) {W : ℝ → ℝ} (hW : WClass γ W) :
    ENNReal.ofReal (momentW γ W) = potentialMass γ W :=
  (mass_eq_ofReal hγ hW.1 hW.2).1.symm

lemma cRHS_eq (γ : ℝ) (hγ : 0 < γ) : cRHS γ = sharpConstant γ := sharp_eq γ hγ

lemma eqC_eq (γ : ℝ) : sechPot γ = equalityPotential γ := by
  funext x; simp only [sechPot, equalityPotential, div_eq_mul_inv, inv_pow]

/-- **Missing bridge (named).** Existence of a complete negative eigen-system in reader C's
sense whose trace sum reaches the frozen supremum (orthonormal bases of the finite-dimensional
negative eigenspaces, assembled over the eigenvalues). -/
def CSystemAt (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (S : NegEigSystem W ι), negativeMoment γ W ≤ ∑' i, ENNReal.ofReal (|S.eval i| ^ γ)

/-- **Missing bridge (named).** A normalised negative eigenfunction at `-k²` forces a complete
system with a lowest eigenvalue `≤ -k²` (existence of the ground state plus `CSystemAt`). -/
def CLowestSystem (γ : ℝ) : Prop :=
  ∀ W : ℝ → ℝ, OAI.SharpLiebThirring.Admissible γ W → ∀ (u : OAI.SharpLiebThirring.H1) (k : ℝ),
    l2Pairing u u = 1 → IsNegativeEigenfunction W k u →
      ∃ (ι : Type) (S : NegEigSystem W ι) (i : ι), (∀ j, S.eval i ≤ S.eval j) ∧
        S.eval i ≤ -(k ^ 2)

lemma LoptC_le {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    Lopt γ ≤ ENNReal.ofReal (sharpConstant γ) := by
  obtain ⟨-, hopt, -, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hopt]
  refine iSup_le fun W => iSup_le fun T => iSup_le fun hW => iSup_le fun hne =>
    iSup_le fun hT => ?_
  obtain ⟨ι, S, rfl⟩ := hT
  have hp := mass_pos (γ := γ) (by linarith) hW.1 hW.2.aestronglyMeasurable hne
  rw [momentC_eq (by linarith) hW]
  refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hW (le_iSup_of_le hp le_rfl)))
  gcongr
  exact sysC_le γ (by linarith) S

lemma LoneC_le {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) :
    Lone γ ≤ ENNReal.ofReal (sharpConstant γ) := by
  obtain ⟨-, -, hone, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hone]
  refine iSup_le fun W => iSup_le fun T => iSup_le fun hW => iSup_le fun hne =>
    iSup_le fun hT => ?_
  have hp := mass_pos (γ := γ) (by linarith) hW.1 hW.2.aestronglyMeasurable hne
  rw [momentC_eq (by linarith) hW]
  refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le hW (le_iSup_of_le hp le_rfl)))
  gcongr
  exact oneC_le γ (by linarith) hT

lemma LoptC_ge {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2)
    (hsys : CSystemAt γ (equalityPotential γ)) :
    ENNReal.ofReal (sharpConstant γ) ≤ Lopt γ := by
  obtain ⟨-, -, -, hadm, hpos, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  obtain ⟨ι, S, hS⟩ := hsys
  rw [C_le_ratio hγ₁ hγ₂]
  refine le_trans ?_ (le_iSup_of_le (equalityPotential γ) (le_iSup_of_le _ (le_iSup_of_le hadm
    (le_iSup_of_le (not_ae_zero_of_mass_pos (by linarith) hpos) (le_iSup_of_le ⟨ι, S, rfl⟩
      le_rfl)))))
  rw [momentC_eq (by linarith) hadm]
  gcongr

lemma LoneC_ge {γ : ℝ} (hγ₁ : 1 / 2 < γ) (hγ₂ : γ < 3 / 2) (hlow : CLowestSystem γ) :
    ENNReal.ofReal (sharpConstant γ) ≤ Lone γ := by
  obtain ⟨-, -, hone, -, -, -⟩ := sharp_lieb_thirring γ hγ₁ hγ₂
  rw [← hone]
  refine iSup_le fun W => iSup_le fun hW => iSup_le fun hp => ?_
  have hne := not_ae_zero_of_mass_pos (γ := γ) (by linarith) hp
  unfold oneStateMoment
  simp only [ENNReal.iSup_div]
  refine iSup_le fun u => iSup_le fun k => iSup_le fun hn => iSup_le fun he => ?_
  obtain ⟨ι, S, i, hmin, hle⟩ := hlow W hW u k hn he
  refine le_trans ?_ (le_iSup_of_le W (le_iSup_of_le (ENNReal.ofReal (|S.eval i| ^ γ))
    (le_iSup_of_le hW (le_iSup_of_le hne (le_iSup_of_le ⟨ι, S, i, hmin, rfl⟩ le_rfl)))))
  rw [momentC_eq (by linarith) hW]
  gcongr
  rw [termEq he.1.le (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (sq_nonneg _) _ (by linarith)
  rw [abs_of_neg (S.neg i)]; linarith

end C

theorem closure_C_main_inequality : type_of% @ReaderC.reading_main_inequality := by
  intro γ hγ W hW T hT
  obtain ⟨ι, S, rfl⟩ := hT
  rw [cRHS_eq γ (by linarith [hγ.1]), momentC_eq (by linarith [hγ.1]) hW]
  exact (sysC_le γ (by linarith [hγ.1]) S).trans ((sharp_lieb_thirring γ hγ.1 hγ.2).1 W hW)

theorem closure_C_lcl_two_forms : type_of% @ReaderC.reading_lcl_two_forms := by
  intro γ hγ
  exact lcl_eq γ (by linarith [hγ.1])

theorem closure_C_form_well_defined_of (hS : H1EssBounded) :
    type_of% @ReaderC.reading_form_well_defined := by
  intro γ hγ W hW u
  refine (int_W_norm hS (by linarith [hγ.1]) hW (toF u) (toF u)).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [toF, sq]

theorem closure_C_constant_optimal_of
    (hsys : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 → CSystemAt γ (equalityPotential γ)) :
    type_of% @ReaderC.reading_constant_optimal := by
  intro γ hγ
  rw [cRHS_eq γ (by linarith [hγ.1])]
  exact le_antisymm (LoptC_le hγ.1 hγ.2) (LoptC_ge hγ.1 hγ.2 (hsys γ hγ.1 hγ.2))

theorem closure_C_constant_equals_one_bound_of
    (hlow : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 → CLowestSystem γ) :
    type_of% @ReaderC.reading_constant_equals_one_bound := by
  intro γ hγ
  rw [cRHS_eq γ (by linarith [hγ.1])]
  exact le_antisymm (LoneC_ge hγ.1 hγ.2 (hlow γ hγ.1 hγ.2)) (LoneC_le hγ.1 hγ.2)

theorem closure_C_abstract_of
    (hsys : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 → CSystemAt γ (equalityPotential γ))
    (hlow : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 → CLowestSystem γ) :
    type_of% @ReaderC.reading_abstract_optimal_is_one_bound := by
  intro γ hγ
  rw [closure_C_constant_optimal_of hsys γ hγ, closure_C_constant_equals_one_bound_of hlow γ hγ]

theorem closure_C_equality_attained_of
    (hsys : ∀ γ : ℝ, 1 / 2 < γ → γ < 3 / 2 → CSystemAt γ (equalityPotential γ)) :
    type_of% @ReaderC.reading_equality_attained := by
  intro γ hγ
  obtain ⟨-, -, -, hadm, -, heq⟩ := sharp_lieb_thirring γ hγ.1 hγ.2
  obtain ⟨ι, S, hS⟩ := hsys γ hγ.1 hγ.2
  rw [eqC_eq]
  refine ⟨hadm, _, ⟨ι, S, rfl⟩, ?_⟩
  rw [cRHS_eq γ (by linarith [hγ.1]), momentC_eq (by linarith [hγ.1]) hadm, ← heq]
  exact le_antisymm (sysC_le γ (by linarith [hγ.1]) S) hS

/-- Unconditional halves for reader C: `L_{γ,1} ≤ C` and `L^{(1)}_{γ,1} ≤ C`. -/
theorem closure_C_upper_bounds : ∀ γ : ℝ, 1 / 2 < γ ∧ γ < 3 / 2 →
    ReaderC.Lopt γ ≤ ENNReal.ofReal (ReaderC.cRHS γ) ∧
      ReaderC.Lone γ ≤ ENNReal.ofReal (ReaderC.cRHS γ) := by
  intro γ hγ
  rw [cRHS_eq γ (by linarith [hγ.1])]
  exact ⟨LoptC_le hγ.1 hγ.2, LoneC_le hγ.1 hγ.2⟩

/-! ## 6. Audit of the frozen statement -/

/-- `sharpConstant` is the printed constant `2((γ-1/2)/(γ+1/2))^{γ-1/2} L^cl_{γ,1}` with the
integral form of `L^cl`. -/
theorem audit_sharpConstant_printed (γ : ℝ) (hγ : 0 < γ) :
    sharpConstant γ = 2 * ((γ - 1 / 2) / (γ + 1 / 2)) ^ (γ - 1 / 2) *
      ((1 / (2 * Real.pi)) * ∫ ξ : ℝ, (max (1 - ξ ^ 2) 0) ^ γ) := (sharp_eq γ hγ).symm

/-- The frozen weak-eigenfunction form never meets Bochner junk, modulo `H1EssBounded`. -/
theorem audit_form_integrable (hS : H1EssBounded) {γ : ℝ} (hγ : 1 / 2 ≤ γ) {W : ℝ → ℝ}
    (hW : Admissible γ W) (a b : H1) :
    Integrable (fun x => (W x : ℂ) * star (a.val x) * b.val x) volume :=
  int_W_form hS hγ hW a b

/-- The frozen `H1` weak-derivative condition is equivalent to the one with real test
functions (so it is the usual `H¹(ℝ)`; its integrands are integrable, `weak_integrands_integrable`). -/
theorem audit_H1_real_tests (v w : ℝ → ℂ) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
    (∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, v x * deriv φ x = -∫ x, w x * φ x) ↔
      ReaderA.LiebThirring.IsWeakDeriv v w := by
  constructor
  · intro h
    exact (pairA_of_H1 ⟨v, w, hv, hw, h⟩).2.2
  · intro h
    exact weak_complex_of_real hv hw (fun φ hφ => h φ hφ)

/-- `oneStateMoment ≤ negativeMoment` and the equality potential has finite positive mass. -/
theorem audit_oneState_and_mass (γ : ℝ) (h1 : 1 / 2 < γ) (h2 : γ < 3 / 2) :
    oneStateMoment γ (equalityPotential γ) ≤ negativeMoment γ (equalityPotential γ) ∧
      0 < potentialMass γ (equalityPotential γ) ∧ potentialMass γ (equalityPotential γ) < ⊤ := by
  obtain ⟨-, -, -, hadm, hpos, -⟩ := sharp_lieb_thirring γ h1 h2
  refine ⟨oneState_le_neg γ _, hpos, ?_⟩
  rw [(mass_eq_ofReal (by linarith) hadm.1 hadm.2).1]; exact ENNReal.ofReal_lt_top

end Frozen

end LTClosure

#print axioms LTClosure.closure_A_main_inequality
#print axioms LTClosure.closure_A_constant_optimal
#print axioms LTClosure.closure_A_constant_eq_oneBound
#print axioms LTClosure.closure_A_equality_attained
#print axioms LTClosure.closure_A_Lcl_forms
#print axioms LTClosure.closure_A_abstract
#print axioms LTClosure.closure_B_main_inequality
#print axioms LTClosure.closure_B_optimal
#print axioms LTClosure.closure_B_equality_attained
#print axioms LTClosure.closure_B_Lcl_forms
#print axioms LTClosure.closure_B_equals_one_bound_state_of
#print axioms LTClosure.closure_B_abstract_of
#print axioms LTClosure.closure_B_one_bound_le
#print axioms LTClosure.closure_C_main_inequality
#print axioms LTClosure.closure_C_lcl_two_forms
#print axioms LTClosure.closure_C_form_well_defined_of
#print axioms LTClosure.closure_C_constant_optimal_of
#print axioms LTClosure.closure_C_constant_equals_one_bound_of
#print axioms LTClosure.closure_C_abstract_of
#print axioms LTClosure.closure_C_equality_attained_of
#print axioms LTClosure.closure_C_upper_bounds
#print axioms LTClosure.audit_sharpConstant_printed
#print axioms LTClosure.audit_form_integrable
#print axioms LTClosure.audit_H1_real_tests
#print axioms LTClosure.audit_oneState_and_mass
