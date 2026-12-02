import Checked.Trust.Reading
import Checked.Trust.SpecAgreement
import Checked.Cosmography.LCDMWitness
import Checked.Cosmography.CPLCoefficients
import Checked.Cosmography.CPLExistence
import Checked.Cosmography.FRCosmo
import Checked.Cosmography.FREta
import Checked.Fidelity.RedshiftCoeffSpecs
import Checked.Records.Findings

/-!
# Reader A's reading of the cosmographic coefficient, headline by headline (run 2026-12-02T2228Z, part 3 of
`runs/2026-12-02T1428Z/README.md`, section Next)

Reader A (run 2026-11-27T0228Z, from memory) wrote a specification of the program's cosmographic coefficient
`cosmoCoeff` (`Checked.Trust.SecondReadingSpecA.CoeffSpecA`): at order two the deceleration parameter q, at every
order from three on the n-th derivative of the scale factor over the scale factor times the n-th power of the
Hubble rate. The program's `cosmoCoeff 2` is minus q, so the program's definition does not meet the reader's
specification (`Checked.Trust.SpecAgreement.not_meets_cosmoCoeff_A`); from order three on the two agree wherever
the scale factor is positive, its derivative non-zero and it is differentiable often enough
(`Checked.Trust.SpecAgreement.pins_cosmoCoeff_A`).

For every headline whose statement writes `cosmoCoeff` itself (and reaches it through no other definition of the
statement), this file settles the reading obligation of `Checked/Trust/Reading.lean`:
* twenty-one headlines write the coefficient only at orders three to six, at a time where the hypotheses give a
  positive scale factor, a positive Hubble rate and enough derivatives (flat ΛCDM, flat CPL, the F(R) model, or de
  Sitter at time zero): the obligation `reading% headline, cosmoCoeff, CoeffSpecA` is proved, so the disagreement
  at order two does not reach them;
* `Checked.Fidelity.cosmoCoeffCore_pins` quantifies over every order, order two included: there the reading is
  false, and its negation is proved (`Checked.Trust.Reading.Fidelity.cosmoCoeffCore_pins.cosmoCoeff_A`): with the
  coefficient read as reader A reads it, the statement "a specification of the defining formula pins the
  coefficient" fails at order two, because the defining formula is the program's sign convention, not reader A's.
-/

namespace Checked.Trust.Reading

open Checked.Cosmography Checked.Cosmography.Aviles Checked.Cosmography.CPL Checked.Cosmography.FRCosmo
  Checked.Trust.SpecAgreement Checked.Trust.SecondReadingSpecA Filter Topology

/-! ## Reader A's specification is met by some coefficient (so no reading below is vacuous) -/

/-- The coefficient reader A describes: q at order two, the program's formula elsewhere. -/
noncomputable def coeffA (n : ℕ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  if n = 2 then -(iteratedDeriv 2 a t) / (a t * (deriv a t / a t) ^ 2)
  else iteratedDeriv n a t / (a t * (deriv a t / a t) ^ n)

lemma coeffA_spec : CoeffSpecA coeffA :=
  ⟨fun _ _ _ _ _ => ite_eq_left_iff.2 fun h => absurd rfl h, fun n hn _ _ _ _ _ => ite_eq_right_iff.2 fun h => by omega⟩

namespace Nonempty

theorem SecondReadingSpecA.CoeffSpecA : spec_nonempty% CoeffSpecA := ⟨coeffA, coeffA_spec⟩

end Nonempty

/-! ## From order three on, reader A's coefficient is the program's -/

/-- Reader A's coefficient equals the program's at order `n ≥ 3` where the scale factor is positive, the Hubble
rate positive and the scale factor `n` times differentiable. -/
lemma eqA {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {n : ℕ} (hn : 3 ≤ n) {a : ℝ → ℝ} {t : ℝ}
    (ha : 0 < a t) (hH : 0 < hubble a t) (hc : ContDiffAt ℝ n a t) : P n a t = cosmoCoeff n a t := by
  refine pins_cosmoCoeff_A P hP n hn a t ha ?_ hc
  intro h0
  rw [hubble, h0, zero_div] at hH
  exact lt_irrefl _ hH

lemma lcdm_pos {Ω : ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (h : IsFlatLCDM Ω a t₀) : 0 < a t₀ ∧ 0 < hubble a t₀ :=
  ⟨h.2.self_of_nhds.1, h.1⟩

lemma cpl_pos {Ω w₀ wₐ : ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (h : IsFlatCPL Ω w₀ wₐ a t₀) :
    0 < a t₀ ∧ 0 < hubble a t₀ :=
  ⟨h.2.self_of_nhds.1, h.1⟩

/-- Orders three to six at a flat ΛCDM time with six derivatives. -/
lemma lcdm_eqs {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {Ω : ℝ} {a : ℝ → ℝ} {t₀ : ℝ}
    (h : IsFlatLCDM Ω a t₀) (hc : ContDiffAt ℝ 6 a t₀) :
    P 3 a t₀ = cosmoCoeff 3 a t₀ ∧ P 4 a t₀ = cosmoCoeff 4 a t₀ ∧ P 5 a t₀ = cosmoCoeff 5 a t₀ ∧
      P 6 a t₀ = cosmoCoeff 6 a t₀ := by
  obtain ⟨ha, hH⟩ := lcdm_pos h
  exact ⟨eqA hP (by norm_num) ha hH (hc.of_le (by norm_num)), eqA hP (by norm_num) ha hH (hc.of_le (by norm_num)),
    eqA hP (by norm_num) ha hH (hc.of_le (by norm_num)), eqA hP (by norm_num) ha hH hc⟩

/-- Orders three to five at a time with a positive scale factor and Hubble rate and five derivatives. -/
lemma five_eqs {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {a : ℝ → ℝ} {t₀ : ℝ}
    (ha : 0 < a t₀) (hH : 0 < hubble a t₀) (hc : ContDiffAt ℝ 5 a t₀) :
    P 3 a t₀ = cosmoCoeff 3 a t₀ ∧ P 4 a t₀ = cosmoCoeff 4 a t₀ ∧ P 5 a t₀ = cosmoCoeff 5 a t₀ :=
  ⟨eqA hP (by norm_num) ha hH (hc.of_le (by norm_num)), eqA hP (by norm_num) ha hH (hc.of_le (by norm_num)),
    eqA hP (by norm_num) ha hH hc⟩

lemma cpl_eqs {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {Ω w₀ wₐ : ℝ} {a : ℝ → ℝ} {t₀ : ℝ}
    (h : IsFlatCPL Ω w₀ wₐ a t₀) (hc : ContDiffAt ℝ 5 a t₀) :
    P 3 a t₀ = cosmoCoeff 3 a t₀ ∧ P 4 a t₀ = cosmoCoeff 4 a t₀ ∧ P 5 a t₀ = cosmoCoeff 5 a t₀ :=
  five_eqs hP (cpl_pos h).1 (cpl_pos h).2 hc

lemma fr_eqs {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {Ω : ℝ} {a F : ℝ → ℝ} {t₀ : ℝ}
    (h : IsFRCosmo Ω a F t₀) :
    P 3 a t₀ = cosmoCoeff 3 a t₀ ∧ P 4 a t₀ = cosmoCoeff 4 a t₀ ∧ P 5 a t₀ = cosmoCoeff 5 a t₀ :=
  five_eqs hP h.pos h.expanding h.smooth_a

/-- De Sitter at time zero (`a = exp`): every order from three on. -/
lemma exp_eq {P : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hP : CoeffSpecA P) {n : ℕ} (hn : 3 ≤ n) :
    P n Real.exp 0 = cosmoCoeff n Real.exp 0 := by
  refine eqA hP hn (Real.exp_pos 0) ?_ Real.contDiff_exp.contDiffAt
  rw [hubble, Real.deriv_exp, div_self (Real.exp_pos 0).ne']
  exact one_pos

/-! ## The readings (the obligation `reading% headline, cosmoCoeff, CoeffSpecA`, proved) -/

theorem Cosmography.Aviles.flatLCDM_coeffs.cosmoCoeff_A :
    reading% Checked.Cosmography.Aviles.flatLCDM_coeffs, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω a t₀ h hc
  obtain ⟨e3, e4, e5, e6⟩ := lcdm_eqs hP h hc
  rw [e3, e4, e5, e6]
  exact Checked.Cosmography.Aviles.flatLCDM_coeffs Ω a t₀ h hc

theorem Cosmography.AvilesWitness.printedL0_false_at.cosmoCoeff_A :
    reading% Checked.Cosmography.AvilesWitness.printedL0_false_at, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω h0 h1 hall
  refine Checked.Cosmography.AvilesWitness.printedL0_false_at h0 h1 fun a t₀ h hc => ?_
  rw [← (lcdm_eqs hP h hc).2.2.1]
  exact hall a t₀ h hc

theorem Cosmography.AvilesWitness.printedM0_false_at.cosmoCoeff_A :
    reading% Checked.Cosmography.AvilesWitness.printedM0_false_at, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω h0 h1 h2 hall
  refine Checked.Cosmography.AvilesWitness.printedM0_false_at h0 h1 h2 fun a t₀ h hc => ?_
  rw [← (lcdm_eqs hP h hc).2.2.2]
  exact hall a t₀ h hc

theorem Cosmography.CPL.flatCPL_coeffs.cosmoCoeff_A :
    reading% Checked.Cosmography.CPL.flatCPL_coeffs, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω w₀ wₐ a t₀ h hc
  obtain ⟨e3, e4, e5⟩ := cpl_eqs hP h hc
  rw [e3, e4, e5]
  exact Checked.Cosmography.CPL.flatCPL_coeffs Ω w₀ wₐ a t₀ h hc

theorem Cosmography.CPL.printedL0_ne.cosmoCoeff_A :
    reading% Checked.Cosmography.CPL.printedL0_ne, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω w₀ wₐ a t₀ h hc hne
  rw [(cpl_eqs hP h hc).2.2]
  exact Checked.Cosmography.CPL.printedL0_ne Ω w₀ wₐ a t₀ h hc hne

theorem Cosmography.CPLExistence.printedL0_false_at.cosmoCoeff_A :
    reading% Checked.Cosmography.CPLExistence.printedL0_false_at, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω w₀ wₐ hne
  obtain ⟨a, h, hc, hl⟩ := Checked.Cosmography.CPLExistence.printedL0_false_at Ω w₀ wₐ hne
  refine ⟨a, h, hc, ?_⟩
  rw [(cpl_eqs hP h hc).2.2]
  exact hl

theorem Cosmography.FRCosmo.fR_values.cosmoCoeff_A :
    reading% Checked.Cosmography.FRCosmo.fR_values, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω a F t₀ h
  obtain ⟨e3, e4, e5⟩ := fr_eqs hP h
  rw [e3, e4, e5]
  exact Checked.Cosmography.FRCosmo.fR_values Ω a F t₀ h

theorem Cosmography.FRCosmo.curv_derivs.cosmoCoeff_A :
    reading% Checked.Cosmography.FRCosmo.curv_derivs, cosmoCoeff, CoeffSpecA := by
  intro P hP a t₀ ha hH hc
  obtain ⟨e3, e4, e5⟩ := five_eqs hP ha hH hc
  rw [e3, e4, e5]
  exact Checked.Cosmography.FRCosmo.curv_derivs a t₀ ha hH hc

theorem Cosmography.FRCosmo.printedF0Mul_false_at.cosmoCoeff_A :
    reading% Checked.Cosmography.FRCosmo.printedF0Mul_false_at, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω h0 h1 hall
  refine Checked.Cosmography.FRCosmo.printedF0Mul_false_at h0 h1 fun a F t₀ h => ?_
  have hh := hall a F t₀ h
  obtain ⟨e3, e4, e5⟩ := fr_eqs hP h
  rwa [e3, e4, e5] at hh

theorem Cosmography.FRCosmo.printedF0_false_at.cosmoCoeff_A :
    reading% Checked.Cosmography.FRCosmo.printedF0_false_at, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω h0 h1 h2 hall
  refine Checked.Cosmography.FRCosmo.printedF0_false_at h0 h1 h2 fun a F t₀ h => ?_
  have hh := hall a F t₀ h
  obtain ⟨e3, e4, e5⟩ := fr_eqs hP h
  rwa [e3, e4, e5] at hh

theorem Cosmography.FREta.eta_ratios.cosmoCoeff_A :
    reading% Checked.Cosmography.FREta.eta_ratios, cosmoCoeff, CoeffSpecA := by
  intro P hP Ω a F t₀ h
  obtain ⟨e3, e4, e5⟩ := fr_eqs hP h
  rw [e3, e4, e5]
  exact Checked.Cosmography.FREta.eta_ratios Ω a F t₀ h

theorem Records.F1_l0.cosmoCoeff_A : reading% Checked.Records.F1_l0, cosmoCoeff, CoeffSpecA := by
  intro P hP a t₀ h hc
  rw [(lcdm_eqs hP h hc).2.2.1]
  exact Checked.Records.F1_l0 a t₀ h hc

theorem Records.F1_m0_agrees.cosmoCoeff_A : reading% Checked.Records.F1_m0_agrees, cosmoCoeff, CoeffSpecA := by
  intro P hP
  obtain ⟨r, hr⟩ := Checked.Records.F1_m0_agrees
  refine ⟨r, hr.1, hr.2.1, hr.2.2.1, fun a t₀ h hc => ?_⟩
  rw [(lcdm_eqs hP h hc).2.2.2]
  exact hr.2.2.2 a t₀ h hc

theorem Records.F2_toy.cosmoCoeff_A : reading% Checked.Records.F2_toy, cosmoCoeff, CoeffSpecA := by
  intro P hP a t₀ h hc
  rw [(cpl_eqs hP h hc).2.2]
  exact Checked.Records.F2_toy a t₀ h hc

theorem Records.F2_error.cosmoCoeff_A : reading% Checked.Records.F2_error, cosmoCoeff, CoeffSpecA := by
  intro P hP w₀ a t₀ h hc
  rw [(cpl_eqs hP h hc).2.2]
  exact Checked.Records.F2_error w₀ a t₀ h hc

theorem Records.F3_D4_LCDM.cosmoCoeff_A : reading% Checked.Records.F3_D4_LCDM, cosmoCoeff, CoeffSpecA := by
  intro P hP a t₀ h hc
  obtain ⟨e3, e4, e5, -⟩ := lcdm_eqs hP h hc
  rw [e3, e4, e5]
  exact Checked.Records.F3_D4_LCDM a t₀ h hc

theorem Records.F4_values.cosmoCoeff_A : reading% Checked.Records.F4_values, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num)]
  exact Checked.Records.F4_values

theorem Records.F5_values.cosmoCoeff_A : reading% Checked.Records.F5_values, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num)]
  exact Checked.Records.F5_values

theorem Records.F6_third.cosmoCoeff_A : reading% Checked.Records.F6_third, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num), exp_eq hP (n := 4) (by norm_num)]
  exact Checked.Records.F6_third

theorem Records.F6_fourth.cosmoCoeff_A : reading% Checked.Records.F6_fourth, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num), exp_eq hP (n := 4) (by norm_num), exp_eq hP (n := 5) (by norm_num)]
  exact Checked.Records.F6_fourth

theorem Records.F7_third.cosmoCoeff_A : reading% Checked.Records.F7_third, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num), exp_eq hP (n := 4) (by norm_num)]
  exact Checked.Records.F7_third

theorem Records.F7_fourth.cosmoCoeff_A : reading% Checked.Records.F7_fourth, cosmoCoeff, CoeffSpecA := by
  intro P hP
  simp only [exp_eq hP (n := 3) (by norm_num), exp_eq hP (n := 4) (by norm_num), exp_eq hP (n := 5) (by norm_num)]
  exact Checked.Records.F7_fourth

/-! ## The refuted reading: the pinning theorem of the defining formula, at order two -/

/-- The program's coefficient at order two for the scale factor `exp` at time zero is one (its `−q` convention). -/
lemma cosmoCoeff_two_exp : cosmoCoeff 2 Real.exp 0 = 1 := by
  have h2 : iteratedDeriv 2 Real.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; simp
  rw [cosmoCoeff, hubble, h2, Real.deriv_exp]
  simp

/-- Reader A's coefficient at order two for `exp` at time zero is minus one (q of de Sitter). -/
lemma coeffA_two_exp : coeffA 2 Real.exp 0 = -1 := by
  have h2 : iteratedDeriv 2 Real.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; simp
  rw [coeffA, ite_eq_left_iff.2 fun h => absurd rfl h, h2, Real.deriv_exp]
  simp

/-- **The reading of `cosmoCoeffCore_pins` with reader A's coefficient is false.** The headline says that any
coefficient meeting the core specification (whose defining formula is the program's sign convention) equals
`cosmoCoeff` at every order; read with a coefficient meeting reader A's specification in place of `cosmoCoeff`,
it fails at order two: the program's coefficient meets the core specification
(`Checked.Fidelity.cosmoCoeff_meets_core`) and is one there for `exp` at time zero, reader A's is minus one. -/
theorem Fidelity.cosmoCoeffCore_pins.cosmoCoeff_A :
    ¬ reading% Checked.Fidelity.cosmoCoeffCore_pins, cosmoCoeff, CoeffSpecA := by
  intro h
  have hc : Checked.Fidelity.CoeffOK 2 Real.exp 0 :=
    ⟨Real.exp_pos 0, Real.contDiff_exp.contDiffAt, by rw [Real.deriv_exp]; exact (Real.exp_pos 0).ne'⟩
  have := h coeffA coeffA_spec cosmoCoeff Checked.Fidelity.cosmoCoeff_meets_core 2 Real.exp 0 hc
  rw [cosmoCoeff_two_exp, coeffA_two_exp] at this
  norm_num at this

end Checked.Trust.Reading
