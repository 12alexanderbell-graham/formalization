import Mathlib
import Readings.BigA
import Readings.BigB
import Readings.BigC
import ComparatorChallenges.ExtendedRiemannHypothesis

/-! # Closure RHGRH: readings `reading_rh`, `reading_grh` (A, B, C) against OpenAI's frozen RH and GRH

Run 2026-12-16T0027Z, target O, families 382–385. Frozen statements (rev d8a83e95f,
`ComparatorChallenges/ExtendedRiemannHypothesis.lean`):
* `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis : RiemannHypothesis` (Mathlib's
  constant: zeros of `riemannZeta` other than `-2(n+1)` and `1` have real part `1/2`);
* `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`: zeros of `LFunction χ`, `χ` primitive, outside
  `Int.cast '' trivialZeros χ` have real part `1/2`.

All three readers state the open-strip forms (`0 < re s < 1`). Both directions are proved for every
reader: frozen ⇒ reading because a strip point is not an integer `≤ 0` (and not `1`); reading ⇒ frozen
because the zeros outside the strip are exactly the trivial ones (Mathlib: nonvanishing on `re ≥ 1`,
functional equations of `ζ` and of primitive `L(χ, ·)`). The `ζ` part is adapted from
`runs/2026-11-27T0628Z/R/closure/Closure.lean` (`zeta_zero_in_strip`), the `L(χ, ·)` part from OpenAI's
`OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean` (lines 160–209,
`gamma_ne_zero` and the off-strip part of `generalized_riemann_hypothesis`, which use Mathlib only). -/

open Complex

namespace TargetO.BigRHGRH

/-! ## Zeros of ζ off the strip -/

/-- Every zero of `riemannZeta` that is not a trivial zero and not the point 1 lies in the open
critical strip. -/
theorem zeta_zero_in_strip {s : ℂ} (hz : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) : 0 < s.re ∧ s.re < 1 := by
  have hlt : s.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz
  refine ⟨?_, hlt⟩
  by_contra hle
  push Not at hle
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, s = 1 - w := ⟨1 - s, by ring⟩
  have hwre : 1 ≤ w.re := by simp at hle; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n hn
    have h2 := congrArg Complex.re hn
    simp at h2
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hw1 : w ≠ 1 := by
    rintro rfl; exact hs0 (by ring)
  have hfe := riemannZeta_one_sub hwn hw1
  rw [hz] at hfe
  have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
  have hG : Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    exact mul_ne_zero two_ne_zero hpi h
  have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
    have h3 : (2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w) * Complex.cos (Real.pi * w / 2)
        * riemannZeta w = 0 := hfe.symm
    have h4 : (2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpow) hG
    rcases mul_eq_zero.mp h3 with h5 | h5
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 h4
      · exact h6
    · exact absurd h5 hzw
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hwk : w = 2 * k + 1 := by
    have h7 : (Real.pi : ℂ) * (w - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact absurd h8 hpi
    · linear_combination h8
  have hkre : (1:ℝ) ≤ 2 * k + 1 := by
    have h2 := congrArg Complex.re hwk; simp at h2; linarith
  have hk0 : 0 ≤ k := by
    have : (0:ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : k ≠ 0 := by
    rintro rfl; apply hs0; rw [hwk]; simp
  apply htriv
  refine ⟨(k - 1).toNat, ?_⟩
  have hkn : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hc : (((k - 1).toNat : ℕ) : ℂ) = ((k : ℂ) - 1) := by
    have h9 := congrArg (fun z : ℤ => (z : ℂ)) hkn
    push_cast at h9
    exact h9
  rw [hc, hwk]; ring

/-- The open-strip form of RH is equivalent to Mathlib's `RiemannHypothesis`. -/
theorem strip_iff_RH :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2) ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv h1
    obtain ⟨h0, h1'⟩ := zeta_zero_in_strip hz htriv h1
    exact h s h0 h1' hz
  · intro h s h0 h1 hz
    refine h s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rintro rfl; simp at h1

/-! ## RH, frozen ⇒ reading -/

theorem rh_closes_A : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis →
    type_of% @ReaderBigA.reading_rh :=
  fun h => strip_iff_RH.mpr h

theorem rh_closes_B : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis →
    type_of% @ReaderBigB.reading_rh :=
  fun h s hz h0 h1 => strip_iff_RH.mpr h s h0 h1 hz

theorem rh_closes_C : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis →
    type_of% @ReaderBigC.reading_rh :=
  fun h => strip_iff_RH.mpr h

/-! ## GRH, frozen ⇒ reading -/

/-- Every trivial zero in OpenAI's sense is a non-positive integer. -/
theorem trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q) {k : ℤ}
    (hk : k ∈ OAI.NumberTheory.GRH.trivialZeros χ) : k ≤ 0 := by
  unfold OAI.NumberTheory.GRH.trivialZeros at hk
  split_ifs at hk <;> obtain ⟨n, rfl⟩ := hk <;> omega

/-- A point with positive real part is not a trivial zero. -/
theorem not_trivial_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (h0 : 0 < s.re) :
    s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
  rintro ⟨k, hk, rfl⟩
  have h := trivialZeros_nonpos χ hk
  rw [Complex.intCast_re] at h0
  have : (k : ℝ) ≤ 0 := by exact_mod_cast h
  linarith

theorem grh_closes_A : type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis →
    type_of% @ReaderBigA.reading_grh :=
  fun h N _ χ hχ s h0 _ hz => h N χ hχ s hz (not_trivial_of_re_pos χ h0)

theorem grh_closes_B : type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis →
    type_of% @ReaderBigB.reading_grh :=
  fun h N _ χ hχ s hz h0 _ => h N χ hχ s hz (not_trivial_of_re_pos χ h0)

theorem grh_closes_C : type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis →
    type_of% @ReaderBigC.reading_grh :=
  fun h N _ χ hχ s h0 _ hz => h N χ hχ s hz (not_trivial_of_re_pos χ h0)

/-! ## RH, reading ⇒ frozen -/

theorem rh_A_frozen : type_of% @ReaderBigA.reading_rh →
    type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis :=
  fun h => strip_iff_RH.mp h

theorem rh_B_frozen : type_of% @ReaderBigB.reading_rh →
    type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis :=
  fun h => strip_iff_RH.mp fun s h0 h1 hz => h s hz h0 h1

theorem rh_C_frozen : type_of% @ReaderBigC.reading_rh →
    type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis :=
  fun h => strip_iff_RH.mp h

/-! ## GRH, reading ⇒ frozen -/

/-- The gamma factor of `χ` (modulus `≠ 1`) does not vanish off OpenAI's trivial zeros.
Copied from OpenAI's private lemma `GRH.gamma_ne_zero`
(`OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`, line 160). -/
theorem gamma_ne_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hq : q ≠ 1) {s : ℂ}
    (hnt : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  intro h
  apply hnt
  unfold OAI.NumberTheory.GRH.trivialZeros
  rw [ite_eq_right hq]
  by_cases ho : χ.Odd
  · rw [ite_eq_left ho]
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((ho.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [eq_sub_iff_add_eq.mpr hn, neg_mul]
  · rw [ite_eq_right ho]
    have he := χ.even_or_odd.resolve_right ho
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((he.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [hn, neg_mul]

/-- The primitive open-strip form (the shape shared by all three readers) implies OpenAI's GRH. -/
theorem frozen_grh_of_strip
    (H : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis := by
  intro q _ χ hχ s hs hs_nontrivial
  by_cases hq : q = 1
  · subst hq
    have hz : riemannZeta s = 0 := by rwa [DirichletCharacter.LFunction_modOne_eq] at hs
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      apply hs_nontrivial
      simp only [OAI.NumberTheory.GRH.trivialZeros, ite_true]
      exact ⟨_, ⟨n, rfl⟩, by push_cast; rfl⟩
    have h1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    obtain ⟨h0, h1'⟩ := zeta_zero_in_strip hz htriv h1
    exact H 1 χ hχ s h0 h1' hs
  have hne : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
    exact hq hχ.symm
  have h1 : s.re < 1 :=
    lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hne) h hs
  -- Off-strip part of OpenAI's proof (FormalConjectures.lean, lines 196–206).
  have h0 : 0 < s.re := by
    by_contra! h
    have hi : χ⁻¹.IsPrimitive := (DirichletCharacter.conductor_inv χ).trans hχ
    apply (χ⁻¹).LFunction_ne_zero_of_one_le_re (.inl (inv_ne_one.mpr hne))
      (show 1 ≤ (1 - s).re by simpa)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inr hq),
      hi.completedLFunction_one_sub, inv_inv]
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inr hq),
      div_eq_zero_iff] at hs
    rw [hs.resolve_right (gamma_ne_zero hq hs_nontrivial), mul_zero, zero_div]
  exact H q χ hχ s h0 h1 hs

theorem grh_A_frozen : type_of% @ReaderBigA.reading_grh →
    type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis :=
  fun h => frozen_grh_of_strip h

theorem grh_B_frozen : type_of% @ReaderBigB.reading_grh →
    type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis :=
  fun h => frozen_grh_of_strip fun N _ χ hχ s h0 h1 hz => h N χ hχ s hz h0 h1

theorem grh_C_frozen : type_of% @ReaderBigC.reading_grh →
    type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis :=
  fun h => frozen_grh_of_strip h

end TargetO.BigRHGRH

#print axioms TargetO.BigRHGRH.zeta_zero_in_strip
#print axioms TargetO.BigRHGRH.strip_iff_RH
#print axioms TargetO.BigRHGRH.rh_closes_A
#print axioms TargetO.BigRHGRH.rh_closes_B
#print axioms TargetO.BigRHGRH.rh_closes_C
#print axioms TargetO.BigRHGRH.trivialZeros_nonpos
#print axioms TargetO.BigRHGRH.not_trivial_of_re_pos
#print axioms TargetO.BigRHGRH.grh_closes_A
#print axioms TargetO.BigRHGRH.grh_closes_B
#print axioms TargetO.BigRHGRH.grh_closes_C
#print axioms TargetO.BigRHGRH.rh_A_frozen
#print axioms TargetO.BigRHGRH.rh_B_frozen
#print axioms TargetO.BigRHGRH.rh_C_frozen
#print axioms TargetO.BigRHGRH.gamma_ne_zero
#print axioms TargetO.BigRHGRH.frozen_grh_of_strip
#print axioms TargetO.BigRHGRH.grh_A_frozen
#print axioms TargetO.BigRHGRH.grh_B_frozen
#print axioms TargetO.BigRHGRH.grh_C_frozen
