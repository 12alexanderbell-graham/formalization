import Mathlib
import Closure.GaussSumKummer
import Closure.GaussSumRationalPair
import OAI.NumberTheory.CubicGram.Reciprocity
import OAI.NumberTheory.CubicMoment.Estimates.PrimaryPrimePNTProofCounting

/-! # O127 rational form, step 3 (run 2026-12-17T0227Z): the residue sum is Kummer's sum.

For a primary prime `π` of prime norm `p`, with `ψ = e(Tr(·/π))` on `ℤ[ω]/(π)`:
  `∑_{v mod π} ψ(v³) = ∑_{x < p} e(x³/p) = S_p`.
* `0, …, p - 1` represent `ℤ[ω]/(π)` (`π ∣ n ⇒ p ∣ n` for `n ∈ ℤ`, by norms; `p` residues);
* `ψ(n) = e(n t/p)` for `n ∈ ℤ`, `t = π + π̄ = Tr π ∈ ℤ`;
* `t ≡ π̄` is a nonzero cube mod `π`: `χ_π(π̄)` is real (cubic reciprocity at `π, π̄` and conjugation, OpenAI's
  `cubic_reciprocity_conjugate`, `cubicSymbolAtPrime_conjugate`), a cube root of unity, so `1`; hence `t⁻¹ ≡ w³`
  and `x ↦ w x` turns `∑ e(x³/p) = ∑ ψ(t⁻¹ x³)` into `∑ ψ(v³)`. -/

namespace GaussSumRational

open OAI.CubicFirstMoment (Eisenstein primaryPrime Residues conjugate residueAddChar cubicResidueChar
  cubicSymbolAtPrime additivePhase modulus normNat)

local notation "𝔼" => OAI.CubicFirstMoment.Eisenstein

/-- `e(z) = exp(2πiz)`. -/
noncomputable def ex (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

theorem ex_add_int (z : ℂ) (k : ℤ) : ex (z + k) = ex z := by
  unfold ex
  rw [mul_add, Complex.exp_add, mul_comm (2 * Real.pi * Complex.I) (k : ℂ)]
  rw [show (k : ℂ) * (2 * Real.pi * Complex.I) = k * (2 * Real.pi * Complex.I) from rfl,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Kummer's sum in exponential form. -/
noncomputable def kummer (p : ℕ) : ℂ := ∑ x ∈ Finset.range p, ex (((x : ℂ) ^ 3) / p)

section
variable {π : 𝔼} (hp : primaryPrime π) (hn : (normNat π).Prime)
include hp hn

theorem coe_ne_zero : (π : ℂ) ≠ 0 := fun h => hp.2.ne_zero (Subtype.ext h)

theorem mul_star_eq : (π : ℂ) * star (π : ℂ) = (normNat π : ℂ) := by
  rw [show star (π : ℂ) = (starRingEnd ℂ) (π : ℂ) from rfl, Complex.mul_conj,
    show ((normNat π : ℕ) : ℂ) = ((normNat π : ℝ) : ℂ) by push_cast; rfl, OAI.CubicFirstMoment.normNat_cast]
  rfl

omit hp in
theorem dvd_int_iff (n : ℤ) : π ∣ (n : 𝔼) ↔ (normNat π : ℤ) ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg normNat hc
    rw [OAI.CubicFirstMoment.normNat_mul, OAI.CubicFirstMoment.normNat_intCast] at h
    have : normNat π ∣ n.natAbs ^ 2 := ⟨normNat c, h⟩
    exact Int.natCast_dvd.mpr (hn.dvd_of_dvd_pow this)
  · rintro ⟨k, rfl⟩
    refine ⟨conjugate π * k, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, OAI.CubicFirstMoment.normNat_cast_eq_mul_conjugate, mul_assoc]

/-- The trace `π + π̄` as an integer. -/
theorem exists_trace : ∃ t : ℤ, (t : 𝔼) = π + conjugate π := by
  obtain ⟨t, ht⟩ := OAI.CubicFirstMoment.trace_integral π
  refine ⟨t, Subtype.ext ?_⟩
  simp only [AddMemClass.coe_add, SubringClass.coe_intCast, OAI.CubicFirstMoment.conjugate_coe]
  exact ht.symm

theorem phase_int (n t : ℤ) (ht : (t : 𝔼) = π + conjugate π) :
    additivePhase π (n : 𝔼) = ex ((n : ℂ) * t / (normNat π : ℂ)) := by
  unfold additivePhase ex
  have h0 := coe_ne_zero hp hn
  have hs : star (π : ℂ) ≠ 0 := by rw [star_ne_zero]; exact h0
  have htc : (t : ℂ) = (π : ℂ) + star (π : ℂ) := by
    have := congrArg (fun z : 𝔼 => (z : ℂ)) ht
    simpa using this
  congr 1
  rw [← mul_star_eq hp hn, htc]
  simp only [SubringClass.coe_intCast, star_div₀, star_intCast]
  field_simp
  ring

theorem not_dvd_conj : ¬ π ∣ conjugate π := by
  intro h
  have hpc := OAI.CubicFirstMoment.primaryPrime_conjugate hp
  have hassoc : Associated π (conjugate π) := hp.2.associated_of_dvd hpc.2 h
  exact OAI.CubicFirstMoment.primaryPrime_ne_conjugate_of_prime_norm hn
    (OAI.CubicFirstMoment.primary_associated_eq hp.1 hpc.1 hassoc)

theorem symbol_conj_eq_one : cubicSymbolAtPrime π (conjugate π) = 1 := by
  set z := cubicSymbolAtPrime π (conjugate π) with hz
  have hrec := OAI.CubicFirstMoment.cubic_reciprocity_conjugate hp
  have hconj := OAI.CubicFirstMoment.cubicSymbolAtPrime_conjugate hp (conjugate π)
  rw [OAI.CubicFirstMoment.conjugate_conjugate, hrec] at hconj
  -- `z` is a value of the cubic residue character at a unit, hence a cube root of unity
  have : (modulus π).IsPrime := (Ideal.span_singleton_prime hp.2.ne_zero).mpr hp.2
  have hu : Ideal.Quotient.mk (modulus π) (conjugate π) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, OAI.CubicFirstMoment.modulus, Ideal.mem_span_singleton]
    exact not_dvd_conj hp hn
  have h3 : z ^ 3 = 1 := by
    rw [hz, ← OAI.CubicFirstMoment.cubicResidueChar_mk π hp, ← MulChar.pow_apply' _ three_ne_zero,
      OAI.CubicFirstMoment.cubicResidueChar_cube hp]
    have hmax : (modulus π).IsMaximal := this.isMaximal (by
      rw [Ne, OAI.CubicFirstMoment.modulus, Ideal.span_singleton_eq_bot]; exact hp.2.ne_zero)
    let : Field (Residues π) := Ideal.Quotient.field (modulus π)
    exact MulChar.one_apply (by exact isUnit_iff_ne_zero.mpr hu)
  have hstar := star_cube_root h3
  rw [← hconj] at hstar
  -- z = z², z ≠ 0
  have hz0 : z ≠ 0 := by rintro h0; rw [h0] at h3; norm_num at h3
  have : z * (z - 1) = 0 := by rw [mul_sub, ← sq, ← hstar]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hz0
  · exact sub_eq_zero.mp h

end

end GaussSumRational

#print axioms GaussSumRational.symbol_conj_eq_one
#print axioms GaussSumRational.phase_int
#print axioms GaussSumRational.dvd_int_iff
