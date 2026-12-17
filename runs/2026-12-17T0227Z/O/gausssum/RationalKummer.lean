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

theorem mk_int_eq_zero (n : ℤ) :
    Ideal.Quotient.mk (modulus π) (n : 𝔼) = 0 ↔ (normNat π : ℤ) ∣ n := by
  rw [Ideal.Quotient.eq_zero_iff_mem, OAI.CubicFirstMoment.modulus, Ideal.mem_span_singleton]
  exact dvd_int_iff hn n

/-- **Step 3.** The residue sum `∑_{v mod π} ψ(v³)` is Kummer's sum `∑_{x < p} e(x³/p)`. -/
theorem residue_sum_eq_kummer [Fintype (Residues π)] :
    ∑ v : Residues π, residueAddChar π hp.2.ne_zero (v ^ 3) = kummer (normNat π) := by
  classical
  set p := normNat π with hpdef
  set mk := Ideal.Quotient.mk (modulus π)
  set ψ := residueAddChar π hp.2.ne_zero
  set χ := cubicResidueChar π hp
  have : (modulus π).IsPrime := (Ideal.span_singleton_prime hp.2.ne_zero).mpr hp.2
  have hmax : (modulus π).IsMaximal := this.isMaximal (by
    rw [Ne, OAI.CubicFirstMoment.modulus, Ideal.span_singleton_eq_bot]; exact hp.2.ne_zero)
  let _ : Field (Residues π) := Ideal.Quotient.field (modulus π)
  obtain ⟨t, ht⟩ := exists_trace hp hn
  -- `p ∤ t`
  have hmkpi : mk π = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, OAI.CubicFirstMoment.modulus]; exact Ideal.mem_span_singleton_self π
  have hmkt : mk (t : 𝔼) = mk (conjugate π) := by rw [ht, map_add, hmkpi, zero_add]
  have htp : ¬ (p : ℤ) ∣ t := by
    intro h
    have h1 : π ∣ (t : 𝔼) := (dvd_int_iff hn t).mpr h
    apply not_dvd_conj hp hn
    have : conjugate π = (t : 𝔼) - π := by rw [ht]; ring
    rw [this]; exact dvd_sub h1 dvd_rfl
  -- Bezout: `u t + k p = 1`
  have hcop : IsCoprime t (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    have : Nat.Coprime p t.natAbs := (Nat.Prime.coprime_iff_not_dvd hn).mpr (fun h => htp (Int.natCast_dvd.mpr h))
    simpa [Int.gcd] using this
  obtain ⟨u, k, huk⟩ := hcop
  -- `χ(u) = 1`
  have hχt : χ (mk (t : 𝔼)) = 1 := by
    rw [hmkt, OAI.CubicFirstMoment.cubicResidueChar_mk]; exact symbol_conj_eq_one hp hn
  have hmkp : mk ((p : ℤ) : 𝔼) = 0 := (mk_int_eq_zero hp hn _).mpr dvd_rfl
  have hut : mk (u : 𝔼) * mk (t : 𝔼) = 1 := by
    rw [← map_mul, ← Int.cast_mul, show u * t = 1 - k * p by linarith, Int.cast_sub, Int.cast_mul, map_sub,
      map_mul, hmkp, mul_zero, sub_zero, Int.cast_one, map_one]
  have hχu : χ (mk (u : 𝔼)) = 1 := by
    have := congrArg χ hut
    rw [map_mul, hχt, mul_one, map_one] at this
    exact this
  have hu0 : mk (u : 𝔼) ≠ 0 := by
    intro h0; rw [h0, MulChar.map_zero] at hχu; exact zero_ne_one hχu
  -- a cube root `w` of `u`
  obtain ⟨w, hw⟩ : ∃ w : Residues π, w ^ 3 = mk (u : 𝔼) := by
    have hc := KummerCube.card_cube_eq χ (OAI.CubicFirstMoment.cubicResidueChar_cube hp)
      (OAI.CubicFirstMoment.cubicResidueChar_ne_one hp) (mk (u : 𝔼))
    rw [KummerCube.acount, if_neg hu0, if_pos hχu] at hc
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hc]; norm_num)
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  have hw0 : w ≠ 0 := by rintro rfl; apply hu0; rw [← hw]; ring
  -- residues `0, …, p - 1`
  have hcard : Fintype.card (Fin p) = Fintype.card (Residues π) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, OAI.CubicFirstMoment.residues_card hp.2.ne_zero]
  let g : Fin p → Residues π := fun x => mk (((x : ℕ) : ℤ) : 𝔼)
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x y hxy => ?_, hcard⟩
    have h0 : mk ((((x : ℕ) : ℤ) - ((y : ℕ) : ℤ) : ℤ) : 𝔼) = 0 := by
      rw [Int.cast_sub, map_sub]; exact sub_eq_zero.mpr hxy
    have hd := (mk_int_eq_zero hp hn _).mp h0
    have hlt : |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| < (p : ℤ) := by
      have := x.isLt; have := y.isLt; rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    exact Fin.ext (by omega)
  -- the sum
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
  have hterm : ∀ x : ℕ, ex (((x : ℂ) ^ 3) / p) = ψ (mk (u : 𝔼) * (mk ((x : ℤ) : 𝔼)) ^ 3) := by
    intro x
    rw [← map_pow, ← map_mul, ← Int.cast_pow, ← Int.cast_mul, OAI.CubicFirstMoment.residueAddChar_mk,
      phase_int hp hn _ t ht]
    have : ((u * (x : ℤ) ^ 3 : ℤ) : ℂ) * (t : ℂ) / (p : ℂ) =
        ((x : ℂ) ^ 3) / p + ((-(k * (x : ℤ) ^ 3) : ℤ) : ℂ) := by
      have huk' : (u : ℂ) * t = 1 - k * p := by
        have := congrArg (fun z : ℤ => (z : ℂ)) huk; push_cast at this; linear_combination this
      field_simp
      push_cast
      linear_combination (x : ℂ) ^ 3 * huk'
    rw [this, ex_add_int]
  unfold kummer
  rw [← Fin.sum_univ_eq_sum_range (fun x => ex (((x : ℂ) ^ 3) / p))]
  simp_rw [hterm]
  rw [Fintype.sum_bijective g hg (fun x => ψ (mk (u : 𝔼) * (mk ((x : ℕ) : ℤ) : Residues π) ^ 3))
    (fun v => ψ (mk (u : 𝔼) * v ^ 3)) (fun _ => rfl)]
  rw [← hw]
  refine (Fintype.sum_bijective (fun v => w * v) (mulLeft_bijective₀ w hw0) _ _ (fun v => ?_)).symm
  ring_nf

end

end GaussSumRational

#print axioms GaussSumRational.residue_sum_eq_kummer
#print axioms GaussSumRational.symbol_conj_eq_one
#print axioms GaussSumRational.phase_int
#print axioms GaussSumRational.dvd_int_iff
