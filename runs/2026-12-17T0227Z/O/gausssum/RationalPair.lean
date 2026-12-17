import Mathlib
import Closure.GaussSumKummer
import OAI.NumberTheory.CubicGram.Jacobi
import OAI.NumberTheory.CubicGram.GaussCharacters
import OAI.NumberTheory.CubicGram.Conjugation

/-! # O127 rational form, step 2 (run 2026-12-17T0227Z): the pair `G(π) + G(π̄)` is a cubic exponential sum.

At a primary prime `π`, with `χ` OpenAI's cubic residue character and `ψ = e(Tr(·/π))` OpenAI's additive character
of `ℤ[ω]/(π)` (`CubicGram/GaussCharacters.lean`):
  `√Nπ · (G(π) + G(π̄)) = ∑_{v mod π} ψ(v³)`.
From the library: `G(π) = (√Nπ)⁻¹ g(χ, ψ)` (`gaussAtPrime_eq_gaussSum`), `G(π̄) = conj G(π)`
(`gaussAtPrime_conjugate`), `χ³ = 1` (`cubicResidueChar_cube`), `χ ≠ 1`, `ψ ≠ 1`. Here: `conj g(χ, ψ) = g(χ², ψ)`
(`χ(-1) = 1`), and Kummer's identity (`Closure.GaussSumKummer`). Next step (not in this file): for prime norm `p`,
`∑_{v mod π} ψ(v³) = S_p` (residues are `0, …, p - 1`; `ψ(n) = e(n·Tr π/p)` and `Tr π ≡ π̄` is a cube mod `π`
because `χ_π(π̄) = 1` by `cubic_reciprocity_conjugate` and `cubicSymbolAtPrime_conjugate`). -/

namespace GaussSumRational

open OAI.CubicFirstMoment (Eisenstein primaryPrime Residues gaussAtPrime conjugate residueAddChar
  cubicResidueChar gaussAtPrime_conjugate gaussAtPrime_eq_gaussSum cubicResidueChar_cube cubicResidueChar_ne_one
  residueAddChar_ne_one modulus)

theorem star_cube_root {z : ℂ} (hz : z ^ 3 = 1) : star z = z ^ 2 := by
  have hn : ‖z‖ = 1 := by
    have h := congrArg (‖·‖) hz
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) three_ne_zero).mp h
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hinv : star z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  rw [hinv]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hz])

theorem star_gaussSum {F : Type*} [Field F] [Fintype F] (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1)
    (ψ : AddChar F ℂ) : star (gaussSum χ ψ) = gaussSum (χ ^ 2) ψ := by
  have hχv : ∀ v : F, star (χ v) = (χ ^ 2) v := by
    intro v
    rw [MulChar.pow_apply' χ two_ne_zero]
    by_cases hv : v = 0
    · subst hv; simp [MulChar.map_zero]
    · apply star_cube_root
      rw [← MulChar.pow_apply' χ three_ne_zero, hχ3, MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)]
  have hψv : ∀ v : F, star (ψ v) = ψ (-v) := fun v => (AddChar.map_neg_eq_conj ψ v).symm
  have hm1 : (χ ^ 2) (-1) = 1 := by
    rw [MulChar.pow_apply' χ two_ne_zero, ← map_pow, neg_one_sq, map_one]
  unfold gaussSum
  rw [star_sum]
  simp_rw [star_mul', hχv, hψv]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ (fun v => ?_)
  simp only [Equiv.neg_apply]
  rw [show (χ ^ 2) (-v) = (χ ^ 2) v by rw [show -v = (-1) * v by ring, map_mul, hm1, one_mul]]

theorem pair_sum {p : Eisenstein} (hp : primaryPrime p) [Fintype (Residues p)] :
    (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) * (gaussAtPrime p + gaussAtPrime (conjugate p)) =
      ∑ v : Residues p, residueAddChar p hp.2.ne_zero (v ^ 3) := by
  classical
  have : (modulus p).IsPrime := (Ideal.span_singleton_prime hp.2.ne_zero).mpr hp.2
  let : Field (Residues p) := Fintype.fieldOfDomain _
  have hnorm : 0 < OAI.CubicFirstMoment.norm p := by
    unfold OAI.CubicFirstMoment.norm
    exact Complex.normSq_pos.mpr (fun h => hp.2.ne_zero (Subtype.ext h))
  have hs : (Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hnorm).ne'
  rw [gaussAtPrime_conjugate hp, gaussAtPrime_eq_gaussSum hp, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_gaussSum _ (cubicResidueChar_cube hp), ← mul_add, ← mul_assoc, mul_inv_cancel₀ hs, one_mul,
    KummerCube.sum_cube _ (cubicResidueChar_cube hp) (cubicResidueChar_ne_one hp) _ (residueAddChar_ne_one hp)]

end GaussSumRational

#print axioms GaussSumRational.pair_sum
