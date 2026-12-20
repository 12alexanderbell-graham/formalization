import Mathlib
import Closure.BSDPointCount
import Closure.BSDLocalFactor
import Closure.BSDCount
import Closure.BSDAnalytic
import OAI.NumberTheory.EllipticRank.Statement
/-!
# OpenAI's local factors: equal to reader A's at good primes, harmless at the others
(run 2026-12-20T1227Z; row O176)

* `localFactor_good`: at a prime `q ∤ 2Δ_W` of an integral model `W` of `E`, OpenAI's `EllipticRank.localFactor E s q`
  is reader A's `(1 - a_q q^{-s} + q^{1-2s})⁻¹` with `a_q = q - N_q`.
* `redPair_cases`: over a finite field, OpenAI's `redPair` is `(a, #k)` with `|a| ≤ #k`, or `(a, 0)` with `|a| ≤ 1`.
  Hence every local polynomial `P_q` satisfies `P_q(q^{-s}) ≠ 0` for `Re s > 3/2` (`eval_ne_zero_of_re`) and
  `P_q(q^{-1}) ≠ 0` (`eval_one_ne_zero`), with no Hasse bound.
-/
namespace BSDClosure
open WeierstrassCurve Polynomial OAI.NumberTheory.Transcendence.Modularity

theorem redPair_cases {k : Type} [Field k] [Fintype k] (V : WeierstrassCurve k) :
    ((EC.redPair V).2 = Nat.card k ∧ |(EC.redPair V).1| ≤ Nat.card k) ∨
      ((EC.redPair V).2 = 0 ∧ |(EC.redPair V).1| ≤ 1) := by
  unfold EC.redPair
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, abs_trace_le V.toAffine h1⟩
  · exact Or.inr ⟨rfl, by simp⟩
  · exact Or.inr ⟨rfl, by simp⟩
  · exact Or.inr ⟨rfl, by simp⟩

/-- The local polynomial of any curve over `ℚ_[q]` has the shape of `redPair_cases` with `#k = q`. -/
theorem localPolynomial_shape (q : ℕ) [Fact q.Prime] (E : WeierstrassCurve ℚ_[q]) :
    ∃ a b : ℤ, localPolynomial ℤ_[q] E = 1 - C a * X + C b * X ^ 2 ∧
      ((b = q ∧ |a| ≤ q) ∨ (b = 0 ∧ |a| ≤ 1)) := by
  refine ⟨_, _, EC.localPolynomial_eq ℤ_[q] E, ?_⟩
  have hk : IsLocalRing.ResidueField ℤ_[q] ≃+* ZMod q := PadicInt.residueField
  have : Fintype (IsLocalRing.ResidueField ℤ_[q]) := Fintype.ofEquiv _ hk.symm.toEquiv
  have h := redPair_cases ((EC.model ℤ_[q] E).map (IsLocalRing.residue ℤ_[q]))
  rw [card_residueField] at h
  exact h

theorem eval_quad (a b : ℤ) (z : ℂ) :
    (1 - C a * X + C b * X ^ 2 : ℤ[X]).eval₂ (Int.castRingHom ℂ) z = 1 - a * z + b * z ^ 2 := by
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_X_pow, eval₂_one, Int.coe_castRingHom]

theorem norm_cpow_neg (q : ℕ) (hq : 0 < q) (s : ℂ) : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hq, Complex.neg_re]

/-- `P(q^{-s}) ≠ 0` for `Re s > 3/2`. -/
theorem eval_ne_zero_of_re (q : ℕ) (hq : 2 ≤ q) (a b : ℤ) (hab : (b = q ∧ |a| ≤ q) ∨ (b = 0 ∧ |a| ≤ 1))
    (s : ℂ) (hs : 3 / 2 < s.re) :
    (1 - C a * X + C b * X ^ 2 : ℤ[X]).eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-s)) ≠ 0 := by
  rw [eval_quad]
  set z := (q : ℂ) ^ (-s)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hz : ‖z‖ ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [norm_cpow_neg q (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  -- q^{-3/2} * q ≤ 1/√2 < 3/4 and (q^{-3/2})² * q ≤ 1/4
  have h32 : (q : ℝ) ^ (-(3 / 2 : ℝ)) * q = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hq0.le]
    conv_lhs => rhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq0]; norm_num
  have hsqrt : (141 / 100 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
    have h22 : (141 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hA : ‖z‖ * q ≤ 100 / 141 := by
    calc ‖z‖ * q ≤ (q : ℝ) ^ (-(3 / 2 : ℝ)) * q := by gcongr
      _ = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := h32
      _ ≤ (141 / 100 : ℝ)⁻¹ := by gcongr
      _ = 100 / 141 := by norm_num
  have hz1 : ‖z‖ ≤ 50 / 141 := by
    have : ‖z‖ * 2 ≤ ‖z‖ * q := by gcongr; exact_mod_cast hq
    linarith
  intro h0
  have key : (1 : ℝ) ≤ |(a : ℝ)| * ‖z‖ + |(b : ℝ)| * ‖z‖ ^ 2 := by
    have : (1 : ℂ) = a * z - b * z ^ 2 := by linear_combination h0
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖(a : ℂ) * z - b * z ^ 2‖ := by rw [← this]
      _ ≤ ‖(a : ℂ) * z‖ + ‖(b : ℂ) * z ^ 2‖ := norm_sub_le _ _
      _ = |(a : ℝ)| * ‖z‖ + |(b : ℝ)| * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow]; simp [Complex.norm_intCast]
  rcases hab with ⟨hb, ha⟩ | ⟨hb, ha⟩
  · have ha' : |(a : ℝ)| ≤ q := by exact_mod_cast ha
    have hb' : |(b : ℝ)| = q := by rw [hb]; simp
    rw [hb'] at key
    have e1 : |(a : ℝ)| * ‖z‖ ≤ 100 / 141 := by
      calc |(a : ℝ)| * ‖z‖ ≤ q * ‖z‖ := by gcongr
        _ ≤ 100 / 141 := by linarith
    have e2 : (q : ℝ) * ‖z‖ ^ 2 ≤ 100 / 141 * (50 / 141) := by
      calc (q : ℝ) * ‖z‖ ^ 2 = (‖z‖ * q) * ‖z‖ := by ring
        _ ≤ 100 / 141 * (50 / 141) := by gcongr
    linarith
  · have ha' : |(a : ℝ)| ≤ 1 := by exact_mod_cast ha
    rw [hb] at key; simp at key
    have : |(a : ℝ)| * ‖z‖ ≤ 50 / 141 := by
      calc |(a : ℝ)| * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ ≤ 50 / 141 := by linarith
    linarith

/-- `P(q^{-1}) ≠ 0`. -/
theorem eval_one_ne_zero (q : ℕ) (hq : 2 ≤ q) (a b : ℤ) (hab : (b = q ∧ |a| ≤ q) ∨ (b = 0 ∧ |a| ≤ 1)) :
    (1 - C a * X + C b * X ^ 2 : ℤ[X]).eval₂ (Int.castRingHom ℂ) ((q : ℂ) ^ (-(1 : ℂ))) ≠ 0 := by
  rw [eval_quad, Complex.cpow_neg_one]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  -- the value is real: 1 - a/q + b/q²
  have hreal : (1 : ℂ) - a * (q : ℂ)⁻¹ + b * ((q : ℂ)⁻¹) ^ 2 = ((1 - a / q + b / q ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal, Complex.ofReal_ne_zero]
  rcases hab with ⟨hb, ha⟩ | ⟨hb, ha⟩
  · have h2 : |(a : ℝ)| ≤ q := by exact_mod_cast ha
    have ha' : (a : ℝ) ≤ q := (abs_le.1 h2).2
    rw [hb]; push_cast
    have : 1 - (a : ℝ) / q + q / q ^ 2 = (q - a + 1) / q := by field_simp
    rw [this]; apply div_ne_zero _ hq0; linarith
  · have h2 : |(a : ℝ)| ≤ 1 := by exact_mod_cast ha
    have ha' : (a : ℝ) ≤ 1 := (abs_le.1 h2).2
    rw [hb]; push_cast
    have : 1 - (a : ℝ) / q + 0 / q ^ 2 = (q - a) / q := by field_simp; ring
    rw [this]; apply div_ne_zero _ hq0; linarith

end BSDClosure
