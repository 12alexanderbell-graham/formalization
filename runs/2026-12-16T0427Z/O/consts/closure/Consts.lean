import Mathlib
import Readings.ConstA
import Readings.ConstB
import Readings.ConstC
import ComparatorChallenges.AlgebraicIndependenceExpPi
import ComparatorChallenges.TranscendentalExpExp
import ComparatorChallenges.ExponentialPowers
import ComparatorChallenges.RiemannZetaValues

/-!
# Closure: classical constants (target O, claims 1-7 of readers A, B, C)

For each reader `X` and claim, `<short>_closes_X` proves frozen ⇒ reading and
`<short>_converse_X` proves reading ⇒ frozen.  For the odd-zeta claim the converses go to
`irrational_odd` and to each of `irrational_seven`, `irrational_nine`, `irrational_eleven`.

Bridges used:
* algebraic independence over `ℚ` vs over `ℚ̄ = algebraicClosure ℚ ℂ`
  (`AlgebraicIndependent.algebraicClosure` / `restrictScalars`);
* `IsAlgebraic ℚ β ↔ β ∈ ℚ̄` (`mem_algebraicClosure_iff`);
* transfer of algebraic independence along the injective `ℚ`-algebra map `ℝ → ℂ`;
* `Real.exp 1 ^ x = Real.exp x` (`Real.exp_one_rpow`);
* `(a, b) ≠ (0, 0) ↔ a ≠ 0 ∨ b ≠ 0`;
* the various forms of "ζ(2k+1) is a real irrational".
-/

set_option autoImplicit false

namespace TargetO.Consts

open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## General lemmas -/

theorem indep_rat_iff_qbar {ι : Type*} (x : ι → ℂ) :
    AlgebraicIndependent ℚ x ↔ AlgebraicIndependent ℚ̄ x :=
  ⟨fun h => h.algebraicClosure, fun h => h.restrictScalars (algebraMap ℚ ℚ̄).injective⟩

/-- The real embedding as a `ℚ`-algebra map. -/
noncomputable def ofRealQ : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom

theorem ofRealQ_injective : Function.Injective ofRealQ := Complex.ofReal_injective

/-- A real pair is `ℚ`-independent iff its image in `ℂ` is `ℚ̄`-independent. -/
theorem real_pair_iff (a b : ℝ) :
    AlgebraicIndependent ℚ ![a, b] ↔ AlgebraicIndependent ℚ̄ (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) := by
  have hc : ofRealQ ∘ ![a, b] = ![(a : ℂ), (b : ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [← indep_rat_iff_qbar, ← hc]
  exact ⟨fun h => h.map' ofRealQ_injective, fun h => AlgebraicIndependent.of_comp ofRealQ h⟩

theorem pair_ne_iff (a b : ℤ) : (a, b) ≠ (0, 0) ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Ne, Prod.mk.injEq, not_and_or]

theorem expE_eq : ReaderConstA.expE = Real.exp 1 ^ Real.exp 1 :=
  (Real.exp_one_rpow _).symm

/-- "`z` is a real irrational", the frozen form. -/
def RealIrr (z : ℂ) : Prop := ∃ x : ℝ, Irrational x ∧ z = x

theorem realIrr_iff_A (z : ℂ) : RealIrr z ↔ z.im = 0 ∧ Irrational z.re := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨Complex.ofReal_im x, by simpa using hx⟩
  · rintro ⟨him, hre⟩
    exact ⟨z.re, hre, Complex.ext (by simp) (by simp [him])⟩

theorem realIrr_iff_B (z : ℂ) : RealIrr z ↔ ∃ x : ℝ, (x : ℂ) = z ∧ Irrational x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, h.symm, hx⟩, fun ⟨x, h, hx⟩ => ⟨x, hx, h.symm⟩⟩

theorem realIrr_iff_C (z : ℂ) : RealIrr z ↔ ∃ x : ℝ, z = (x : ℂ) ∧ Irrational x :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ => ⟨x, hx, h⟩⟩

theorem odd_cast (k : ℕ) : (((2 * k + 1 : ℕ)) : ℂ) = 2 * (k : ℂ) + 1 := by push_cast; ring

/-! ## Claim 1: `e^β`, `π` -/

theorem exp_pi_closes_A (h : type_of% @algebraicIndependent_exp_pi) :
    type_of% @ReaderConstA.reading_exp_pi :=
  fun β hβ0 hβ => (indep_rat_iff_qbar _).2 (h β (mem_algebraicClosure_iff.2 hβ) hβ0)

theorem exp_pi_closes_B (h : type_of% @algebraicIndependent_exp_pi) :
    type_of% @ReaderConstB.reading_exp_pi :=
  fun β hβ hβ0 => (indep_rat_iff_qbar _).2 (h β (mem_algebraicClosure_iff.2 hβ) hβ0)

theorem exp_pi_closes_C (h : type_of% @algebraicIndependent_exp_pi) :
    type_of% @ReaderConstC.reading_exp_pi :=
  fun β hβ hβ0 => (indep_rat_iff_qbar _).2 (h β (mem_algebraicClosure_iff.2 hβ) hβ0)

theorem exp_pi_converse_A (h : type_of% @ReaderConstA.reading_exp_pi) :
    type_of% @algebraicIndependent_exp_pi :=
  fun β hβ hβ0 => (indep_rat_iff_qbar _).1 (h β hβ0 (mem_algebraicClosure_iff.1 hβ))

theorem exp_pi_converse_B (h : type_of% @ReaderConstB.reading_exp_pi) :
    type_of% @algebraicIndependent_exp_pi :=
  fun β hβ hβ0 => (indep_rat_iff_qbar _).1 (h β (mem_algebraicClosure_iff.1 hβ) hβ0)

theorem exp_pi_converse_C (h : type_of% @ReaderConstC.reading_exp_pi) :
    type_of% @algebraicIndependent_exp_pi :=
  fun β hβ hβ0 => (indep_rat_iff_qbar _).1 (h β (mem_algebraicClosure_iff.1 hβ) hβ0)

/-! ## Claim 2: `e + π`, `e π` -/

theorem e_add_pi_closes_A (h : type_of% @algebraicIndependent_e_add_pi_e_mul_pi) :
    type_of% @ReaderConstA.reading_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).2 h

theorem e_add_pi_closes_B (h : type_of% @algebraicIndependent_e_add_pi_e_mul_pi) :
    type_of% @ReaderConstB.reading_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).2 h

theorem e_add_pi_closes_C (h : type_of% @algebraicIndependent_e_add_pi_e_mul_pi) :
    type_of% @ReaderConstC.reading_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).2 h

theorem e_add_pi_converse_A (h : type_of% @ReaderConstA.reading_e_add_pi_e_mul_pi) :
    type_of% @algebraicIndependent_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).1 h

theorem e_add_pi_converse_B (h : type_of% @ReaderConstB.reading_e_add_pi_e_mul_pi) :
    type_of% @algebraicIndependent_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).1 h

theorem e_add_pi_converse_C (h : type_of% @ReaderConstC.reading_e_add_pi_e_mul_pi) :
    type_of% @algebraicIndependent_e_add_pi_e_mul_pi :=
  (real_pair_iff _ _).1 h

/-! ## Claim 3: `e^e` -/

theorem exp_exp_closes_A (h : type_of% @exp_exp_transcendental) :
    type_of% @ReaderConstA.reading_exp_exp := h

theorem exp_exp_closes_B (h : type_of% @exp_exp_transcendental) :
    type_of% @ReaderConstB.reading_exp_exp := by
  change Transcendental ℚ (Real.exp 1 ^ Real.exp 1)
  rw [Real.exp_one_rpow]; exact h

theorem exp_exp_closes_C (h : type_of% @exp_exp_transcendental) :
    type_of% @ReaderConstC.reading_exp_exp := by
  rw [Real.exp_one_rpow]; exact h

theorem exp_exp_converse_A (h : type_of% @ReaderConstA.reading_exp_exp) :
    type_of% @exp_exp_transcendental := h

theorem exp_exp_converse_B (h : type_of% @ReaderConstB.reading_exp_exp) :
    type_of% @exp_exp_transcendental := by
  change Transcendental ℚ (Real.exp 1 ^ Real.exp 1) at h
  rwa [Real.exp_one_rpow] at h

theorem exp_exp_converse_C (h : type_of% @ReaderConstC.reading_exp_exp) :
    type_of% @exp_exp_transcendental := by
  rwa [Real.exp_one_rpow] at h

/-! ## Claim 4: `2^e` -/

theorem two_pow_e_closes_A (h : type_of% @transcendental_two_pow_e) :
    type_of% @ReaderConstA.reading_two_pow_e := h

theorem two_pow_e_closes_B (h : type_of% @transcendental_two_pow_e) :
    type_of% @ReaderConstB.reading_two_pow_e := h

theorem two_pow_e_closes_C (h : type_of% @transcendental_two_pow_e) :
    type_of% @ReaderConstC.reading_two_pow_e := h

theorem two_pow_e_converse_A (h : type_of% @ReaderConstA.reading_two_pow_e) :
    type_of% @transcendental_two_pow_e := h

theorem two_pow_e_converse_B (h : type_of% @ReaderConstB.reading_two_pow_e) :
    type_of% @transcendental_two_pow_e := h

theorem two_pow_e_converse_C (h : type_of% @ReaderConstC.reading_two_pow_e) :
    type_of% @transcendental_two_pow_e := h

/-! ## Claim 5: power products -/

theorem power_products_closes_A (h : type_of% @transcendental_e_pow_e_mul_two_pow_e) :
    type_of% @ReaderConstA.reading_power_products := by
  intro a b hab
  rw [expE_eq]
  exact h a b ((pair_ne_iff a b).1 hab)

theorem power_products_closes_B (h : type_of% @transcendental_e_pow_e_mul_two_pow_e) :
    type_of% @ReaderConstB.reading_power_products :=
  fun a b hab => h a b ((pair_ne_iff a b).1 hab)

theorem power_products_closes_C (h : type_of% @transcendental_e_pow_e_mul_two_pow_e) :
    type_of% @ReaderConstC.reading_power_products :=
  fun a b hab => h a b ((pair_ne_iff a b).1 hab)

theorem power_products_converse_A (h : type_of% @ReaderConstA.reading_power_products) :
    type_of% @transcendental_e_pow_e_mul_two_pow_e := by
  intro m n hmn
  have := h m n ((pair_ne_iff m n).2 hmn)
  rw [expE_eq] at this
  exact this

theorem power_products_converse_B (h : type_of% @ReaderConstB.reading_power_products) :
    type_of% @transcendental_e_pow_e_mul_two_pow_e :=
  fun m n hmn => h m n ((pair_ne_iff m n).2 hmn)

theorem power_products_converse_C (h : type_of% @ReaderConstC.reading_power_products) :
    type_of% @transcendental_e_pow_e_mul_two_pow_e :=
  fun m n hmn => h m n ((pair_ne_iff m n).2 hmn)

/-! ## Claim 6: odd zeta values -/

/-- The frozen `irrational_odd`, restated with `RealIrr`. -/
theorem frozen_odd_iff :
    type_of% @irrational_odd ↔ ∀ k : ℕ, 0 < k → RealIrr (riemannZeta ((2 * k + 1 : ℕ) : ℂ)) := by
  simp only [odd_cast]
  rfl

/-- Odd naturals `≥ 3` are exactly `2k+1` with `k > 0`. -/
theorem odd_ge_three_iff (P : ℕ → Prop) :
    (∀ n : ℕ, Odd n → 3 ≤ n → P n) ↔ ∀ k : ℕ, 0 < k → P (2 * k + 1) := by
  constructor
  · intro h k hk; exact h _ ⟨k, rfl⟩ (by omega)
  · rintro h n ⟨k, rfl⟩ hn; exact h k (by omega)

theorem zeta_odd_closes_A (h : type_of% @irrational_odd) :
    type_of% @ReaderConstA.reading_zeta_odd_irrational :=
  fun k hk => (realIrr_iff_A _).1 (frozen_odd_iff.1 h k hk)

theorem zeta_odd_closes_B (h : type_of% @irrational_odd) :
    type_of% @ReaderConstB.reading_zeta_odd_irrational :=
  (odd_ge_three_iff (fun n => ∃ x : ℝ, (x : ℂ) = riemannZeta n ∧ Irrational x)).2
    fun k hk => (realIrr_iff_B _).1 (frozen_odd_iff.1 h k hk)

theorem zeta_odd_closes_C (h : type_of% @irrational_odd) :
    type_of% @ReaderConstC.reading_zeta_odd_irrational :=
  (odd_ge_three_iff (fun n => ∃ x : ℝ, riemannZeta (n : ℂ) = (x : ℂ) ∧ Irrational x)).2
    fun k hk => (realIrr_iff_C _).1 (frozen_odd_iff.1 h k hk)

/-- Each reading, in the common form. -/
theorem readingA_iff : type_of% @ReaderConstA.reading_zeta_odd_irrational ↔
    ∀ k : ℕ, 0 < k → RealIrr (riemannZeta ((2 * k + 1 : ℕ) : ℂ)) :=
  ⟨fun h k hk => (realIrr_iff_A _).2 (h k hk), fun h k hk => (realIrr_iff_A _).1 (h k hk)⟩

theorem readingB_iff : type_of% @ReaderConstB.reading_zeta_odd_irrational ↔
    ∀ k : ℕ, 0 < k → RealIrr (riemannZeta ((2 * k + 1 : ℕ) : ℂ)) := by
  rw [show type_of% @ReaderConstB.reading_zeta_odd_irrational =
    ∀ n : ℕ, Odd n → 3 ≤ n → (fun n : ℕ => ∃ x : ℝ, (x : ℂ) = riemannZeta n ∧ Irrational x) n
    from rfl, odd_ge_three_iff]
  exact forall_congr' fun k => imp_congr_right fun _ => (realIrr_iff_B _).symm

theorem readingC_iff : type_of% @ReaderConstC.reading_zeta_odd_irrational ↔
    ∀ k : ℕ, 0 < k → RealIrr (riemannZeta ((2 * k + 1 : ℕ) : ℂ)) := by
  rw [show type_of% @ReaderConstC.reading_zeta_odd_irrational =
    ∀ n : ℕ, Odd n → 3 ≤ n → (fun n : ℕ => ∃ x : ℝ, riemannZeta (n : ℂ) = (x : ℂ) ∧ Irrational x) n
    from rfl, odd_ge_three_iff]
  exact forall_congr' fun k => imp_congr_right fun _ => (realIrr_iff_C _).symm

theorem zeta_odd_converse_A (h : type_of% @ReaderConstA.reading_zeta_odd_irrational) :
    type_of% @irrational_odd :=
  frozen_odd_iff.2 (readingA_iff.1 h)

theorem zeta_odd_converse_B (h : type_of% @ReaderConstB.reading_zeta_odd_irrational) :
    type_of% @irrational_odd :=
  frozen_odd_iff.2 (readingB_iff.1 h)

theorem zeta_odd_converse_C (h : type_of% @ReaderConstC.reading_zeta_odd_irrational) :
    type_of% @irrational_odd :=
  frozen_odd_iff.2 (readingC_iff.1 h)

/-- From the frozen `irrational_odd` to the three specific frozen values. -/
theorem seven_of_odd (h : type_of% @irrational_odd) : type_of% @irrational_seven := by
  have := h 3 (by norm_num); norm_num at this; exact this

theorem nine_of_odd (h : type_of% @irrational_odd) : type_of% @irrational_nine := by
  have := h 4 (by norm_num); norm_num at this; exact this

theorem eleven_of_odd (h : type_of% @irrational_odd) : type_of% @irrational_eleven := by
  have := h 5 (by norm_num); norm_num at this; exact this

theorem zeta_seven_converse_A (h : type_of% @ReaderConstA.reading_zeta_odd_irrational) :
    type_of% @irrational_seven := seven_of_odd (zeta_odd_converse_A h)
theorem zeta_nine_converse_A (h : type_of% @ReaderConstA.reading_zeta_odd_irrational) :
    type_of% @irrational_nine := nine_of_odd (zeta_odd_converse_A h)
theorem zeta_eleven_converse_A (h : type_of% @ReaderConstA.reading_zeta_odd_irrational) :
    type_of% @irrational_eleven := eleven_of_odd (zeta_odd_converse_A h)

theorem zeta_seven_converse_B (h : type_of% @ReaderConstB.reading_zeta_odd_irrational) :
    type_of% @irrational_seven := seven_of_odd (zeta_odd_converse_B h)
theorem zeta_nine_converse_B (h : type_of% @ReaderConstB.reading_zeta_odd_irrational) :
    type_of% @irrational_nine := nine_of_odd (zeta_odd_converse_B h)
theorem zeta_eleven_converse_B (h : type_of% @ReaderConstB.reading_zeta_odd_irrational) :
    type_of% @irrational_eleven := eleven_of_odd (zeta_odd_converse_B h)

theorem zeta_seven_converse_C (h : type_of% @ReaderConstC.reading_zeta_odd_irrational) :
    type_of% @irrational_seven := seven_of_odd (zeta_odd_converse_C h)
theorem zeta_nine_converse_C (h : type_of% @ReaderConstC.reading_zeta_odd_irrational) :
    type_of% @irrational_nine := nine_of_odd (zeta_odd_converse_C h)
theorem zeta_eleven_converse_C (h : type_of% @ReaderConstC.reading_zeta_odd_irrational) :
    type_of% @irrational_eleven := eleven_of_odd (zeta_odd_converse_C h)

/-! ## Claim 7: `ζ(3)` transcendental -/

theorem zeta_three_closes_A (h : type_of% @transcendental_three) :
    type_of% @ReaderConstA.reading_zeta_three_transcendental := by
  rw [Nat.cast_ofNat]; exact h

theorem zeta_three_closes_B (h : type_of% @transcendental_three) :
    type_of% @ReaderConstB.reading_zeta_three_transcendental := h

theorem zeta_three_closes_C (h : type_of% @transcendental_three) :
    type_of% @ReaderConstC.reading_zeta_three_transcendental := h

theorem zeta_three_converse_A (h : type_of% @ReaderConstA.reading_zeta_three_transcendental) :
    type_of% @transcendental_three := by
  change Transcendental ℚ (riemannZeta ((3 : ℕ) : ℂ)) at h
  rwa [Nat.cast_ofNat] at h

theorem zeta_three_converse_B (h : type_of% @ReaderConstB.reading_zeta_three_transcendental) :
    type_of% @transcendental_three := h

theorem zeta_three_converse_C (h : type_of% @ReaderConstC.reading_zeta_three_transcendental) :
    type_of% @transcendental_three := h


end TargetO.Consts
