import Mathlib
import Readings.BigA
import Readings.BigB
import Readings.BigC
import ComparatorChallenges.Beal
import ComparatorChallenges.FermatLastTheorem

/-!
# Closure Beal and FLT (run 2026-12-16T0027Z, family 385)

Readers' `reading_beal` and `reading_flt` (A, B, C) against OpenAI's frozen `BealConjecture.beal_conjecture`
(ComparatorChallenges/Beal.lean: `1 < Finset.gcd {A, B, C} id` for nonzero bases and exponents `> 2`) and
`OAI.NumberTheory.Beal.fermatLastTheorem` (ComparatorChallenges/FermatLastTheorem.lean: Mathlib's
`FermatLastTheorem`). Both directions for every reader. Frozen statements taken with `type_of%`.
Reader C states the exponents in ℤ (zpow in ℚ); for exponents `≥ 3` that is the ℕ power, cast.
-/

namespace TargetO.BigBealFLT

/-- A common prime divisor of three naturals, the first of them nonzero, is the same as a gcd above one. -/
lemma gcd_gt_one_iff {x y z : ℕ} (hx : x ≠ 0) :
    1 < Finset.gcd ({x, y, z} : Finset ℕ) id ↔ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z := by
  constructor
  · intro h
    refine ⟨(Finset.gcd ({x, y, z} : Finset ℕ) id).minFac, Nat.minFac_prime h.ne', ?_, ?_, ?_⟩ <;>
      exact (Nat.minFac_dvd _).trans (Finset.gcd_dvd (by simp))
  · rintro ⟨p, hp, h1, h2, h3⟩
    have hd : p ∣ Finset.gcd ({x, y, z} : Finset ℕ) id := by
      apply Finset.dvd_gcd
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simpa
    have hne : Finset.gcd ({x, y, z} : Finset ℕ) id ≠ 0 := by
      intro h0
      rw [Finset.gcd_eq_zero_iff] at h0
      exact hx (h0 x (by simp))
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)

/-- The frozen Beal statement, unfolded to prime divisors and `3 ≤` exponents. -/
lemma frozen_beal_iff :
    (type_of% @BealConjecture.beal_conjecture) ↔
      ∀ x y z i j k : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ i → 3 ≤ j → 3 ≤ k →
        x ^ i + y ^ j = z ^ k → ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z := by
  show BealConjecture.bealConjecture ↔ _
  unfold BealConjecture.bealConjecture
  constructor
  · intro H x y z i j k hx hy hz hi hj hk he
    exact (gcd_gt_one_iff hx.ne').1 (H hx.ne' hy.ne' hz.ne' hi hj hk he)
  · intro H A B C x y z hA hB hC hx hy hz he
    exact (gcd_gt_one_iff hA).2 (H A B C x y z (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) hx hy hz he)

theorem beal_closes_A : type_of% @BealConjecture.beal_conjecture → type_of% @ReaderBigA.reading_beal := by
  intro H x y z hx hy hz i j k hi hj hk he
  exact frozen_beal_iff.1 H x y z i j k hx hy hz hi hj hk he

theorem beal_A_frozen : type_of% @ReaderBigA.reading_beal → type_of% @BealConjecture.beal_conjecture := by
  intro H
  exact frozen_beal_iff.2 fun x y z i j k hx hy hz hi hj hk he => H x y z hx hy hz i j k hi hj hk he

theorem beal_closes_B : type_of% @BealConjecture.beal_conjecture → type_of% @ReaderBigB.reading_beal :=
  fun H => frozen_beal_iff.1 H

theorem beal_B_frozen : type_of% @ReaderBigB.reading_beal → type_of% @BealConjecture.beal_conjecture :=
  fun H => frozen_beal_iff.2 H

/-- For `3 ≤ i : ℤ`, the zpow of a natural cast to ℚ is the cast of the ℕ power at `i.toNat`. -/
lemma zpow_toNat (x : ℕ) {i : ℤ} (hi : 3 ≤ i) : (x : ℚ) ^ i = ((x ^ i.toNat : ℕ) : ℚ) := by
  have : i = (i.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [this, zpow_natCast]; push_cast; rw [Int.toNat_natCast]

theorem beal_closes_C : type_of% @BealConjecture.beal_conjecture → type_of% @ReaderBigC.reading_beal := by
  intro H x y z hx hy hz i j k hi hj hk he
  rw [zpow_toNat x hi, zpow_toNat y hj, zpow_toNat z hk] at he
  have he' : x ^ i.toNat + y ^ j.toNat = z ^ k.toNat := by exact_mod_cast he
  exact frozen_beal_iff.1 H x y z i.toNat j.toNat k.toNat hx hy hz (by omega) (by omega) (by omega) he'

theorem beal_C_frozen : type_of% @ReaderBigC.reading_beal → type_of% @BealConjecture.beal_conjecture := by
  intro H
  refine frozen_beal_iff.2 fun x y z i j k hx hy hz hi hj hk he => ?_
  refine H x y z hx hy hz i j k (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hk) ?_
  simp only [zpow_natCast]; exact_mod_cast he

theorem flt_closes_A : type_of% @OAI.NumberTheory.Beal.fermatLastTheorem → type_of% @ReaderBigA.reading_flt := by
  intro H n hn x y z hx hy hz
  exact H n hn x y z hx.ne' hy.ne' hz.ne'

theorem flt_A_frozen : type_of% @ReaderBigA.reading_flt → type_of% @OAI.NumberTheory.Beal.fermatLastTheorem := by
  intro H n hn x y z hx hy hz
  exact H n hn x y z (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)

theorem flt_closes_B : type_of% @OAI.NumberTheory.Beal.fermatLastTheorem → type_of% @ReaderBigB.reading_flt := by
  intro H n hn x y z hx hy hz
  exact H n hn x y z hx.ne' hy.ne' hz.ne'

theorem flt_B_frozen : type_of% @ReaderBigB.reading_flt → type_of% @OAI.NumberTheory.Beal.fermatLastTheorem := by
  intro H n hn x y z hx hy hz
  exact H n hn x y z (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)

theorem flt_closes_C : type_of% @OAI.NumberTheory.Beal.fermatLastTheorem → type_of% @ReaderBigC.reading_flt := by
  intro H n hn x y z hx hy hz he
  rw [zpow_toNat x hn, zpow_toNat y hn, zpow_toNat z hn] at he
  have he' : x ^ n.toNat + y ^ n.toNat = z ^ n.toNat := by exact_mod_cast he
  exact H n.toNat (by omega) x y z hx.ne' hy.ne' hz.ne' he'

theorem flt_C_frozen : type_of% @ReaderBigC.reading_flt → type_of% @OAI.NumberTheory.Beal.fermatLastTheorem := by
  intro H n hn x y z hx hy hz he
  refine H n (by exact_mod_cast hn) x y z (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
    (Nat.pos_of_ne_zero hz) ?_
  simp only [zpow_natCast]; exact_mod_cast he

end TargetO.BigBealFLT

#print axioms TargetO.BigBealFLT.beal_closes_A
#print axioms TargetO.BigBealFLT.beal_A_frozen
#print axioms TargetO.BigBealFLT.beal_closes_B
#print axioms TargetO.BigBealFLT.beal_B_frozen
#print axioms TargetO.BigBealFLT.beal_closes_C
#print axioms TargetO.BigBealFLT.beal_C_frozen
#print axioms TargetO.BigBealFLT.flt_closes_A
#print axioms TargetO.BigBealFLT.flt_A_frozen
#print axioms TargetO.BigBealFLT.flt_closes_B
#print axioms TargetO.BigBealFLT.flt_B_frozen
#print axioms TargetO.BigBealFLT.flt_closes_C
#print axioms TargetO.BigBealFLT.flt_C_frozen
