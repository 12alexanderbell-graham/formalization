import Mathlib
import Readings.BigA
import Readings.BigB
import Readings.BigC
import ComparatorChallenges.ClassicalABC

/-!
Closure for the classical abc claims (`reading_abc_finite`, `reading_abc_uniform`, `reading_abc_quality`)
of readers A, B, C against `OAI.NumberTheory.ABC.abc`, `abc.variants.lt_constant_mul`,
`abc.variants.quality`.  The explicit-bound claim is in `Closure.BigABCExplicit` (separate file: the two
challenge modules both define `OAI.NumberTheory.ABC.radical` and cannot be imported together).
-/

namespace TargetO.BigABC

open OAI.NumberTheory.ABC

/-- Pairwise coprimality of `{a,b,c}` is equivalent to the three pairwise coprimalities (given `a+b=c`, `0<a`, `0<b`). -/
lemma pairwise_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ (Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c) := by
  subst h
  constructor
  · intro hp
    have hac : Nat.Coprime a (a + b) :=
      hp (by simp) (by simp) (by omega)
    have hbc : Nat.Coprime b (a + b) :=
      hp (by simp) (by simp) (by omega)
    exact ⟨Nat.coprime_self_add_right.mp hac, hbc, hac⟩
  · rintro ⟨h1, h2, h3⟩ x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      first
        | exact absurd (hx.trans hy.symm) hxy
        | (rw [hx, hy]; first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm)

/-- Under `a + b = c`, `Nat.Coprime a b` alone gives all three pairwise coprimalities. -/
lemma cop_of_ab {a b c : ℕ} (h : a + b = c) (h1 : Nat.Coprime a b) :
    Nat.Coprime b c ∧ Nat.Coprime a c := by
  subst h
  exact ⟨Nat.coprime_add_self_right.mpr h1.symm, Nat.coprime_self_add_right.mpr h1⟩

/-- Frozen hypothesis block ⇔ reader A's `IsABCTriple`. -/
lemma frozen_iff_A (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c) ↔
      ReaderBigA.IsABCTriple a b c := by
  constructor
  · rintro ⟨ha, hb, hc, hp, h⟩
    exact ⟨ha, hb, hc, ((pairwise_iff ha hb h).mp hp).1, h⟩
  · rintro ⟨ha, hb, hc, h1, h⟩
    exact ⟨ha, hb, hc, (pairwise_iff ha hb h).mpr ⟨h1, cop_of_ab h h1⟩, h⟩

/-- Frozen hypothesis block ⇔ reader C's `IsABCTriple`. -/
lemma frozen_iff_C (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c) ↔
      ReaderBigC.IsABCTriple a b c := by
  constructor
  · rintro ⟨ha, hb, hc, hp, h⟩
    obtain ⟨h1, h2, h3⟩ := (pairwise_iff ha hb h).mp hp
    exact ⟨ha, hb, hc, h1, h2, h3, h⟩
  · rintro ⟨ha, hb, hc, h1, h2, h3, h⟩
    exact ⟨ha, hb, hc, (pairwise_iff ha hb h).mpr ⟨h1, h2, h3⟩, h⟩

/-- Frozen hypothesis block ⇔ reader B's expanded hypotheses. -/
lemma frozen_iff_B (a b c : ℕ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c) ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧ a + b = c) := by
  constructor
  · rintro ⟨ha, hb, hc, hp, h⟩
    obtain ⟨h1, h2, h3⟩ := (pairwise_iff ha hb h).mp hp
    exact ⟨ha, hb, hc, h1, h2, h3, h⟩
  · rintro ⟨ha, hb, hc, h1, h2, h3, h⟩
    exact ⟨ha, hb, hc, (pairwise_iff ha hb h).mpr ⟨h1, h2, h3⟩, h⟩

lemma radA (n : ℕ) : (ReaderBigA.rad n : ℝ) = (radical n : ℝ) := rfl
lemma radB (n : ℕ) : (ReaderBigB.rad n : ℝ) = (radical n : ℝ) := rfl
lemma radC (n : ℕ) : (ReaderBigC.rad n : ℝ) = (radical n : ℝ) := rfl

lemma radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rpow_rad_pos (n : ℕ) (ε : ℝ) : 0 < (radical n : ℝ) ^ (1 + ε) :=
  Real.rpow_pos_of_pos (by exact_mod_cast radical_pos n) _

/-! ## Finiteness form -/

theorem finite_closes_A : type_of% @abc → type_of% @ReaderBigA.reading_abc_finite := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ht, hlt⟩
  exact ⟨((frozen_iff_A a b c).mpr ht).1, ((frozen_iff_A a b c).mpr ht).2.1,
    ((frozen_iff_A a b c).mpr ht).2.2.1, ((frozen_iff_A a b c).mpr ht).2.2.2.1,
    ((frozen_iff_A a b c).mpr ht).2.2.2.2, hlt⟩

theorem finite_closes_B : type_of% @abc → type_of% @ReaderBigB.reading_abc_finite := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h1, h2, h3, hab, hlt⟩
  obtain ⟨_, _, _, hp, _⟩ := (frozen_iff_B a b c).mpr ⟨ha, hb, hc, h1, h2, h3, hab⟩
  exact ⟨ha, hb, hc, hp, hab, hlt⟩

theorem finite_closes_C : type_of% @abc → type_of% @ReaderBigC.reading_abc_finite := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ht, hlt⟩
  obtain ⟨ha, hb, hc, hp, hab⟩ := (frozen_iff_C a b c).mpr ht
  exact ⟨ha, hb, hc, hp, hab, hlt⟩

/-- Reverse directions: each reader's claim implies the frozen one. -/
theorem finite_opens_A : type_of% @ReaderBigA.reading_abc_finite → type_of% @abc := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  exact ⟨(frozen_iff_A a b c).mp ⟨ha, hb, hc, hp, hab⟩, hlt⟩

theorem finite_opens_B : type_of% @ReaderBigB.reading_abc_finite → type_of% @abc := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := (frozen_iff_B a b c).mp ⟨ha, hb, hc, hp, hab⟩
  exact ⟨ha, hb, hc, h1, h2, h3, hab, hlt⟩

theorem finite_opens_C : type_of% @ReaderBigC.reading_abc_finite → type_of% @abc := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  exact ⟨(frozen_iff_C a b c).mp ⟨ha, hb, hc, hp, hab⟩, hlt⟩

/-! ## Quality form -/

theorem quality_closes_A : type_of% @abc.variants.quality → type_of% @ReaderBigA.reading_abc_quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ht, hlt⟩
  obtain ⟨ha, hb, hc, hp, hab⟩ := (frozen_iff_A a b c).mpr ht
  exact ⟨ha, hb, hc, hp, hab, hlt⟩

theorem quality_closes_B : type_of% @abc.variants.quality → type_of% @ReaderBigB.reading_abc_quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h1, h2, h3, hab, hlt⟩
  obtain ⟨_, _, _, hp, _⟩ := (frozen_iff_B a b c).mpr ⟨ha, hb, hc, h1, h2, h3, hab⟩
  exact ⟨ha, hb, hc, hp, hab, hlt⟩

theorem quality_closes_C : type_of% @abc.variants.quality → type_of% @ReaderBigC.reading_abc_quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ht, hlt⟩
  obtain ⟨ha, hb, hc, hp, hab⟩ := (frozen_iff_C a b c).mpr ht
  exact ⟨ha, hb, hc, hp, hab, hlt⟩

theorem quality_opens_A : type_of% @ReaderBigA.reading_abc_quality → type_of% @abc.variants.quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  exact ⟨(frozen_iff_A a b c).mp ⟨ha, hb, hc, hp, hab⟩, hlt⟩

theorem quality_opens_B : type_of% @ReaderBigB.reading_abc_quality → type_of% @abc.variants.quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := (frozen_iff_B a b c).mp ⟨ha, hb, hc, hp, hab⟩
  exact ⟨ha, hb, hc, h1, h2, h3, hab, hlt⟩

theorem quality_opens_C : type_of% @ReaderBigC.reading_abc_quality → type_of% @abc.variants.quality := by
  intro h ε hε
  refine (h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hab, hlt⟩
  exact ⟨(frozen_iff_C a b c).mp ⟨ha, hb, hc, hp, hab⟩, hlt⟩

/-! ## Uniform form -/

theorem uniform_closes_A : type_of% @abc.variants.lt_constant_mul → type_of% @ReaderBigA.reading_abc_uniform := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, fun a b c ht => ?_⟩
  obtain ⟨ha, hb, hc, hp, hab⟩ := (frozen_iff_A a b c).mpr ht
  exact (hK a b c ha hb hc hp hab).le

theorem uniform_closes_B : type_of% @abc.variants.lt_constant_mul → type_of% @ReaderBigB.reading_abc_uniform := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, fun a b c ha hb hc h1 h2 h3 hab => ?_⟩
  obtain ⟨_, _, _, hp, _⟩ := (frozen_iff_B a b c).mpr ⟨ha, hb, hc, h1, h2, h3, hab⟩
  exact (hK a b c ha hb hc hp hab).le

theorem uniform_closes_C : type_of% @abc.variants.lt_constant_mul → type_of% @ReaderBigC.reading_abc_uniform := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K, fun a b c ht => ?_⟩
  obtain ⟨ha, hb, hc, hp, hab⟩ := (frozen_iff_C a b c).mpr ht
  exact (hK a b c ha hb hc hp hab).le

/-- `c ≤ K r` with `r > 0` gives `c < (K+1) r`. -/
lemma lt_of_le_succ {c K r : ℝ} (hr : 0 < r) (h : c ≤ K * r) : c < (K + 1) * r := by
  nlinarith

theorem uniform_opens_A : type_of% @ReaderBigA.reading_abc_uniform → type_of% @abc.variants.lt_constant_mul := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K + 1, fun a b c ha hb hc hp hab => ?_⟩
  exact lt_of_le_succ (rpow_rad_pos _ ε) (hK a b c ((frozen_iff_A a b c).mp ⟨ha, hb, hc, hp, hab⟩))

theorem uniform_opens_B : type_of% @ReaderBigB.reading_abc_uniform → type_of% @abc.variants.lt_constant_mul := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K + 1, fun a b c ha hb hc hp hab => ?_⟩
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := (frozen_iff_B a b c).mp ⟨ha, hb, hc, hp, hab⟩
  exact lt_of_le_succ (rpow_rad_pos _ ε) (hK a b c ha hb hc h1 h2 h3 hab)

theorem uniform_opens_C : type_of% @ReaderBigC.reading_abc_uniform → type_of% @abc.variants.lt_constant_mul := by
  intro h ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K + 1, fun a b c ha hb hc hp hab => ?_⟩
  exact lt_of_le_succ (rpow_rad_pos _ ε) (hK a b c ((frozen_iff_C a b c).mp ⟨ha, hb, hc, hp, hab⟩))

#print axioms finite_closes_A
#print axioms finite_closes_B
#print axioms finite_closes_C
#print axioms finite_opens_A
#print axioms finite_opens_B
#print axioms finite_opens_C
#print axioms quality_closes_A
#print axioms quality_closes_B
#print axioms quality_closes_C
#print axioms quality_opens_A
#print axioms quality_opens_B
#print axioms quality_opens_C
#print axioms uniform_closes_A
#print axioms uniform_closes_B
#print axioms uniform_closes_C
#print axioms uniform_opens_A
#print axioms uniform_opens_B
#print axioms uniform_opens_C

end TargetO.BigABC
