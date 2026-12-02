import Readings.kervaire
import ComparatorChallenges.Kervaire

/-! # Target O, family O88 (scope document 256): Theorem 1.1 and Corollary 1.2 of readers A, B, C closed against the
frozen statement `OAI.Kervaire.coefficient_injective` (run 2026-12-02T0628Z).

Theorem 1.1: every reader's free product, `p`, normal closure and canonical map are the frozen ones (`p` is
`Monoid.Coprod.snd` by definition), so each reading is the frozen statement after unfolding.

Corollary 1.2 (the Kervaire conjecture) has no Lean statement in the release (scope document 256 formalizes the
coefficient injectivity "underlying the conjecture"). It is derived here from the frozen statement, by the paper's own
two-line argument: for `p(w) = ±1` the coefficient map is injective, so a nontrivial `A` stays nontrivial in the
quotient; for every other `d = p(w)`, `p` reduced mod `|d|` kills `w` and sends `t` to `1 ≠ 0` in `ZMod |d|`
(`ZMod 0 = ℤ`), so the image of `t` in the quotient is not `1`. So the corollary, too, rests on the frozen
statement only. -/

open OAI.Kervaire

namespace TargetO.Kervaire

universe u

/-- The Kervaire conjecture from the frozen coefficient injectivity. -/
theorem kervaire_of_frozen (hF : type_of% @coefficient_injective.{u}) (A : Type u) [Group A] [Nontrivial A]
    (w : WordGroup A) : Nontrivial (RelatorQuotient w) := by
  set d : ℤ := exponentSum w with hd
  by_cases hu : Unimodular w
  · obtain ⟨a, ha⟩ := exists_ne (1 : A)
    refine ⟨⟨coefficientMap w a, 1, fun h => ha ?_⟩⟩
    exact hF A w hu (h.trans (map_one _).symm)
  · let n : ℕ := d.natAbs
    let φ : WordGroup A →* Multiplicative (ZMod n) :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp Monoid.Coprod.snd
    have hφw : φ w = 1 := by
      show Multiplicative.ofAdd ((Multiplicative.toAdd (Monoid.Coprod.snd w) : ℤ) : ZMod n) = 1
      rw [← ofAdd_zero]
      exact congrArg _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (Int.natAbs_dvd.2 dvd_rfl))
    have hle : relatorClosure w ≤ φ.ker := by
      unfold relatorClosure
      exact Subgroup.normalClosure_le_normal (by simpa using hφw)
    let ψ : RelatorQuotient w →* Multiplicative (ZMod n) := QuotientGroup.lift _ φ hle
    refine ⟨⟨QuotientGroup.mk (Monoid.Coprod.inr (Multiplicative.ofAdd 1)), 1, fun h => hu ?_⟩⟩
    have h1 : ψ (QuotientGroup.mk (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) = 1 := by rw [h, map_one]
    have h2 : ((1 : ℤ) : ZMod n) = 0 := by
      have : φ (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) = 1 := h1
      simpa [φ] using this
    have hn : n = 1 := by
      rw [Int.cast_one] at h2
      exact ZMod.subsingleton_iff.1 (subsingleton_of_zero_eq_one h2.symm)
    have : d = 1 ∨ d = -1 := by
      rcases Int.natAbs_eq d with h | h <;> [left; right] <;> rw [h] <;> simp [n] at hn <;> simp [hn]
    exact this

theorem closure_A (hF : type_of% @coefficient_injective.{u}) :
    (type_of% @ReaderA.reading_thm_main.{u}) ∧ (type_of% @ReaderA.reading_cor_kervaire.{u}) :=
  ⟨fun A _ w hw => hF A w hw, fun A _ _ w => kervaire_of_frozen hF A w⟩

theorem closure_B (hF : type_of% @coefficient_injective.{u}) :
    (type_of% @ReaderB.readingThm11.{u}) ∧ (type_of% @ReaderB.readingCor12.{u}) :=
  ⟨fun A _ w hw => hF A w hw, fun A _ _ w => kervaire_of_frozen hF A w⟩

theorem closure_C (hF : type_of% @coefficient_injective.{u}) :
    (type_of% @ReaderC.reading_kervaire_thm1_1.{u}) ∧ (type_of% @ReaderC.reading_kervaire_cor1_2.{u}) :=
  ⟨fun A _ w hw => hF A w hw, fun A _ _ w => kervaire_of_frozen hF A w⟩

end TargetO.Kervaire

#print axioms TargetO.Kervaire.closure_A
#print axioms TargetO.Kervaire.closure_B
#print axioms TargetO.Kervaire.closure_C
