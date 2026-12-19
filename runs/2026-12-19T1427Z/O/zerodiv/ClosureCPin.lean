import Mathlib
import Readings.zerodiv
import ComparatorChallenges.TorsionFreeZeroDivisors

/-! # Target O, family O45: reader C's torsion-free readings, with the Mathlib drift of `IsMulTorsionFree` undone
(run 2026-12-19T1427Z).

Reader C wrote its readings (`runs/2026-11-27T1428Z/O/zerodiv/closure/Readings.lean`) against this repository's
Mathlib, where `IsMulTorsionFree G` was the commuting-roots form, equivalent for groups to "no nontrivial element of
finite order" (`tf_iff_mulTorsionFree`, run 2026-11-27T1428Z, compiled then). C's own text says what it meant:
ambiguity note 1, "'Torsion-free': Mathlib's `IsMulTorsionFree G` (no nontrivial element of finite order ...)". At
OpenAI's pin (Mathlib d13f23b) the same name means unique roots (`∀ n ≠ 0, Injective (· ^ n)`), strictly stronger
for non-abelian groups, so the same text elaborated at the pin claims more than C wrote and more than the paper
says (the paper: torsion-free). The difference is the toolchain's, not the reader's and not OpenAI's.

Here C's two torsion-free readings are restated with C's stated meaning, `∀ g, IsOfFinOrder g → g = 1`, every
other word of C's statements unchanged, and closed from the frozen `MainTheorem` (taken by name, as a hypothesis, like the other O45 closures; the replay
supplies OpenAI's proof). C's "Moreover"
and conjoined readings (a finite simplicial complex model of the classifying space) are not touched: they stay open
on the triangulation of the frozen CW complex. Whether OpenAI's group has unique roots is not settled here.
Standard axioms only. -/

namespace ReaderCPin

/-- Reader C's stated meaning of "torsion-free" (its ambiguity note 1): no nontrivial element of finite order. -/
def TorsionFreeC (G : Type) [Group G] : Prop := ∀ g : G, IsOfFinOrder g → g = 1

/-- `ReaderC.reading_zerodiv_thm1_1_part1`, with `TorsionFreeC` for `IsMulTorsionFree`. -/
def reading_zerodiv_thm1_1_part1 : Prop :=
  ∃ (G : Type) (_ : Group G), TorsionFreeC G ∧ Group.IsFinitelyPresented G ∧
    ∃ α β : MonoidAlgebra (ZMod 2) G, α ≠ 0 ∧ β ≠ 0 ∧ α * β = 0

/-- `ReaderC.reading_kaplansky_is_false`, with `TorsionFreeC` for `IsMulTorsionFree`. -/
def reading_kaplansky_is_false : Prop :=
  ¬ (∀ (K : Type) [Field K] (G : Type) [Group G],
      TorsionFreeC G →
      ∀ α β : MonoidAlgebra K G, α ≠ 0 → β ≠ 0 → α * β ≠ 0)

end ReaderCPin

namespace TargetO.ZeroDivCPin

open OAI.TorsionFreeZeroDivisors

theorem tf_iff_C (G : Type) [Group G] : TorsionFree G ↔ ReaderCPin.TorsionFreeC G := by
  constructor
  · intro h g hfin
    obtain ⟨n, hn, hgn⟩ := hfin.exists_pow_eq_one
    exact h g n hn hgn
  · intro h g n hn hgn
    exact h g (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hgn⟩)

theorem C_thm (H : MainTheorem) : ReaderCPin.reading_zerodiv_thm1_1_part1 := by
  obtain ⟨G, _, hfp, htf, -, α, β, hα, hβ, h⟩ := H
  exact ⟨G, _, (tf_iff_C G).1 htf, hfp, α, β, hα, hβ, h⟩

theorem C_false (H : MainTheorem) : ReaderCPin.reading_kaplansky_is_false := by
  obtain ⟨G, _, -, htf, -, α, β, hα, hβ, h⟩ := H
  intro K
  exact K (ZMod 2) G ((tf_iff_C G).1 htf) α β hα hβ h

end TargetO.ZeroDivCPin

#print axioms TargetO.ZeroDivCPin.tf_iff_C
#print axioms TargetO.ZeroDivCPin.C_thm
#print axioms TargetO.ZeroDivCPin.C_false
