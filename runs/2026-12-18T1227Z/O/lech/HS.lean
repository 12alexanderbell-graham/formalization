import Mathlib
import Readings.Lech
import ComparatorChallenges.DuttaDomain

/-! # Target O, family O104: the Hilbert–Samuel multiplicity bridge (run 2026-12-18T1227Z)

First bridge of the Dutta-corollary closure (`PLAN.md`): each reader's multiplicity predicate determines OpenAI's
frozen `OAI.Lech.multiplicity` (a `limUnder` of `normalizedColength`): the readers' Krull dimension `d` is the
frozen `dimension` (`WithBot.unbotD 0` of `ringKrullDim`, then `toNat`), their sequence is the frozen one term by
term, and a limit that exists is the `limUnder`. So a reader's `e` is the frozen `multiplicity R`. -/

namespace TargetO.LechHS

open Filter Topology IsLocalRing

theorem dimension_eq {A : Type*} [CommRing A] {d : ℕ}
    (h : ringKrullDim A = ((d : ℕ∞) : WithBot ℕ∞)) : OAI.Lech.dimension A = d := by
  simp [OAI.Lech.dimension, h]

/-- Reader C's multiplicity is the frozen one. -/
theorem multiplicity_eq_C {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ} {e : ℝ}
    (h : ReaderC.IsHSMultiplicity R d e) : OAI.Lech.multiplicity R = e := by
  obtain ⟨hd, -, ht⟩ := h
  have hseq : OAI.Lech.normalizedColength R = fun N : ℕ =>
      ((d.factorial : ℝ) * ((Module.length R (R ⧸ (maximalIdeal R) ^ N)).toNat : ℝ)) / (N : ℝ) ^ d := by
    funext N; simp [OAI.Lech.normalizedColength, OAI.Lech.colength, dimension_eq hd]
  rw [OAI.Lech.multiplicity, hseq]; exact ht.limUnder_eq

/-- Reader B's multiplicity is the frozen one. -/
theorem multiplicity_eq_B {R : Type*} [CommRing R] [IsLocalRing R] {e : ℝ}
    (h : ReaderB.IsHSMultiplicity R e) : OAI.Lech.multiplicity R = e := by
  obtain ⟨d, hd, -, ht⟩ := h
  have hd' : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞) := by rw [hd]; rfl
  have hseq : OAI.Lech.normalizedColength R = fun N : ℕ =>
      (d.factorial : ℝ) * ((Module.length R (R ⧸ (maximalIdeal R) ^ N)).toNat : ℝ) / (N : ℝ) ^ d := by
    funext N; simp [OAI.Lech.normalizedColength, OAI.Lech.colength, dimension_eq hd']
  rw [OAI.Lech.multiplicity, hseq]; exact ht.limUnder_eq

/-- Reader A's multiplicity is the frozen one. -/
theorem multiplicity_eq_A {R : Type} [CommRing R] [IsLocalRing R] {e : ℝ}
    (h : ReaderA.IsHSMultiplicity R e) : OAI.Lech.multiplicity R = e := by
  obtain ⟨d, ℓ, hd, hℓ, ht⟩ := h
  have hseq : OAI.Lech.normalizedColength R = fun N : ℕ => ((d.factorial : ℝ) * (ℓ N : ℝ)) / (N : ℝ) ^ d := by
    funext N; simp [OAI.Lech.normalizedColength, OAI.Lech.colength, dimension_eq hd, hℓ N]
  rw [OAI.Lech.multiplicity, hseq]; exact ht.limUnder_eq

end TargetO.LechHS

#print axioms TargetO.LechHS.multiplicity_eq_A
#print axioms TargetO.LechHS.multiplicity_eq_B
#print axioms TargetO.LechHS.multiplicity_eq_C
