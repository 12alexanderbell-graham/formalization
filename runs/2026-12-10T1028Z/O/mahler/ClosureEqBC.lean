import Mathlib
import Readings.Mahler
import ComparatorChallenges.SymmetricMahlerEquality
import Closure.MahlerEqBCLemmas

/-! # Target O, family O20: readers B and C's equality case against `symmetric_mahler_equality`
(run 2026-12-10T1028Z). Frozen statement taken with `type_of%`. Reader B: `vol K · vol K° = ofReal (4ⁿ/n!)`
↔ `K = T '' H`, `H` a reader-B Hanner polytope of `EuclideanSpace`, `T : E n ≃ₗ[ℝ] E n`. Reader C: the same
equation ↔ `K = T '' {x | (x i)ᵢ ∈ H}`, `H` a reader-C (coordinate-block) Hanner polytope, `T : E n ≃L[ℝ] E n`.
Both are the frozen iff for `toLp ⁻¹' K` (helpers in `Closure.MahlerEqBCLemmas`). -/

open MeasureTheory

namespace TargetO.MahlerEqBC

theorem closure_B_equality : (type_of% @OAI.SymmetricMahler.symmetric_mahler_equality) →
    (type_of% @ReaderB.readingMahlerEquality) := by
  intro h n hn K hK hsymm
  obtain ⟨hc, hconv, hint⟩ := hK
  rw [B_linear]
  exact euclid_eq h hn K hc hconv hsymm hint

theorem closure_C_equality : (type_of% @OAI.SymmetricMahler.symmetric_mahler_equality) →
    (type_of% @ReaderC.readingC_mahler_equality) := by
  intro h n hn K hK hsymm
  obtain ⟨hc, hconv, hint⟩ := hK
  rw [C_linear]
  exact euclid_eq h hn K hc hconv (fun x hx => (hsymm x).mp hx) hint

end TargetO.MahlerEqBC

#print axioms TargetO.MahlerEqBC.closure_B_equality
#print axioms TargetO.MahlerEqBC.closure_C_equality
