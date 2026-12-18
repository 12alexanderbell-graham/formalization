import OAI.Analysis.CoulombRadii.Main

/-!
# O150: non-vacuity of `generalized_outer_radii` reduced to one inequality (strict binding)

Run 2026-12-18T2227Z. The frozen theorem `OAI.NeutralAtom.generalized_outer_radii` assumes a family
`Ψ N` of normalized neutral ground states (`IsNormalizedGroundState (N+1) (Ψ N)`, every `N`). Run
2026-12-18T1827Z filed its non-vacuity as a classical blocker (Zhislin's theorem, "OpenAI's radii
library proves no existence theorem"). The library does prove conditional existence:
`OAI.Coulomb.atom_strict_binding_attained` (a minimizer exists when the `n`-electron bottom is strictly
below the `(n-1)`-electron one) and `OAI.NeutralAtom.fromH1_groundState` (a Coulomb ground state is a
frozen normalized ground state). So the hypothesis of the frozen theorem is satisfiable as soon as
the neutral atoms bind strictly, `E_Z(Z) < E_Z(Z-1)` for every `Z ≥ 1` (Zhislin 1960 for `n ≤ Z`;
not in Mathlib or in the release). This file proves that reduction at the pin.
What stays open is exactly `StrictNeutralBinding` (the release proves only its necessary bound
`n ≤ 3Z`, `atom_strict_sector_bound`).
-/

namespace IonNonVacuity

open OAI.Coulomb OAI.NeutralAtom

/-- Strict binding of every neutral atom: removing one electron from the neutral `Z`-electron
atom raises the bottom of the form (Zhislin's theorem in the case `n = Z`). -/
def StrictNeutralBinding : Prop :=
  ∀ (Z : ℕ) (hZ : 1 ≤ Z), sectorFormBottom (atom Z hZ) Z < sectorFormBottom (atom Z hZ) (Z - 1)

/-- A minimizer of the form at the bottom of the sector is a Coulomb ground state. -/
theorem groundState_of_attained (Z : ℕ) (hZ : 1 ≤ Z) (u : H1Vector Z) (ha : Antisymmetric u)
    (hm : mass u = 1) (hu : (form (atom Z hZ) u : EReal) = sectorFormBottom (atom Z hZ) Z) :
    GroundState (atom Z hZ) u := by
  refine ⟨ha, hm, ?_⟩
  have hZ0 : Z ≠ 0 := by omega
  unfold OAI.Coulomb.energy
  rw [if_neg hZ0]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨u, ha, hm, rfl⟩, ?_⟩
  rintro e ⟨v, hva, hvm, rfl⟩
  have hle : sectorFormBottom (atom Z hZ) Z ≤ (form (atom Z hZ) v : EReal) :=
    sInf_le ⟨v, hva, hvm, rfl⟩
  rw [← hu] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- Strict binding of the neutral atom `Z` gives a frozen normalized ground state for `Z`. -/
theorem exists_groundState_of_binding (Z : ℕ) (hZ : 1 ≤ Z)
    (hb : sectorFormBottom (atom Z hZ) Z < sectorFormBottom (atom Z hZ) (Z - 1)) :
    ∃ ψ : Wavefunction Z, IsNormalizedGroundState Z ψ := by
  obtain ⟨u, ha, hm, hu⟩ := atom_strict_binding_attained Z hZ (by omega) hb
  exact ⟨fromH1Wave u, fromH1_groundState Z hZ u (groundState_of_attained Z hZ u ha hm hu)⟩

/-- **Non-vacuity of the frozen radii theorem, modulo strict binding:** under
`StrictNeutralBinding` there is a family satisfying the hypothesis of
`generalized_outer_radii`, so its conclusion is not vacuous. -/
theorem radii_hypothesis_satisfiable (h : StrictNeutralBinding) :
    ∃ Ψ : (N : ℕ) → Wavefunction (N + 1), ∀ N, IsNormalizedGroundState (N + 1) (Ψ N) := by
  choose Ψ hΨ using fun N : ℕ => exists_groundState_of_binding (N + 1) (by omega) (h (N + 1) (by omega))
  exact ⟨Ψ, hΨ⟩

end IonNonVacuity

#print axioms IonNonVacuity.radii_hypothesis_satisfiable
