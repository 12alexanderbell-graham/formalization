import Mathlib

/-!
# Conjugating a decomposition group keeps a cocycle principal on it (run 2026-12-23T0027Z)

Piece (T1) of the O176 ShaFiniteness transport (run README, piece list): the frozen statement and every blind reader
fix DIFFERENT embeddings `ℚ̄ → ℚ̄_v` (Mathlib's `IsAlgClosed.lift` inside `absoluteGaloisGroup.map` on the completion
types, versus each reader's own); two embeddings differ by some `g ∈ G_ℚ` and their decomposition groups are
conjugate by `g`. A crossed homomorphism principal on a subgroup is principal on every conjugate of it, with the
explicit point `g • Q - f g`. Plain algebra, for any group acting additively.
-/

namespace ConjTriv

variable {G M : Type*} [Group G] [AddCommGroup M] (ρ : G → M →+ M)
  (hmul : ∀ g h m, ρ (g * h) m = ρ g (ρ h m))

include hmul in
lemma cocycle_one {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (hone : ∀ m, ρ 1 m = m) : f 1 = 0 := by
  have := hf 1 1
  rw [mul_one, hone] at this
  have h2 : f 1 + f 1 = f 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

include hmul in
lemma cocycle_inv {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (hone : ∀ m, ρ 1 m = m) (g : G) :
    ρ g (f g⁻¹) = - f g := by
  have := hf g g⁻¹
  rw [mul_inv_cancel, cocycle_one ρ hmul hf hone] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

include hmul in
/-- If `f h = h • Q - Q` for every `h ∈ H`, then `f k = k • Q' - Q'` for every `k = g h g⁻¹`, with
`Q' = g • Q - f g`. -/
theorem principal_conj {f : G → M} (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (hone : ∀ m, ρ 1 m = m)
    (H : Set G) (Q : M) (hQ : ∀ h ∈ H, f h = ρ h Q - Q) (g : G) :
    ∀ h ∈ H, f (g * h * g⁻¹) = ρ (g * h * g⁻¹) (ρ g Q - f g) - (ρ g Q - f g) := by
  intro h hh
  have e : ∀ m, ρ (g * h * g⁻¹) (ρ g m) = ρ g (ρ h m) := fun m => by
    rw [hmul, hmul, ← hmul g⁻¹ g, inv_mul_cancel, hone]
  have e1 := e Q
  have e2 : ρ g (ρ h (f g⁻¹)) = - ρ (g * h * g⁻¹) (f g) := by
    rw [← e, cocycle_inv ρ hmul hf hone g, map_neg]
  rw [mul_assoc, hf, hf, hQ h hh, map_add, map_sub, e2, ← mul_assoc, map_sub, e1]
  abel

end ConjTriv

#print axioms ConjTriv.principal_conj
