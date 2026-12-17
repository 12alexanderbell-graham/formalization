import Mathlib

/-! # O127 rational form, step 1 (run 2026-12-17T0227Z): Kummer's cubic sum as two Gauss sums.

For a finite field `F`, a multiplicative character `χ` with `χ³ = 1`, `χ ≠ 1`, and a nontrivial additive
character `ψ`:  `∑ₓ ψ(x³) = g(χ, ψ) + g(χ², ψ)`.

Proof by counting, with no group theory beyond the degree bound: `N(y) = #{x | x³ = y}` is at most
`a(y) = 1 + χ(y) + χ(y)²` (`a(0) = 1`; `a(y) = 3` when `χ(y) = 1`, which holds whenever `y` is a cube, and
`N(y) ≤ 3` by the degree of `X³ - y`; `a(y) = 0` otherwise), and both sum to `|F|` (`∑ χ = ∑ χ² = 0`), so
`N = a`. Then `∑ₓ ψ(x³) = ∑_y N(y) ψ(y) = ∑ ψ + g(χ) + g(χ²)` and `∑ ψ = 0`.

Used by the next step: at a primary prime `π` of prime norm `p`, `F = ℤ[ω]/(π) ≅ 𝔽_p`, `χ` the cubic residue
character, `ψ = e(Tr(·/π))`, so Kummer's `S_p` is `√p (G(π) + G(π̄))` (OpenAI's `gaussAtPrime_conjugate` and
cubic reciprocity give `χ_π(π̄) = 1`). Not on a manifest line yet: no reading is closed by this file alone. -/

namespace KummerCube

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `1 + z + z² ∈ {3, 0}` for a cube root of unity `z`. -/
theorem one_add_add_sq {z : ℂ} (hz : z ^ 3 = 1) : 1 + z + z ^ 2 = if z = 1 then 3 else 0 := by
  split_ifs with h
  · rw [h]; norm_num
  · have : (z - 1) * (1 + z + z ^ 2) = 0 := by ring_nf; rw [hz]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) h
    · exact h1

/-- The count `a(y)`. -/
noncomputable def acount (χ : MulChar F ℂ) (y : F) : ℕ :=
  if y = 0 then 1 else if χ y = 1 then 3 else 0

theorem acount_cast (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (y : F) :
    (acount χ y : ℂ) = 1 + χ y + (χ ^ 2) y := by
  rw [MulChar.pow_apply' χ two_ne_zero]
  unfold acount
  by_cases hy : y = 0
  · subst hy; simp [MulChar.map_zero]
  · have hz : χ y ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ three_ne_zero, hχ3, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
    rw [if_neg hy, one_add_add_sq hz]
    split_ifs <;> simp

theorem card_cube_le (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (y : F) :
    (univ.filter fun x : F => x ^ 3 = y).card ≤ acount χ y := by
  unfold acount
  by_cases hy : y = 0
  · subst hy
    rw [if_pos rfl]
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [pow_eq_zero_iff three_ne_zero] at ha hb
    rw [ha, hb]
  · rw [if_neg hy]
    by_cases hc : ∃ x : F, x ^ 3 = y
    · obtain ⟨x, rfl⟩ := hc
      have h1 : χ (x ^ 3) = 1 := by
        rw [map_pow, ← MulChar.pow_apply' χ three_ne_zero, hχ3,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr (by rintro rfl; exact hy (by ring)))]
      rw [if_pos h1]
      calc (univ.filter fun z : F => z ^ 3 = x ^ 3).card
          ≤ (Polynomial.nthRootsFinset 3 (x ^ 3)).card := by
            apply card_le_card
            intro z hz
            simp only [mem_filter, mem_univ, true_and] at hz
            exact (Polynomial.mem_nthRootsFinset (by norm_num) _).mpr hz
        _ ≤ 3 := by
            unfold Polynomial.nthRootsFinset
            exact le_trans (by convert Multiset.toFinset_card_le (Polynomial.nthRoots 3 (x ^ 3)))
              (Polynomial.card_nthRoots 3 _)
    · have : (univ.filter fun x : F => x ^ 3 = y) = ∅ := by
        ext x; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => hc ⟨x, h⟩
      rw [this, card_empty]; exact Nat.zero_le _

theorem card_cube_eq (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (hχ : χ ≠ 1) (y : F) :
    (univ.filter fun x : F => x ^ 3 = y).card = acount χ y := by
  have hχ2 : χ ^ 2 ≠ 1 := by
    intro h2; apply hχ
    have : χ = χ ^ 3 * (χ ^ 2)⁻¹ := by group
    rw [this, hχ3, h2, inv_one, mul_one]
  have hsumN : ∑ y : F, (univ.filter fun x : F => x ^ 3 = y).card = Fintype.card F := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x : F => x ^ 3) (t := univ)]
    intro x _; exact mem_coe.mpr (mem_univ _)
  have hsumA : ∑ y : F, acount χ y = Fintype.card F := by
    have h : ((∑ y : F, acount χ y : ℕ) : ℂ) = (Fintype.card F : ℂ) := by
      push_cast
      simp_rw [acount_cast χ hχ3]
      rw [sum_add_distrib, sum_add_distrib, MulChar.sum_eq_zero_of_ne_one hχ,
        MulChar.sum_eq_zero_of_ne_one hχ2]
      simp
    exact_mod_cast h
  have hall := (sum_eq_sum_iff_of_le (s := univ) (fun y _ => card_cube_le χ hχ3 y)).mp
    (hsumN.trans hsumA.symm)
  exact hall y (mem_univ y)

/-- **Kummer's cubic sum.** `∑ₓ ψ(x³) = g(χ, ψ) + g(χ², ψ)`. -/
theorem sum_cube (χ : MulChar F ℂ) (hχ3 : χ ^ 3 = 1) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    ∑ x : F, ψ (x ^ 3) = gaussSum χ ψ + gaussSum (χ ^ 2) ψ := by
  rw [← sum_fiberwise univ (fun x : F => x ^ 3) (fun x => ψ (x ^ 3))]
  have hfib : ∀ y : F, ∑ x ∈ univ.filter (fun x : F => x ^ 3 = y), ψ (x ^ 3) =
      (1 + χ y + (χ ^ 2) y) * ψ y := by
    intro y
    rw [sum_congr rfl (g := fun _ => ψ y) (fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx; rw [hx]),
      sum_const, card_cube_eq χ hχ3 hχ y, nsmul_eq_mul, acount_cast χ hχ3]
  simp_rw [hfib, add_mul, sum_add_distrib, one_mul, AddChar.sum_eq_zero_of_ne_one hψ, zero_add]
  rfl

end KummerCube

#print axioms KummerCube.sum_cube
