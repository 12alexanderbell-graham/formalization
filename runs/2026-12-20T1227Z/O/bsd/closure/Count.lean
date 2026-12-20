import Mathlib
import Readings.BSDA
import Closure.BSDPointCount
/-!
# Reader A's `N_p` is the affine point count of the reduction (run 2026-12-20T1227Z; row O176)

`ReaderBSDA.NpW W p` counts pairs `0 ≤ x, y < p` with `p ∣ y² + a₁xy + a₃y - (x³ + a₂x² + a₄x + a₆)`; it equals the
number of affine solutions of `W mod p` over `ZMod p`, so `#(W mod p)(𝔽_p) = NpW W p + 1` when `p ∤ Δ`.
-/
namespace BSDClosure
open WeierstrassCurve

variable (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]

theorem equation_mod_iff (x y : ℕ) :
    (W.map (Int.castRingHom (ZMod p))).toAffine.Equation (x : ZMod p) (y : ZMod p) ↔
      (p : ℤ) ∣ ((y : ℤ) ^ 2 + W.a₁ * x * y + W.a₃ * y) - ((x : ℤ) ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  rw [Affine.equation_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero.symm.trans (by rfl)]
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast]
  push_cast
  rw [sub_eq_zero]

theorem NpW_eq :
    ReaderBSDA.NpW W p =
      Nat.card {xy : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ReaderBSDA.NpW]
  refine Finset.card_bij (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (equation_mod_iff W p x y).2 h.2
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h h'
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨(ZMod.natCast_eq_natCast_iff' x x' p).1 he.1 |> fun e => by
        rwa [Nat.mod_eq_of_lt h.1.1, Nat.mod_eq_of_lt h'.1.1] at e,
      (ZMod.natCast_eq_natCast_iff' y y' p).1 he.2 |> fun e => by
        rwa [Nat.mod_eq_of_lt h.1.2, Nat.mod_eq_of_lt h'.1.2] at e⟩
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(x.val, y.val), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y⟩, ?_⟩
    rw [← equation_mod_iff]; simpa using h

theorem card_point_mod (h : ¬ (p : ℤ) ∣ W.Δ) :
    Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point = ReaderBSDA.NpW W p + 1 := by
  have hΔ : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [map_Δ]; intro h0; exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  rw [card_point _ hΔ, NpW_eq]

end BSDClosure
