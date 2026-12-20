import Mathlib
/-!
# Points of a Weierstrass curve with nonzero discriminant over a finite field (run 2026-12-20T1227Z)

General tool (a general tool for any Weierstrass curve over a finite field) for the BSD closures (row O176): `#W(k) = 1 + #{(x, y) : W(x, y) = 0}` when `Δ ≠ 0`, and
`#{(x, y)} ≤ 2 #k` (each `x` gives at most two `y`). So the trace `a = #k + 1 - #W(k)` satisfies `|a| ≤ #k`,
which is what keeps a local factor `1 - a T + #k T²` nonzero for `|T| < #k^{-3/2}` (no Hasse bound needed).
Mathlib only.
-/
namespace BSDClosure
open WeierstrassCurve Polynomial

section
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

/-- Points of a curve with `Δ ≠ 0`: the point at infinity, or an affine solution (every one is nonsingular). -/
def pointEquivOption (hΔ : W.Δ ≠ 0) : W.Point ≃ Option {xy : k × k // W.Equation xy.1 xy.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some xy => .some xy.1.1 xy.1.2 ((W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 xy.2)
  left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

theorem card_point (hΔ : W.Δ ≠ 0) [Finite k] :
    Nat.card W.Point = Nat.card {xy : k × k // W.Equation xy.1 xy.2} + 1 := by
  have : Finite {xy : k × k // W.Equation xy.1 xy.2} := Subtype.finite
  have := Fintype.ofFinite {xy : k × k // W.Equation xy.1 xy.2}
  rw [Nat.card_congr (pointEquivOption W hΔ), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]

theorem finite_point [Finite k] (hΔ : W.Δ ≠ 0) : Finite W.Point :=
  Finite.of_equiv _ (pointEquivOption W hΔ).symm

open Classical in
/-- For a fixed `x`, the `y` with `W(x, y) = 0` are roots of a monic quadratic: at most two. -/
theorem card_fiber_le [Fintype k] (x : k) :
    (Finset.univ.filter fun y : k => W.Equation x y).card ≤ 2 := by
  classical
  let q : k[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hq : q.natDegree = 2 := by
    simp only [q]; compute_degree!
  have hq0 : q ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hq; exact absurd hq (by norm_num)
  have hsub : (Finset.univ.filter fun y : k => W.Equation x y) ⊆ q.roots.toFinset := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def]
    rw [WeierstrassCurve.Affine.equation_iff] at hy
    simp only [q, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination hy
  calc _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ = 2 := hq

open Classical in
theorem card_solutions_le [Fintype k] :
    Nat.card {xy : k × k // W.Equation xy.1 xy.2} ≤ 2 * Nat.card k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  have : (Finset.univ.filter fun xy : k × k => W.Equation xy.1 xy.2) =
      (Finset.univ : Finset k).biUnion fun x => (Finset.univ.filter fun y : k => W.Equation x y).map
        ⟨fun y => (x, y), fun a b h => by simpa using h⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨x, y, h, rfl⟩
    · rintro ⟨a, b, h, he⟩; cases he; exact h
  rw [this]
  calc _ ≤ ∑ x : k, ((Finset.univ.filter fun y : k => W.Equation x y).map
        ⟨fun y => (x, y), fun a b h => by simpa using h⟩).card := Finset.card_biUnion_le
    _ ≤ ∑ _x : k, 2 := Finset.sum_le_sum fun x _ => by rw [Finset.card_map]; exact card_fiber_le W x
    _ = 2 * Fintype.card k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The trace `a = #k + 1 - #W(k)` of a curve with `Δ ≠ 0` over a finite field satisfies `|a| ≤ #k`. -/
theorem abs_trace_le [Fintype k] (hΔ : W.Δ ≠ 0) :
    |((Nat.card k : ℤ) + 1 - Nat.card W.Point)| ≤ Nat.card k := by
  rw [card_point W hΔ]
  have h := card_solutions_le W
  push_cast
  rw [abs_le]; constructor <;> omega

/-- `#W(k) ≥ 1` (the point at infinity), as an integer bound used for `L(1) ≠ 0`. -/
theorem one_le_card_point [Finite k] (hΔ : W.Δ ≠ 0) : 1 ≤ Nat.card W.Point := by
  rw [card_point W hΔ]; omega

end

end BSDClosure
