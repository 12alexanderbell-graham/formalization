import Mathlib

/-! # general tool: degree ≤ 2 polynomials and products of affine coordinates (run 2026-12-18T1227Z)

`classify`: a monomial of degree ≤ 2 is `sng α + sng β` (`sng none = 0`, `sng (some j) = single j 1`).
`vanish_quad`: if points `x i` have coordinates that are fixed linear combinations of `z i : Option (Fin k) → ℝ`
with `z i none = 1`, and `∑ i, c i * (z i γ * z i δ) = 0` for all `γ δ`, then `∑ i, c i * p (x i) = 0` for every
real polynomial `p` of total degree ≤ 2. -/

namespace TargetO.QuadAlg

open MvPolynomial

/-- `sng none = 0`, `sng (some j) = single j 1`. -/
noncomputable def sng {d : ℕ} : Option (Fin d) → (Fin d →₀ ℕ)
  | none => 0
  | some j => Finsupp.single j 1

/-- general tool: a monomial of total degree at most two is a sum of at most two unit monomials. -/
theorem classify {d : ℕ} (m : Fin d →₀ ℕ) (hm : Finsupp.degree m ≤ 2) :
    ∃ α β : Option (Fin d), m = sng α + sng β := by
  by_cases h0 : m = 0
  · exact ⟨none, none, by simp [sng, h0]⟩
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
  have hj1 : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  set m1 := m - Finsupp.single j 1 with hm1
  have hm1e : m = m1 + Finsupp.single j 1 := (tsub_add_cancel_of_le hj1).symm
  have hd1 : Finsupp.degree m1 ≤ 1 := by
    have := hm; rw [hm1e, map_add, Finsupp.degree_single] at this; omega
  by_cases h1 : m1 = 0
  · exact ⟨some j, none, by rw [hm1e, h1]; simp [sng]⟩
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp h1
  have hl1 : Finsupp.single l 1 ≤ m1 := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hl)
  set m2 := m1 - Finsupp.single l 1 with hm2
  have hm2e : m1 = m2 + Finsupp.single l 1 := (tsub_add_cancel_of_le hl1).symm
  have hd2 : Finsupp.degree m2 = 0 := by
    have := hd1; rw [hm2e, map_add, Finsupp.degree_single] at this; omega
  rw [Finsupp.degree_eq_zero_iff] at hd2
  exact ⟨some l, some j, by rw [hm1e, hm2e, hd2]; simp [sng]⟩

/-- `Y none = 1`, `Y (some j) = X j`. -/
noncomputable def Y {d : ℕ} : Option (Fin d) → MvPolynomial (Fin d) ℝ
  | none => 1
  | some j => X j

theorem Y_eq {d : ℕ} (α : Option (Fin d)) : Y α = monomial (sng α) 1 := by
  cases α with
  | none => simp [Y, sng]
  | some j => rfl

/-- Coordinates with the constant `1` in front. -/
def yc {d : ℕ} (x : Fin d → ℝ) : Option (Fin d) → ℝ
  | none => 1
  | some j => x j

theorem aeval_Y {d : ℕ} (x : Fin d → ℝ) (α : Option (Fin d)) : aeval x (Y α) = yc x α := by
  cases α with
  | none => simp [Y, yc]
  | some j => simp [Y, yc]

/-- the bilinear step: products of two fixed linear combinations of the `z i` are annihilated by `c`. -/
theorem prod_vanish {s k : ℕ} (z : Fin s → Option (Fin k) → ℝ) (c : Fin s → ℝ)
    (hc : ∀ γ δ, ∑ i, c i * (z i γ * z i δ) = 0) (M N : Option (Fin k) → ℝ) :
    ∑ i, c i * ((∑ γ, M γ * z i γ) * (∑ δ, N δ * z i δ)) = 0 := by
  have : ∀ i, c i * ((∑ γ, M γ * z i γ) * (∑ δ, N δ * z i δ)) =
      ∑ γ, ∑ δ, M γ * N δ * (c i * (z i γ * z i δ)) := by
    intro i
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun δ _ => ?_
  rw [← Finset.mul_sum, hc, mul_zero]

/-- general tool: see the module docstring. -/
theorem vanish_quad {s k d : ℕ} (z : Fin s → Option (Fin k) → ℝ) (hz : ∀ i, z i none = 1) (c : Fin s → ℝ)
    (hc : ∀ γ δ, ∑ i, c i * (z i γ * z i δ) = 0) (x : Fin s → Fin d → ℝ)
    (hx : ∀ j, ∃ M : Option (Fin k) → ℝ, ∀ i, x i j = ∑ γ, M γ * z i γ)
    (p : MvPolynomial (Fin d) ℝ) (hp : p ∈ restrictTotalDegree (Fin d) ℝ 2) :
    ∑ i, c i * aeval (x i) p = 0 := by
  classical
  have hy : ∀ α : Option (Fin d), ∃ M : Option (Fin k) → ℝ, ∀ i, yc (x i) α = ∑ γ, M γ * z i γ := by
    intro α
    cases α with
    | none =>
      refine ⟨fun γ => if γ = none then 1 else 0, fun i => ?_⟩
      simp [yc, hz i]
    | some j =>
      obtain ⟨M, hM⟩ := hx j
      exact ⟨M, fun i => by simp [yc, hM i]⟩
  have hmono : ∀ m ∈ p.support, ∑ i, c i * aeval (x i) (monomial m (1 : ℝ)) = 0 := by
    intro m hm
    have hdeg : Finsupp.degree m ≤ 2 := by
      rw [mem_restrictTotalDegree] at hp
      exact le_trans (le_totalDegree hm) hp
    obtain ⟨α, β, rfl⟩ := classify m hdeg
    obtain ⟨M, hM⟩ := hy α
    obtain ⟨N, hN⟩ := hy β
    have : ∀ i, aeval (x i) (monomial (sng α + sng β) (1 : ℝ)) =
        (∑ γ, M γ * z i γ) * (∑ δ, N δ * z i δ) := by
      intro i
      rw [← hM i, ← hN i, ← aeval_Y, ← aeval_Y, ← map_mul, Y_eq, Y_eq, monomial_mul_monomial, mul_one]
    simp_rw [this]
    exact prod_vanish z c hc M N
  conv_lhs => rw [p.as_sum]
  have : ∀ i, aeval (x i) (∑ m ∈ p.support, monomial m (p.coeff m)) =
      ∑ m ∈ p.support, p.coeff m * aeval (x i) (monomial m (1 : ℝ)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, aeval_monomial]
    simp
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := hmono m hm
  calc ∑ i, c i * (p.coeff m * aeval (x i) (monomial m (1 : ℝ)))
      = p.coeff m * ∑ i, c i * aeval (x i) (monomial m (1 : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h, mul_zero]

end TargetO.QuadAlg

#print axioms TargetO.QuadAlg.vanish_quad
