import Mathlib
import ComparatorChallenges.ExtendedRiemannHypothesis

/-!
Closure: OpenAI's frozen GRH (`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, stated for primitive
Dirichlet characters) implies the Riemann hypothesis in the open critical strip for EVERY Dirichlet
character (primitive or not). Route: `χ = changeLevel χ.primitiveCharacter`, and Mathlib's
`DirichletCharacter.LFunction_changeLevel` gives `L(χ, s) = L(χ', s) * ∏_{p ∣ N} (1 - χ'(p) p^{-s})`;
each Euler factor is nonzero for `0 < Re s`, and a strip point is not an integer, hence not a trivial zero.
-/

namespace TargetO.BigGRHAll

open DirichletCharacter

/-- For a prime `p` and `0 < Re s`, the Euler factor `1 - c * p^{-s}` with `‖c‖ ≤ 1` is nonzero. -/
lemma euler_factor_ne_zero {p : ℕ} (hp : p.Prime) {c s : ℂ} (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) :
    1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : c * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos hp.pos _
  have hlt : (p : ℝ) ^ (-s).re < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp.one_lt
    · simp only [Complex.neg_re]; linarith
  have : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hn]
    calc ‖c‖ * (p : ℝ) ^ (-s).re ≤ 1 * (p : ℝ) ^ (-s).re := by
          gcongr
      _ < 1 := by rw [one_mul]; exact hlt
  rw [h1, norm_one] at this
  exact lt_irrefl _ this

theorem grh_all_of_frozen : type_of% @OAI.NumberTheory.GRH.generalized_riemann_hypothesis →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
  intro grh N _ χ s hs0 hs1 hL
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter with hψ
  have hs_ne : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hs1; exact lt_irrefl _ hs1
  have hcl := LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs_ne)
  rw [hψ, changeLevel_primitiveCharacter] at hcl
  rw [hcl] at hL
  have hprod : ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact euler_factor_ne_zero (Nat.prime_of_mem_primeFactors hp) (ψ.norm_le_one _) hs0
  have hLψ : ψ.LFunction s = 0 := (mul_eq_zero.mp hL).resolve_right hprod
  refine grh χ.conductor ψ χ.primitiveCharacter_isPrimitive s hLψ ?_
  rintro ⟨n, -, rfl⟩
  simp only [Complex.intCast_re] at hs0 hs1
  have h0 : (0 : ℤ) < n := by exact_mod_cast hs0
  have h1 : n < (1 : ℤ) := by exact_mod_cast hs1
  omega

end TargetO.BigGRHAll

#print axioms TargetO.BigGRHAll.grh_all_of_frozen
