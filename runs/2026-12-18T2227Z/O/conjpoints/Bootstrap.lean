import Mathlib

/-!
# A `C²` solution of a smooth second-order ODE is `C^∞` (general tool)

Run 2026-12-18T2227Z, for O143 reader A (whose geodesics and Jacobi fields are only `C²`, while
OpenAI's `IsGeodesicOn`/`IsJacobiFieldOn` ask for `C^∞`). If `x` is `C²` on an open `U`,
`f` is `C^∞` on an open `S`, `(x t, x' t) ∈ S` and `x'' t = f (x t, x' t)` on `U`, then `x` is `C^∞`
on `U`. General tool.
-/

open scoped ContDiff

namespace Bootstrap

theorem succ_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set ℝ} (hU : IsOpen U)
    (k : ℕ) {g : ℝ → V} :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g U ↔ DifferentiableOn ℝ g U ∧ ContDiffOn ℝ (k : ℕ∞ω) (deriv g) U := by
  have := contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (k : ℕ∞ω)) hU (f := g)
  rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by push_cast; rfl, this]
  simp

theorem contDiffOn_of_ode {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set ℝ}
    (hU : IsOpen U) {S : Set (V × V)} {f : V × V → V} (hf : ContDiffOn ℝ ∞ f S)
    {x : ℝ → V} (hx : ContDiffOn ℝ 2 x U) (hS : ∀ t ∈ U, (x t, deriv x t) ∈ S)
    (heq : ∀ t ∈ U, deriv (deriv x) t = f (x t, deriv x t)) : ContDiffOn ℝ ∞ x U := by
  rw [contDiffOn_infty]
  have key : ∀ n : ℕ, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) x U := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hd1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (deriv x) U := ((succ_iff hU (n + 1)).1 ih).2
      have hpair : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun t => (x t, deriv x t)) U :=
        (ih.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))).prodMk hd1
      have hfx : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun t => f (x t, deriv x t)) U :=
        (hf.of_le (by exact_mod_cast le_top)).comp hpair (fun t ht => hS t ht)
      have hd2 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (deriv (deriv x)) U :=
        hfx.congr fun t ht => heq t ht
      have hd1' : ContDiffOn ℝ ((n + 1 + 1 : ℕ) : ℕ∞ω) (deriv x) U :=
        (succ_iff hU (n + 1)).2 ⟨hd1.differentiableOn (by simp), hd2⟩
      exact (succ_iff hU (n + 2)).2 ⟨ih.differentiableOn (by simp), hd1'⟩
  intro n
  exact (key n).of_le (by exact_mod_cast (by omega : n ≤ n + 2))

end Bootstrap

#print axioms Bootstrap.contDiffOn_of_ode
