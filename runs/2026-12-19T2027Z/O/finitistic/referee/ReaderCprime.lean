import Mathlib

/-
Corrected reading C' for O58 (run 2026-12-19T2027Z): reader C's file (runs/2026-11-27T1628Z/O/finitistic/C/reading.lean)
verbatim, except that `freeResLength` (free modules ⊕_{ι i} A) is replaced by `projResLength` (projective modules) and
`pdFree` is renamed `pdProj`; the two readings are stated as `Prop` definitions (no `sorry` in a closure module;
the referee saw them as `theorem … := sorry`, same statements). Closed in `CPrimeCor.lean` (Corollary 1.2).
-/

namespace ReaderCPrime

/-- A finite projective resolution of length n of the left A-module M: an exact sequence
0 → P_n → ⋯ → P_0 → M → 0 with every P_i a projective left A-module, d i : P_{i+1} → P_i, and
e : P_0 → M surjective, with ker e = im d_0, ker d_i = im d_{i+1}, and P_i = 0 for i > n.
(Corrected reading C': reader C's `freeResLength` with "free module ⊕_{ι i} A" replaced by
"projective module", nothing else changed; run 2026-12-19T2027Z.) -/
def projResLength (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) : Prop :=
  ∃ (P : ℕ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module A (P i))
    (_ : ∀ i, Module.Projective A (P i))
    (d : ∀ i, P (i + 1) →ₗ[A] P i) (e : P 0 →ₗ[A] M),
    Function.Surjective e ∧
    LinearMap.ker e = LinearMap.range (d 0) ∧
    (∀ i, LinearMap.ker (d i) = LinearMap.range (d (i + 1))) ∧
    (∀ i, n < i → ∀ x : P i, x = 0)

/-- Projective dimension pd_A M ∈ ℕ∞: the infimum of the lengths n of finite resolutions.
If no finite resolution exists the infimum over the empty set is ⊤ = ∞, which is the
text's "pd = ∞". -/
noncomputable def pdProj (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : projResLength A M n), (n : ℕ∞)

/-- Little finitistic dimension findim A: the supremum of pd_A N over finitely generated left
A-modules N with pd_A N < ∞. The set is nonempty (A itself, pd 0), so the supremum is
genuine; an unbounded set has supremum ⊤ in ℕ∞, which is the text's ∞. -/
noncomputable def findim (A : Type) [Ring A] : ℕ∞ :=
  sSup {x : ℕ∞ | ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N),
    Module.Finite A N ∧ pdProj A N < ⊤ ∧ x = pdProj A N}

/-- Big finitistic dimension Findim A: as findim, over all left A-modules N with pd_A N < ∞. -/
noncomputable def Findim (A : Type) [Ring A] : ℕ∞ :=
  sSup {x : ℕ∞ | ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N),
    pdProj A N < ⊤ ∧ x = pdProj A N}

/-- Theorem 1.1. There is a finite-dimensional unital complex algebra A such that for every
integer m ≥ 1 there is a finite-dimensional left A-module N_m with 2m - 2 ≤ pd_A N_m < ∞
(written 2m ≤ pd_A N_m + 2 to avoid ℕ subtraction). In particular findim A = ∞. -/
def reading_O58_thm1 : Prop :=
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A), FiniteDimensional ℂ A ∧
      (∀ m : ℕ, 1 ≤ m →
        ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module ℂ N)
          (_ : IsScalarTower ℂ A N),
          FiniteDimensional ℂ N ∧
          (2 * (m : ℕ∞)) ≤ pdProj A N + 2 ∧ pdProj A N < ⊤) ∧
      findim A = ⊤

/-- Corollary 1.2. There is a finite-dimensional unital complex algebra Λ with
findim Λ = Findim Λ = ∞ and findim Λ^op = Findim Λ^op = 0 (all left modules, Λ^op-left modules
being right Λ-modules). The two injective-generation sentences are NOT formalized; see the
comment block. -/
def reading_O58_cor2 : Prop :=
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra ℂ Λ), FiniteDimensional ℂ Λ ∧
      findim Λ = ⊤ ∧ Findim Λ = ⊤ ∧
      findim Λᵐᵒᵖ = 0 ∧ Findim Λᵐᵒᵖ = 0

end ReaderCPrime
