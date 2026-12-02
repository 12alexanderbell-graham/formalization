import Mathlib

open Matrix
open scoped ComplexOrder

namespace ReaderB

/-- `M_d(ℂ)`. -/
abbrev M (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ

/-- `id_k ⊗ F` on `M_k ⊗ M_a`, as block matrices indexed by `Fin k × Fin a`: the `(i,j)` block of the
image is `F` applied to the `(i,j)` block `W_{ij} = (W (i,r) (j,s))_{r,s}`. -/
def idTensor (k : ℕ) {a b : ℕ} (F : M a →ₗ[ℂ] M b) :
    Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ → Matrix (Fin k × Fin b) (Fin k × Fin b) ℂ :=
  fun W => Matrix.of fun (x y : Fin k × Fin b) =>
    F (Matrix.of fun r s : Fin a => W (x.1, r) (y.1, s)) x.2 y.2

/-- Complete positivity: `id_k ⊗ F` preserves positive semidefinite matrices for every `k ≥ 1`. -/
def CP {a b : ℕ} (F : M a →ₗ[ℂ] M b) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → (idTensor k F W).PosSemidef

/-- Coordinate transposition `T_b`, complex linear on `M_b`. -/
def Tr (b : ℕ) : M b →ₗ[ℂ] M b where
  toFun X := X.transpose
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- PPT: both `F` and `T_b ∘ F` are CP (no trace condition). -/
def PPT {a b : ℕ} (F : M a →ₗ[ℂ] M b) : Prop := CP F ∧ CP ((Tr b).comp F)

/-- Input-first Choi matrix `J(F) = ∑_{i,j} E_ij ⊗ F(E_ij)`, indexed by `Fin a × Fin b`
(first factor, the input reference, is the first index), `⊗` being `Matrix.kroneckerMap (· * ·)`. -/
noncomputable def Choi {a b : ℕ} (F : M a →ₗ[ℂ] M b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  ∑ i : Fin a, ∑ j : Fin a,
    Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ)) (F (Matrix.single i j (1 : ℂ)))

/-- Separable: a finite sum of product matrices `A_l ⊗ B_l` with `A_l`, `B_l` positive semidefinite. -/
def Separable {a b : ℕ} (W : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → M a) (B : Fin m → M b),
    (∀ l, (A l).PosSemidef ∧ (B l).PosSemidef) ∧
      W = ∑ l, Matrix.kroneckerMap (· * ·) (A l) (B l)

/-- Density operator: positive semidefinite of trace one. -/
def IsDensity {n : Type} [Fintype n] (W : Matrix n n ℂ) : Prop := W.PosSemidef ∧ W.trace = 1

/-- Entangled density operator: a density operator that is not separable. -/
def Entangled {a b : ℕ} (W : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  IsDensity W ∧ ¬ Separable W

/-- The range of `W` contains no nonzero product vector `x ⊗ y` (`x ≠ 0`, `y ≠ 0`). -/
def NoProductInRange {a b : ℕ} (W : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∀ (x : Fin a → ℂ) (y : Fin b → ℂ), x ≠ 0 → y ≠ 0 →
    ¬ ∃ w : Fin a × Fin b → ℂ, W.mulVec w = fun p => x p.1 * y p.2

/-- Entanglement breaking, as the text defines it: CP, and applying `id_k ⊗ F` to any positive
bipartite input (`W ⪰ 0` in `M_k ⊗ M_a`) gives a separable output (in `M_k ⊗ M_b`). -/
def EntanglementBreaking {a b : ℕ} (F : M a →ₗ[ℂ] M b) : Prop :=
  CP F ∧ ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → Separable (idTensor k F W)

/-- Trace-preserving. -/
def TracePreserving {a b : ℕ} (F : M a →ₗ[ℂ] M b) : Prop := ∀ X, (F X).trace = X.trace

/-- Choi criterion (cited equivalence): for CP `F`, entanglement breaking iff `J(F)` separable. -/
theorem readingChoiCriterion {a b : ℕ} (F : M a →ₗ[ℂ] M b) (hF : CP F) :
    EntanglementBreaking F ↔ Separable (Choi F) := sorry

/-- Theorem main-pair. -/
theorem readingMainPair :
    ∃ Φ₁ Φ₂ : M 10 →ₗ[ℂ] M 10, PPT Φ₁ ∧ PPT Φ₂ ∧
      Choi (Φ₂ ∘ₗ Φ₁) ≠ 0 ∧ NoProductInRange (Choi (Φ₂ ∘ₗ Φ₁)) ∧
      ¬ EntanglementBreaking (Φ₂ ∘ₗ Φ₁) := sorry

/-- Theorem main-channel: a trace-preserving PPT channel on `M_21` whose square is not
entanglement breaking. -/
theorem readingMainChannel :
    ∃ Θ : M 21 →ₗ[ℂ] M 21, PPT Θ ∧ TracePreserving Θ ∧ ¬ EntanglementBreaking (Θ ∘ₗ Θ) := sorry

/-- The unrestricted two-map PPT-composition conjecture: for all dimensions and all PPT maps
`Φ₁ : M_a → M_b`, `Φ₂ : M_b → M_c` (no trace-preservation or unitality), `Φ₂ ∘ Φ₁` is
entanglement breaking. -/
def PPTCompositionConjecture : Prop :=
  ∀ a b c : ℕ, ∀ (Φ₁ : M a →ₗ[ℂ] M b) (Φ₂ : M b →ₗ[ℂ] M c),
    PPT Φ₁ → PPT Φ₂ → EntanglementBreaking (Φ₂ ∘ₗ Φ₁)

/-- The conjecture is false. -/
theorem readingConjectureFalse : ¬ PPTCompositionConjecture := sorry

/-- Theorem main-state, first sentence, state part: an entangled density operator on
`ℂ¹⁰ ⊗ ℂ¹⁰` whose range contains no nonzero product vector. -/
theorem readingMainState :
    ∃ ρ : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ, Entangled ρ ∧ NoProductInRange ρ := sorry

/-!
Ambiguities and choices.
* `M_d` is `Matrix (Fin d) (Fin d) ℂ`; maps are `ℂ`-linear maps `M a →ₗ[ℂ] M b`; composition `∘ₗ`.
* `id_k ⊗ F` is written blockwise on `Fin k × Fin a`; first factor is `M_k`. No tensor product type.
* `⊗` of matrices is `Matrix.kroneckerMap (· * ·)`, index `(i, p)` with the first factor first, so
  `J(F)` is indexed by `Fin a × Fin b`, input first. Unnormalized (trace `a` for trace-preserving `F`).
* `PosSemidef` is Mathlib's, using the complex order (`ComplexOrder`, `0 ≤ z` iff `z` real nonnegative).
* Transpose `Tr b` is the coordinate transpose as a linear map. PPT: no trace condition.
* Separable: finite sum (any `m : ℕ`, including `0`, the zero matrix) of `A_l ⊗ B_l` with both
  positive semidefinite; "entangled" = density operator that is not separable (so the zero or
  non-normalized matrices are not "entangled" by this def).
* Product vector in the range: `x ⊗ y` with `x`, `y` both nonzero (so `x ⊗ y ≠ 0`); range of `W`
  is `{W w}` (`mulVec`), no `sInf`/`rank` used.
* Entanglement breaking: as the text's definition (CP plus separable images for all `k ≥ 1` and all
  PSD inputs); the Choi criterion is a separate cited theorem, for CP `F`. For `F` that is not CP,
  `EntanglementBreaking` is false by the first conjunct, so `¬ EB` alone could be vacuous without
  the PPT hypotheses; in `readingMainPair` the composition of CP maps is CP, so the failure is the
  separability part (not stated explicitly).
* Conjecture: read as quantified over all dimensions `a, b, c` (including degenerate `0`, where EB
  holds trivially) and all PPT maps, unrestricted. The original conjecture's exact scope (e.g.
  equal dimensions) is not in the excerpt; the negation I state only needs `a = b = c = 10`.
* Trace-preserving channel: PPT (hence CP) and `tr Θ(X) = tr X` for all `X`.
* `K_D`, protocols, and the quantitative gap in Theorem main-state are not formalized.
-/

end ReaderB
