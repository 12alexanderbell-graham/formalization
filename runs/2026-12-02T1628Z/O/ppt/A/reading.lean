import Mathlib

/-!
# Reader A: PPT maps whose composition is not entanglement breaking (O113)

Blind reading of the abstract, the introduction and the foundations excerpt of
"Entanglement with zero distillable secret key in local dimension ten".
Only the statements are formalized; every theorem is left as `sorry`.
-/

namespace ReaderA

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

/-- The matrix algebra `M_d(ℂ)`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Matrices on `ℂ^m ⊗ ℂ^n`, indexed by pairs, first factor first. -/
abbrev BiMat (m n : ℕ) := Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ

/-- `id_k ⊗ F` acting on `M_k ⊗ M_a`, written on block matrices indexed by `Fin k × Fin a`:
the `(i, j)` block of the output is `F` applied to the `(i, j)` block of the input. -/
def idTensor (k : ℕ) {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) (W : BiMat k a) : BiMat k b :=
  Matrix.of fun ip jq => F (Matrix.of fun p q => W (ip.1, p) (jq.1, q)) ip.2 jq.2

/-- Complete positivity: `id_k ⊗ F` preserves positive (semidefinite) matrices for every `k ≥ 1`. -/
def IsCP {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ W : BiMat k a, W.PosSemidef → (idTensor k F W).PosSemidef

/-- The coordinate transpose `T_d(X) = Xᵀ` on `M_d`, as a complex-linear map. -/
def transposeMap (d : ℕ) : Mat d →ₗ[ℂ] Mat d where
  toFun X := Xᵀ
  map_add' X Y := Matrix.transpose_add X Y
  map_smul' c X := Matrix.transpose_smul c X

/-- PPT: both `F` and `T_b ∘ F` are CP (no trace condition). -/
def IsPPT {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  IsCP F ∧ IsCP (transposeMap b ∘ₗ F)

/-- The unnormalized input-first Choi matrix `J(F) = ∑ᵢⱼ E_ij ⊗ F(E_ij)`, with `⊗` the
Kronecker product `Matrix.kronecker`, rows/columns indexed by `(input index, output index)`. -/
def choi {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : BiMat a b :=
  ∑ i : Fin a, ∑ j : Fin a, (Matrix.single i j (1 : ℂ)) ⊗ₖ F (Matrix.single i j 1)

/-- Separable: a finite sum of positive product matrices `P ⊗ Q` with `P, Q ⪰ 0`. -/
def IsSeparable {m n : ℕ} (X : BiMat m n) : Prop :=
  ∃ (s : ℕ) (P : Fin s → Mat m) (Q : Fin s → Mat n),
    (∀ i, (P i).PosSemidef) ∧ (∀ i, (Q i).PosSemidef) ∧ X = ∑ i, P i ⊗ₖ Q i

/-- A density operator: a positive matrix of trace one. -/
def IsDensityOperator {m n : ℕ} (ρ : BiMat m n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Entangled: a density operator that is not separable. -/
def IsEntangled {m n : ℕ} (ρ : BiMat m n) : Prop :=
  IsDensityOperator ρ ∧ ¬ IsSeparable ρ

/-- The product vector `u ⊗ w ∈ ℂ^m ⊗ ℂ^n`. -/
def prodVec {m n : ℕ} (u : Fin m → ℂ) (w : Fin n → ℂ) : Fin m × Fin n → ℂ :=
  fun ip => u ip.1 * w ip.2

/-- The range (column space) of `X` contains no nonzero product vector. -/
def NoProductVectorInRange {m n : ℕ} (X : BiMat m n) : Prop :=
  ∀ (u : Fin m → ℂ) (w : Fin n → ℂ),
    prodVec u w ∈ LinearMap.range (Matrix.mulVecLin X) → prodVec u w = 0

/-- Entanglement breaking as the text defines it: a CP map such that applying it to one
(the second) subsystem of any positive bipartite input always gives a separable output. -/
def IsEB {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  IsCP F ∧ ∀ k : ℕ, 1 ≤ k → ∀ W : BiMat k a, W.PosSemidef → IsSeparable (idTensor k F W)

/-- Trace preserving. -/
def IsTracePreserving {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  ∀ X : Mat a, (F X).trace = X.trace

/-- The unrestricted two-map PPT-composition conjecture, as read from the text: for any two
PPT maps (possibly different, any dimensions, no trace preservation or unitality),
the composition is entanglement breaking. -/
def TwoMapPPTCompositionConjecture : Prop :=
  ∀ (a b c : ℕ) (Φ₁ : Mat a →ₗ[ℂ] Mat b) (Φ₂ : Mat b →ₗ[ℂ] Mat c),
    IsPPT Φ₁ → IsPPT Φ₂ → IsEB (Φ₂ ∘ₗ Φ₁)

/-- Same conjecture restricted to maps on a single algebra `M_d` (a weaker conjecture). -/
def TwoMapPPTCompositionConjectureSquare : Prop :=
  ∀ (d : ℕ) (Φ₁ Φ₂ : Mat d →ₗ[ℂ] Mat d), IsPPT Φ₁ → IsPPT Φ₂ → IsEB (Φ₂ ∘ₗ Φ₁)

/-- Theorem main-pair. -/
theorem reading_main_pair :
    ∃ Φ₁ Φ₂ : Mat 10 →ₗ[ℂ] Mat 10,
      IsPPT Φ₁ ∧ IsPPT Φ₂ ∧
      choi (Φ₂ ∘ₗ Φ₁) ≠ 0 ∧
      NoProductVectorInRange (choi (Φ₂ ∘ₗ Φ₁)) ∧
      ¬ IsEB (Φ₂ ∘ₗ Φ₁) := sorry

/-- Theorem main-channel: a trace-preserving PPT channel (PPT includes CP) on `M_21`
whose square is not entanglement breaking. -/
theorem reading_main_channel :
    ∃ Θ : Mat 21 →ₗ[ℂ] Mat 21,
      IsTracePreserving Θ ∧ IsPPT Θ ∧ ¬ IsEB (Θ ∘ₗ Θ) := sorry

/-- The construction disproves the unrestricted two-map PPT-composition conjecture. -/
theorem reading_not_conjecture : ¬ TwoMapPPTCompositionConjecture := sorry

/-- Already the equal-dimension version fails (the pair lives on `M_10`). -/
theorem reading_not_conjecture_square : ¬ TwoMapPPTCompositionConjectureSquare := sorry

/-- Theorem main-state, first sentence, state-level part only. -/
theorem reading_main_state :
    ∃ ρ : BiMat 10 10, IsEntangled ρ ∧ NoProductVectorInRange ρ := sorry

/-- The Choi criterion for entanglement breaking (cited lemma, separate statement). -/
theorem reading_choi_criterion {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) (hF : IsCP F) :
    IsEB F ↔ IsSeparable (choi F) := sorry

/-- The cited Choi criterion for complete positivity. -/
theorem reading_choi_cp {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) :
    IsCP F ↔ (choi F).PosSemidef := sorry

end

end ReaderA

/-
Ambiguities and choices.

* `M_d(ℂ)` is `Matrix (Fin d) (Fin d) ℂ`; maps are `ℂ`-linear maps `Mat a →ₗ[ℂ] Mat b`.
* "Positive matrices" are read as positive semidefinite (`Matrix.PosSemidef`, using the scoped
  `ComplexOrder` partial order on `ℂ`, so `0 ≤ z` means `z` real and nonnegative).
* `id_k ⊗ F` on `M_k ⊗ M_a` is written on matrices indexed by `Fin k × Fin a`: the `(i,j)` block
  `p q ↦ W (i,p) (j,q)` is sent to `F` of it. This is the unique linear map sending
  `E_ij ⊗ X` to `E_ij ⊗ F X`. CP quantifies over `k ≥ 1` as written (`k = 0` would be vacuous).
* `T_b` is the complex-linear (not conjugate) transpose, as in the foundations section.
* PPT = `F` CP and `T_b ∘ F` CP; no trace or unitality condition.
* Choi matrix: `J(F) = ∑ E_ij ⊗ F(E_ij)` with `Matrix.single i j 1` for `E_ij` and the Kronecker
  product `⊗ₖ`; the index of `J(F)` is `(input index, output index)` = input first, unnormalized.
* Separable: a finite sum (`Fin s`, any `s`, including the empty sum) of `P ⊗ Q` with `P, Q`
  positive semidefinite. "Positive product matrices" could also mean PSD matrices of the form
  `P ⊗ Q` with arbitrary `P, Q`; a PSD nonzero `P ⊗ Q` equals `(±P) ⊗ (±Q)` with both PSD, so the
  two readings agree.
* Entangled = density operator that is not separable (the text defines it for density
  operators). Density operator = PSD with trace one.
* "Range contains no nonzero product vector": the column space `LinearMap.range (mulVecLin X)`
  contains no `u ⊗ w` other than `0` (note `u ⊗ w = 0` iff `u = 0` or `w = 0`).
* Entanglement breaking: the text's definition (CP, and `(id_k ⊗ F)(W)` separable for every
  `k ≥ 1` and every PSD `W` in `M_k ⊗ M_a`); "applying it to one subsystem" is read as the second
  tensor factor, matching the `id_k ⊗ F` convention. The text's equivalence with separability
  of the Choi matrix is a separate theorem `reading_choi_criterion`.
* "In particular ... not entanglement breaking" is included as a conjunct of main-pair.
* A "channel" in main-channel is read as CP and trace preserving; CP is part of PPT.
* The unrestricted two-map PPT-composition conjecture is read as: for all dimensions and all
  PPT maps `Φ₁ : M_a → M_b`, `Φ₂ : M_b → M_c` (possibly different, with no trace preservation
  or unitality), `Φ₂ ∘ Φ₁` is entanglement breaking. Its negation is stated, and also the
  negation of the weaker equal-dimension version (which is what the `M_10` pair refutes
  directly; it implies the first negation).
* Main-state: only "entangled density operator on `ℂ^10 ⊗ ℂ^10` whose range contains no
  nonzero product vector"; `K_D` and the protocols are not formalized.
* Junk values: no division (the normalization `Z / tr Z` is not used; existence of a density
  operator is stated directly), no ℕ subtraction, no infinite cardinalities.
-/
