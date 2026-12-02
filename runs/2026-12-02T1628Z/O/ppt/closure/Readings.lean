import Mathlib

/-! Target O, run 2026-12-02T1628Z: readers A, B, C of ppt, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/ppt/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T1628Z/O/ppt/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1628Z/O/ppt/C/reading.lean

open scoped ComplexOrder

namespace ReaderC

noncomputable section

/-! Reading statements for the PPT family (O113).
M_d(ℂ) is `Matrix (Fin d) (Fin d) ℂ`; ℂ^a ⊗ ℂ^b is indexed by `Fin a × Fin b`.
Notes on choices are at the end. -/

/-- M_d(ℂ). -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The coordinate transpose T_d : M_d → M_d, complex-linear. -/
def Tr (d : ℕ) : Mat d →ₗ[ℂ] Mat d :=
  (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap

/-- id_k ⊗ F on M_k ⊗ M_a (indexed by Fin k × Fin a), applied to a block matrix W:
the (i, j) block of W, an a × a matrix, is sent through F. The result is indexed by
Fin k × Fin b, with first factor the k-index. -/
def idTimes {a b : ℕ} (k : ℕ) (F : Mat a →ₗ[ℂ] Mat b)
    (W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    Matrix (Fin k × Fin b) (Fin k × Fin b) ℂ :=
  fun x y => F (Matrix.of fun p q => W (x.1, p) (y.1, q)) x.2 y.2

/-- Completely positive: id_k ⊗ F preserves positive semidefinite matrices for every k ≥ 1. -/
def IsCP {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → (idTimes k F W).PosSemidef

/-- PPT: both F and T_b ∘ F are completely positive. No trace condition. -/
def IsPPT {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  IsCP F ∧ IsCP ((Tr b).comp F)

/-- The unnormalized input-first Choi matrix J(F) = Σ_{i,j} E_ij ⊗ F(E_ij) in
M_a ⊗ M_b, indexed by Fin a × Fin b (first factor the input reference).
`Matrix.kronecker A B` has entries ((i, r), (j, s)) ↦ A i j * B r s. -/
def choi {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  ∑ i : Fin a, ∑ j : Fin a,
    Matrix.kronecker (Matrix.single i j (1 : ℂ)) (F (Matrix.single i j (1 : ℂ)))

/-- Separable: a finite sum of positive product matrices A ⊗ B with A, B positive semidefinite. -/
def IsSeparableM {p q : Type} (M : Matrix (p × q) (p × q) ℂ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Matrix p p ℂ) (B : Fin m → Matrix q q ℂ),
    (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧
    M = ∑ i : Fin m, Matrix.kronecker (A i) (B i)

/-- The product vector x ⊗ y in ℂ^a ⊗ ℂ^b. -/
def productVec {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun p => x p.1 * y p.2

/-- The range of M contains no nonzero product vector. -/
def NoProductInRange {a b : ℕ} (M : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∀ x : Fin a → ℂ, ∀ y : Fin b → ℂ, productVec x y ≠ 0 →
    ¬ ∃ w : Fin a × Fin b → ℂ, M.mulVec w = productVec x y

/-- Density operator: positive semidefinite with trace one. -/
def IsDensity {a b : ℕ} (ρ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- Trace-preserving map. -/
def IsTracePreserving {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  ∀ X : Mat a, Matrix.trace (F X) = Matrix.trace X

/-- Entanglement breaking: CP, and applying it to one factor of any positive bipartite input
(k ≥ 1 arbitrary) always gives a separable output. -/
def IsEB {a b : ℕ} (F : Mat a →ₗ[ℂ] Mat b) : Prop :=
  IsCP F ∧ ∀ k : ℕ, 1 ≤ k → ∀ W : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    W.PosSemidef → IsSeparableM (idTimes k F W)

/-- The unrestricted two-map PPT-composition conjecture (as read from the text): for all
dimensions and all PPT maps F₁ : M_a → M_b and F₂ : M_b → M_c, the composition F₂ ∘ F₁ is
entanglement breaking. -/
def PPTCompositionConjecture : Prop :=
  ∀ (a b c : ℕ) (F₁ : Mat a →ₗ[ℂ] Mat b) (F₂ : Mat b →ₗ[ℂ] Mat c),
    IsPPT F₁ → IsPPT F₂ → IsEB (F₂.comp F₁)

/-- Choi criterion (as stated in the text, citing HSR2003 Theorem 4): for a CP map F,
entanglement breaking iff its Choi matrix is separable. -/
theorem reading_choi_criterion :
    ∀ (a b : ℕ) (F : Mat a →ₗ[ℂ] Mat b), IsCP F → (IsEB F ↔ IsSeparableM (choi F)) := sorry

/-- Theorem main-pair: explicit PPT maps Φ₁, Φ₂ : M_10 → M_10 with Z = J(Φ₂ ∘ Φ₁) nonzero, its
range containing no nonzero product vector, and (in particular) Φ₂ ∘ Φ₁ not entanglement
breaking. -/
theorem reading_main_pair :
    ∃ Φ₁ Φ₂ : Mat 10 →ₗ[ℂ] Mat 10, IsPPT Φ₁ ∧ IsPPT Φ₂ ∧
      choi (Φ₂.comp Φ₁) ≠ 0 ∧
      NoProductInRange (choi (Φ₂.comp Φ₁)) ∧
      ¬ IsEB (Φ₂.comp Φ₁) := sorry

/-- Theorem main-channel: a trace-preserving PPT channel Θ : M_21 → M_21 with Θ ∘ Θ not
entanglement breaking. -/
theorem reading_main_channel :
    ∃ Θ : Mat 21 →ₗ[ℂ] Mat 21, IsPPT Θ ∧ IsTracePreserving Θ ∧ ¬ IsEB (Θ.comp Θ) := sorry

/-- The negation of the unrestricted two-map PPT-composition conjecture. -/
theorem reading_negation_of_conjecture : ¬ PPTCompositionConjecture := sorry

/-- Theorem main-state, first sentence (state-level part): an entangled density operator on
ℂ¹⁰ ⊗ ℂ¹⁰ whose range contains no nonzero product vector. -/
theorem reading_main_state :
    ∃ ρ : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ,
      IsDensity ρ ∧ ¬ IsSeparableM ρ ∧ NoProductInRange ρ := sorry

/-
Choices and ambiguities (PPT family, O113)

1. M_d(ℂ) = Matrix (Fin d) (Fin d) ℂ. Complex-linear maps are Mat a →ₗ[ℂ] Mat b. The ComplexOrder
   scope is opened so that Matrix.PosSemidef (positive semidefinite) is defined on ℂ.
2. Positive semidefinite: Mathlib's Matrix.PosSemidef (Hermitian and xᴴ M x ≥ 0 for all finitely
   supported x). The text's "positive" for matrices means this; "positive matrix" in the text is
   PSD and is not strict positivity.
3. Coordinate transpose T_b: Mathlib's transposeLinearEquiv (as a linear map). Composition
   T_b ∘ F is Tr b composed with F.
4. CP: for all k ≥ 1, id_k ⊗ F maps PSD W ∈ M_k ⊗ M_a to PSD. id_k ⊗ F is written out as the
   block action idTimes: the (i, j) a×a block of W is sent through F, giving an element of
   M_k ⊗ M_b indexed by Fin k × Fin b. The first tensor factor is the k-index.
5. PPT: F and T_b ∘ F both CP. No trace-preservation or unitality is required.
6. Choi matrix: J(F) = Σ_{i,j} E_ij ⊗ F(E_ij) with E_ij = Matrix.single i j 1, and ⊗ is
   Matrix.kronecker (input-first: the first factor, indexed by Fin a, is the input reference).
   Matrix.kronecker's entry ((i, r), (j, s)) ↦ A i j * B r s matches the text's convention.
   The Choi matrix is unnormalized (no 1/a factor), as in the text.
7. Separable: a finite sum (over Fin m, m arbitrary, including m = 0 which gives the zero matrix)
   of Kronecker products A ⊗ B with A and B positive semidefinite (positive product matrices).
   Entangled is ¬ IsSeparableM.
8. Product vector: productVec x y = x ⊗ y, and "no nonzero product vector in the range" is:
   for all x, y with productVec x y ≠ 0, there is no w with M *ᵥ w = productVec x y. Range is
   the range of the linear map w ↦ M *ᵥ w. The condition x ⊗ y ≠ 0 excludes the zero product.
9. Entanglement breaking: as the text defines it, IsEB = CP and, for every k ≥ 1 and every PSD
   W on Fin k × Fin a, idTimes k F W is separable. The Choi criterion is stated as a separate
   theorem (reading_choi_criterion) with the CP hypothesis, as the text uses it.
10. Trace-preserving: Matrix.trace (F X) = Matrix.trace X for all X.
11. Density operator: PSD with trace exactly 1 (Matrix.trace).
12. Theorem main-pair: Φ₁, Φ₂ : M_10 → M_10 are arbitrary PPT maps (no equality of the two);
    Z = J(Φ₂ ∘ Φ₁) is the Choi matrix of Φ₂.comp Φ₁; "in particular" is stated as the
    not-EB conclusion. The text's explicit matrices are not formalized, as the brief asks.
13. Negation of the conjecture: the conjecture is read as "for all dimensions a, b, c and all PPT
    maps F₁ : M_a → M_b, F₂ : M_b → M_c, the composition is entanglement breaking". The text
    does not spell out the conjecture's exact quantifiers, so this is a reading of "unrestricted
    two-map PPT-composition" (no restriction on dimension or trace).
14. Main-state, first sentence only: the density operator ρ on Fin 10 × Fin 10 that is entangled
    (not IsSeparableM) with range containing no nonzero product vector. The clause K_D(ρ) = 0 and
    the protocols are not formalized, as the brief asks. The text's explicit state ρ = Z / tr Z is
    not part of this statement; the existence form is the one stated.
15. Trace-preserving channel in Theorem main-channel: Θ : M_21 → M_21 linear, PPT, trace-preserving,
    with Θ ∘ Θ not EB.
-/

end

end ReaderC
