import Mathlib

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
