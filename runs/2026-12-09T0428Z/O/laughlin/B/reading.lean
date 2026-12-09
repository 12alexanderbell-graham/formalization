import Mathlib

open scoped Kronecker ComplexConjugate Matrix
open Finset

namespace ReaderLB

/-! ## Spherical model -/

/-- Orbital index of `U_Q`: `j ∈ {0..Q}`; `e_j` has `J_z = Q/2 - j`. -/
abbrev Orb (Q : ℕ) := Fin (Q + 1)

/-- `N`-fold tensor power of `U_Q`, as coefficient functions on the product basis
`e_{x₁} ⊗ ⋯ ⊗ e_{x_N}` (an orthonormal basis). -/
abbrev Tens (Q N : ℕ) := (Fin N → Orb Q) → ℂ

/-- Inner product, conjugate-linear in the first slot. -/
def ip {Q N : ℕ} (ψ φ : Tens Q N) : ℂ := ∑ x, conj (ψ x) * φ x

/-- Antisymmetry: `ψ(x∘σ) = sign σ · ψ(x)`; the antisymmetric tensors are `∧^N U_Q`. -/
def IsAntisymm {Q N : ℕ} (ψ : Tens Q N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → Orb Q),
    ψ (x ∘ σ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ψ x

/-- `J_z` on `U_Q` in the basis `e_p`: eigenvalue `Q/2 - p`. -/
noncomputable def Jz (Q : ℕ) : Matrix (Orb Q) (Orb Q) ℂ :=
  Matrix.diagonal fun p => ((Q : ℂ) / 2 - (p : ℕ))

/-- Lowering `J_-`: `e_p ↦ √((p+1)(Q-p)) e_{p+1}` (source: `√((p+1)(2j-p))`, `2j = Q`). -/
noncomputable def Jm (Q : ℕ) : Matrix (Orb Q) (Orb Q) ℂ :=
  fun a b => if (a : ℕ) = (b : ℕ) + 1
    then ((Real.sqrt (((b : ℕ) + 1 : ℝ) * ((Q : ℝ) - (b : ℕ))) : ℝ) : ℂ) else 0

/-- Total `J_z`, `J_-` of a pair of particles, on `U_Q ⊗ U_Q` (index `Orb Q × Orb Q`). -/
noncomputable def JzPair (Q : ℕ) : Matrix (Orb Q × Orb Q) (Orb Q × Orb Q) ℂ :=
  Jz Q ⊗ₖ (1 : Matrix (Orb Q) (Orb Q) ℂ) + (1 : Matrix (Orb Q) (Orb Q) ℂ) ⊗ₖ Jz Q

noncomputable def JmPair (Q : ℕ) : Matrix (Orb Q × Orb Q) (Orb Q × Orb Q) ℂ :=
  Jm Q ⊗ₖ (1 : Matrix (Orb Q) (Orb Q) ℂ) + (1 : Matrix (Orb Q) (Orb Q) ℂ) ⊗ₖ Jm Q

/-- Casimir `J² = J_z² + (J_+J_- + J_-J_+)/2` of the pair, `J_+ = J_-†`. -/
noncomputable def casimirPair (Q : ℕ) : Matrix (Orb Q × Orb Q) (Orb Q × Orb Q) ℂ :=
  JzPair Q * JzPair Q +
    (1 / 2 : ℂ) • ((JmPair Q)ᴴ * JmPair Q + JmPair Q * (JmPair Q)ᴴ)

/-- The pair-spin-`(Q-1)` subspace of `U_Q ⊗ U_Q`: eigenspace of the Casimir for
`J(J+1)` with `J = Q-1`, i.e. eigenvalue `(Q-1)Q`. -/
noncomputable def pairSpace (Q : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Orb Q × Orb Q)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (casimirPair Q)) (((Q : ℂ) - 1) * Q)

/-- Orthogonal projector onto the pair spin `Q-1` (relative angular momentum one). -/
noncomputable def pairProj (Q : ℕ) :
    EuclideanSpace ℂ (Orb Q × Orb Q) →L[ℂ] EuclideanSpace ℂ (Orb Q × Orb Q) :=
  (pairSpace Q).starProjection

/-- Matrix element `⟨e_a ⊗ e_b | P | e_c ⊗ e_d⟩` of the pair projector. -/
noncomputable def pairMat (Q : ℕ) (a b : Orb Q × Orb Q) : ℂ :=
  inner ℂ (EuclideanSpace.single a (1 : ℂ)) (pairProj Q (EuclideanSpace.single b (1 : ℂ)))

/-- `P^{(1)}_{ij}` acting on tensor positions `i, j` of an `N`-fold tensor (identity elsewhere). -/
noncomputable def pairLift (Q N : ℕ) (i j : Fin N) (ψ : Tens Q N) : Tens Q N :=
  fun x => ∑ y : Orb Q × Orb Q,
    pairMat Q (x i, x j) y * ψ (Function.update (Function.update x i y.1) j y.2)

/-- `H_{N,Q} = ∑_{i<j} P^{(1)}_{ij}` on the tensor space; it preserves antisymmetric tensors
(so it is `H_{N,Q}` on `∧^N U_Q`). For `N = 0, 1` the sum is empty, matching `H_0 = H_1 = 0`. -/
noncomputable def Hsph (Q N : ℕ) (ψ : Tens Q N) : Tens Q N :=
  fun x => ∑ i : Fin N, ∑ j ∈ Ioi i, pairLift Q N i j ψ x

noncomputable def gammaStar : ℝ := 4616733319001 / 10 ^ 14

/-- Laughlin polynomial `∏_{i<j} (u_i v_j - u_j v_i)^3` in variables `u_i = X (inl i)`,
`v_i = X (inr i)`. -/
noncomputable def laughlinPoly (N : ℕ) : MvPolynomial (Fin N ⊕ Fin N) ℝ :=
  ∏ i : Fin N, ∏ j ∈ Ioi i,
    (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
      - MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr i)) ^ 3

/-- Components of `Ψ_{L,N}` in the orthonormal basis: `e_p = √C(Q,p) u^{Q-p} v^p`
(normalized lowering basis), so component = coefficient of `∏ u_i^{Q-x_i} v_i^{x_i}`
divided by `∏ √C(Q,x_i)`. -/
noncomputable def laughlin (Q N : ℕ) : Tens Q N := fun x =>
  ((((laughlinPoly N).coeff
      (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i => ((Fin.rev (x i) : Orb Q) : ℕ)) (fun i => ((x i : Orb Q) : ℕ))))) / ∏ i, Real.sqrt (Nat.choose Q (x i) : ℝ) : ℝ) : ℂ)

/-- Projector onto the line spanned by `Ψ_{L,N}` (`ip` is conjugate-linear in first slot). -/
noncomputable def PL (Q N : ℕ) (ψ : Tens Q N) : Tens Q N :=
  (ip (laughlin Q N) ψ / ip (laughlin Q N) (laughlin Q N)) • laughlin Q N

/-- Claim 1 (`thm:fock`), blockwise on `∧^N U_Q` for each `N ≤ Q+1`: `H² - γ H ≥ 0`. -/
theorem reading_thm_fock :
    ∀ γ : ℝ, 0 < γ → γ < gammaStar → ∃ Qγ : ℕ, ∀ Q : ℕ, Qγ ≤ Q → ∀ N : ℕ, N ≤ Q + 1 →
      ∀ ψ : Tens Q N, IsAntisymm ψ →
        0 ≤ (ip ψ (Hsph Q N (Hsph Q N ψ)) - (γ : ℂ) * ip ψ (Hsph Q N ψ)).re := by
  sorry

/-- Claim 2 (`thm:main`). -/
theorem reading_thm_main :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, Q = 3 * (N - 1) →
      ∀ ψ : Tens Q N, IsAntisymm ψ →
        (1 / 25 : ℝ) * (ip ψ (ψ - PL Q N ψ)).re ≤ (ip ψ (Hsph Q N ψ)).re := by
  sorry

/-! ## Planar model -/

/-- `N`-fold tensor power of the Bargmann space, on the monomial basis `e_j = z^j/√j!`,
coefficient functions on `Fin N → ℕ` (we only evaluate on finitely supported ones). -/
abbrev TensPl (N : ℕ) := (Fin N → ℕ) → ℂ

/-- Inner product on finitely supported coefficient functions (`∑ᶠ` is a true finite sum there). -/
noncomputable def ipPl {N : ℕ} (ψ φ : TensPl N) : ℂ := ∑ᶠ x, conj (ψ x) * φ x

def IsAntisymmPl {N : ℕ} (ψ : TensPl N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℕ),
    ψ (x ∘ σ) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ψ x

/-- `w Z^p` with `w = (z₁-z₂)/√2`, `Z = (z₁+z₂)/√2`, as a polynomial in `z₁ = X 0, z₂ = X 1`. -/
noncomputable def relPoly (p : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C (1 / Real.sqrt 2) * (MvPolynomial.X 0 - MvPolynomial.X 1)) *
    (MvPolynomial.C (1 / Real.sqrt 2) * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ p

/-- Coefficient of `e_a ⊗ e_b` in `w Z^p`: monomial coefficient times `√(a! b!)`
(since `z^a = √a! e_a`). -/
noncomputable def relVec (p a b : ℕ) : ℝ :=
  (relPoly p).coeff (Finsupp.equivFunOnFinite.symm ![a, b]) *
    Real.sqrt ((a.factorial : ℝ) * b.factorial)

/-- Squared norm of `w Z^p` in `𝓑 ⊗ 𝓑`. -/
noncomputable def relNormSq (p : ℕ) : ℝ :=
  ∑ ab ∈ antidiagonal (p + 1), relVec p ab.1 ab.2 ^ 2

/-- Matrix element `⟨e_a⊗e_b | P^{(1)} | e_c⊗e_d⟩ = ∑_p v_p(a,b) v_p(c,d)` with
`v_p = w Z^p / ‖w Z^p‖` (real). Only `p = a+b-1` contributes; empty sum if `a+b = 0`. -/
noncomputable def pairMatPl (a b c d : ℕ) : ℂ :=
  ((∑ p ∈ range (a + b), relVec p a b * relVec p c d / relNormSq p : ℝ) : ℂ)

/-- `P^{(1)}_{ij}` on the planar tensor space. Total degree is preserved, so the `y`-sum is
finite: `y₁ ∈ 0..x_i+x_j`, `y₂ = x_i+x_j-y₁` (no underflow). -/
noncomputable def pairLiftPl (N : ℕ) (i j : Fin N) (ψ : TensPl N) : TensPl N :=
  fun x => ∑ y₁ ∈ range (x i + x j + 1),
    pairMatPl (x i) (x j) y₁ (x i + x j - y₁) *
      ψ (Function.update (Function.update x i y₁) j (x i + x j - y₁))

noncomputable def Hpl (N : ℕ) (ψ : TensPl N) : TensPl N :=
  fun x => ∑ i : Fin N, ∑ j ∈ Ioi i, pairLiftPl N i j ψ x

/-- Claim 3 (`cor:plane`), on all finitely supported antisymmetric vectors (algebraic core). -/
theorem reading_cor_plane :
    ∀ N : ℕ, 2 ≤ N → ∀ ψ : TensPl N, (Function.support ψ).Finite → IsAntisymmPl ψ →
      0 ≤ (ipPl ψ (Hpl N (Hpl N ψ)) - (gammaStar : ℂ) * ipPl ψ (Hpl N ψ)).re := by
  sorry

/-- Claim 3, homogeneous block form: `ψ` supported on total degree `L`. -/
theorem reading_cor_plane_block :
    ∀ N : ℕ, 2 ≤ N → ∀ L : ℕ, ∀ ψ : TensPl N, IsAntisymmPl ψ →
      (∀ x, ∑ i, x i ≠ L → ψ x = 0) → (∀ x, ψ x ≠ 0 → ∀ i, x i ≤ L) →
        0 ≤ (ipPl ψ (Hpl N (Hpl N ψ)) - (gammaStar : ℂ) * ipPl ψ (Hpl N ψ)).re := by
  sorry

/-
AMBIGUITIES AND CHOICES

PROJECTORS (how defined).
 * Spherical P^{(1)}: from the SPIN definition, not from lem:pair. U_Q = span of orthonormal e_0..e_Q,
   J_z e_p = (Q/2-p) e_p, J_- e_p = sqrt((p+1)(Q-p)) e_{p+1} (source's lowering coefficient), J_+ = J_-^†.
   On a pair the total J_z, J_- are the Kronecker sums; Casimir J^2 = Jz^2 + (J+J- + J-J+)/2;
   P^{(1)} = orthogonal projector (Submodule.starProjection) onto the eigenspace of J^2 with eigenvalue
   (Q-1)Q (pair spin Q-1) in the FULL tensor product (this is the antisymmetric spin Q-1 summand,
   dimension 2Q-1, = the source's V_Q). Nothing of lem:pair is used; the link
   "my projector = sum_p |v_p><v_p| with the lem:pair coefficients" is NOT stated (would be a further claim).
   Phases of v_p are irrelevant for a projector. For Q = 0 the definition is junk but all claims need Q large.
 * Planar P^{(1)}: from the DEGREE definition: relative degree one = span{ w Z^p : p >= 0 }
   (w=(z1-z2)/sqrt2, Z=(z1+z2)/sqrt2), orthogonal for the Gaussian measure since (z1,z2)->(w,Z) is unitary;
   v_p = wZ^p/||wZ^p||, P = sum_p |v_p><v_p| expanded in e_a⊗e_b = z1^a z2^b/sqrt(a!b!) via the MvPolynomial
   coefficient (not the closed formula v_p^pl). Matrix elements are therefore computed, not taken on trust.
 * Laughlin projector: orthogonal projector onto span of Psi_{L,N} (v ↦ <Psi,v>/<Psi,Psi> Psi). If Psi were 0 this
   would be 0 (junk), but for Q = 3(N-1) it is nonzero.

TENSOR SPACE / INNER PRODUCTS.
 * ∧^N U_Q is realised as the antisymmetric tensors in U_Q^{⊗N} (functions on Fin N → Fin (Q+1)), with the tensor
   inner product sum conj(psi) phi. This is exactly the source's isometric wedge↔antisymmetric tensor identification
   (wedge of orthonormal basis vectors has norm 1). Inner product is conjugate-linear in the first slot (Mathlib).
 * H_{N,Q} is defined on the whole tensor space as sum_{i<j} P_ij (no restriction to antisymmetric); the
   inequalities are quantified over antisymmetric psi (IsAntisymm). Since H commutes with permutations this is the
   restriction to ∧^N U_Q. Equivalently Fock's H_Q = L_2(Pi_{V_Q}) per the source (§2); I did not formalize B(v).
 * The vector U_Q ∋ monomial: e_p = sqrt(C(Q,p)) u^{Q-p} v^p (this normalization is forced by J_- v∂_u and
   ||e_p||=1). Laughlin components = coefficient of prod u_i^{Q-x_i}v_i^{x_i} divided by prod sqrt(C(Q,x_i)).
   u ↔ Sum.inl, v ↔ Sum.inr; Fin.rev x = Q - x avoids ℕ subtraction. Psi is not normalized (irrelevant for the
   projector). The orientation convention u<->v swap (e_p ↔ e_{Q-p}) only changes Psi by a unitary symmetry of the
   problem (and sign (-1)^{...}); irrelevant for the line.
 * gamma_* = 4616733319001/10^14 as a real.

OPERATOR INEQUALITY "≥". A ≥ B means <psi,(A-B)psi> >= 0 for psi in the (antisymmetric) domain. Written with the real part
   of the complex quantity (the imaginary part vanishes for self-adjoint A,B; using .re avoids needing an order on ℂ).
   For claim 1, H^2 - γH is H(Hψ) - γ Hψ. Claim 2: H ≥ (1/25)(I - P_L): <ψ,Hψ> ≥ (1/25)<ψ,(ψ - P_Lψ)>.
DIRECT SUM F_Q: F_Q = ⊕_{N=0}^{Q+1} ∧^N U_Q with H_Q block diagonal, and the inner product is the orthogonal sum,
   so H_Q^2 ≥ γ H_Q on F_Q is equivalent to the same inequality on every block N=0..Q+1; I state it blockwise with
   N ranging over ALL of 0..Q+1 (N=0,1: both sides 0). N>Q+1 would be the zero space.
"SUFFICIENTLY LARGE": ∃ Qγ, ∀ Q ≥ Qγ (threshold independent of N, as the source says). ∃ N₀ ≥ 2 with Q = 3*(N-1)
   (N-1 does not underflow as N ≥ N₀ ≥ 2; the hypothesis Q = 3(N-1) fixes Q).
PLANE: Bargmann space tensor power is infinite dimensional. Claim 3 (reading_cor_plane) is stated on all finitely
   supported antisymmetric coefficient vectors (the algebraic span of the product monomial basis); H^pl is a sum of
   C(N,2) projectors, hence bounded (norm ≤ C(N,2)), and preserves total degree, so it maps finitely supported to
   finitely supported (H psi is computed pointwise by a finite sum, ipPl uses finsum which equals a finite sum since
   psi has finite support). Since a bounded operator's quadratic-form inequality on a dense core extends by continuity
   to the closure, the finitely-supported statement is EQUIVALENT to the statement on the whole ∧^N 𝓑. The block statement
   (reading_cor_plane_block: psi supported on total degree L, with the bound x_i ≤ L for finiteness) is the source's
   proof form; it is equivalent as well: blocks are H-invariant and mutually orthogonal, and the finite-support vectors are
   finite sums of block vectors, so the inequality on all blocks implies it on the core (cross terms vanish). The
   hypothesis `∀ x, ψ x ≠ 0 → x i ≤ L` is redundant given the sum-condition (a nonneg sum = L forces x_i ≤ L), kept for
   obvious finiteness. Quantifier "N ≥ 2" as stated; for N=0,1 H^pl = 0 anyway.
   Uniform constant γ_* is the one from claim 1 (same real).
   Planar pair matrix: p ranges over range(a+b) = 0..a+b-1 and relVec p a b vanishes unless a+b = p+1, giving exactly
   the one relative-degree-one vector per total degree a+b ≥ 1.
JUNK AVOIDED: no ℕ subtraction except the planar x_i+x_j-y₁ with y₁ ≤ x_i+x_j; 1/√2 and division by relNormSq p
   (nonzero for all p, since w Z^p ≠ 0) and by ip Ψ Ψ (nonzero) are never at zero in the intended range; no sSup/Nat.card.
-/

end ReaderLB
