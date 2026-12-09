import Mathlib

/-!
# Blind reading A: "A Fock-space inequality and the Laughlin spectral gap"

Reader A (run 2026-12-09T0428Z, target O, family "Laughlin spectral gap").
Sources read: `BRIEF.md` and `sources/excerpts.tex` of this folder only, plus Mathlib's source for names.

All definitions below are written from the source text. Every claim is a `theorem reading_… := sorry`.
The design choices and every ambiguity are discussed in the comment block at the end of the file.
-/

open scoped ComplexOrder InnerProductSpace
open Matrix

noncomputable section

namespace ReaderLA

/-! ## Operator inequalities restricted to a subspace -/

/-- `OpLE S A B` is the operator inequality `A ≤ B` *on the subspace* `S`: for every `ψ ∈ S`,
`⟪ψ, A ψ⟫ ≤ ⟪ψ, B ψ⟫` in the (scoped) partial order of `ℂ`, i.e. the real parts are ordered and
the imaginary parts agree. This is the quadratic-form statement "`B − A` is positive semidefinite
on `S`". (When `A`, `B` preserve `S` it is exactly `A|_S ≤ B|_S` in the Loewner order.) -/
def OpLE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) (A B : E →ₗ[ℂ] E) : Prop :=
  ∀ ψ ∈ S, ⟪ψ, A ψ⟫_ℂ ≤ ⟪ψ, B ψ⟫_ℂ

/-- `γ_* = 4616733319001 / 10^14` (source, `sections/01-introduction.tex`). -/
def γstar : ℝ := 4616733319001 / 10 ^ 14

/-! ## The one-particle space `U_Q` (spin `Q/2`)

`U_Q` = homogeneous polynomials of degree `Q` in `(u, v)` with the `SU(2)`-invariant inner product.
We model it in coordinates with respect to the normalized lowering basis `e_0, …, e_Q` (source,
`sections/03-spin.tex`): `e_0` is the highest-weight vector `u^Q`, and lowering from `p` to `p+1`
has coefficient `√((p+1)(Q−p))` (spin `j = Q/2`, so `2j − p = Q − p`). With `J₋ = v ∂_u` one finds
`e_p = √(binom Q p) · u^(Q−p) v^p`, i.e. `‖u^(Q−p) v^p‖² = 1 / binom Q p`, the invariant inner product
(unique up to an overall scale, which does not matter for anything below). -/

/-- One-particle space `U_Q ≅ ℂ^{Q+1}` in the orthonormal lowering basis `e_0, …, e_Q`. -/
abbrev U (Q : ℕ) := EuclideanSpace ℂ (Fin (Q + 1))

/-- Lowering operator `J₋` of spin `Q/2`: `J₋ e_p = √((p+1)(Q−p)) e_{p+1}` (matrix entry `(p', p)`
is `⟪e_{p'}, J₋ e_p⟫`). Real arithmetic, so no ℕ-subtraction. -/
def Jminus (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ :=
  fun p' p => if (p' : ℕ) = (p : ℕ) + 1 then
    ((Real.sqrt (((p : ℝ) + 1) * ((Q : ℝ) - (p : ℝ))) : ℝ) : ℂ) else 0

/-- Raising operator `J₊ = (J₋)†`. -/
def Jplus (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ := (Jminus Q)ᴴ

/-- `J_z e_p = (Q/2 − p) e_p` (so `e_0` has the highest weight `Q/2`). -/
def Jz (Q : ℕ) : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ :=
  Matrix.diagonal fun p => (Q : ℂ) / 2 - (p : ℂ)

/-! ## `N`-particle tensor space and its antisymmetric subspace `∧^N U_Q` -/

/-- Configurations: which basis vector `e_{x k}` sits in tensor position `k`. -/
abbrev Cfg (Q N : ℕ) := Fin N → Fin (Q + 1)

/-- `U_Q^{⊗N}` in the product basis `e_{x 0} ⊗ ⋯ ⊗ e_{x (N-1)}` (product inner product). -/
abbrev TensorSp (Q N : ℕ) := EuclideanSpace ℂ (Cfg Q N)

/-- The antisymmetric subspace of `U_Q^{⊗N}`; it is identified isometrically with `∧^N U_Q`
(source, `sections/02-operators.tex`, "isometric identification of wedge and antisymmetric tensor
spaces"). -/
def Alt (Q N : ℕ) : Submodule ℂ (TensorSp Q N) where
  carrier := {ψ | ∀ (σ : Equiv.Perm (Fin N)) (x : Cfg Q N),
    ψ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ x}
  zero_mem' := by intro σ x; simp
  add_mem' := by
    intro a b ha hb σ x
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [PiLp.add_apply, ha σ x, hb σ x, mul_add]
  smul_mem' := by
    intro c a ha σ x
    simp only [Set.mem_ofPred_eq] at ha
    simp [PiLp.smul_apply, ha σ x]
    ring

/-- A one-particle matrix `A` acting in tensor position `i` (identity on the other positions). -/
def site {Q N : ℕ} (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (i : Fin N) :
    Matrix (Cfg Q N) (Cfg Q N) ℂ :=
  fun x y => if (∀ k, k ≠ i → x k = y k) then A (x i) (y i) else 0

/-- Casimir `(J^{(i)} + J^{(j)})²` of the pair of tensor positions `i, j`, written as
`J_z² + (J₊J₋ + J₋J₊)/2` for the pair's total spin. Its eigenvalue on pair spin `ℓ` is `ℓ(ℓ+1)`. -/
def pairCasimir {Q N : ℕ} (i j : Fin N) : Matrix (Cfg Q N) (Cfg Q N) ℂ :=
  let Z := site (Jz Q) i + site (Jz Q) j
  let P := site (Jplus Q) i + site (Jplus Q) j
  let M := site (Jminus Q) i + site (Jminus Q) j
  Z * Z + (1 / 2 : ℂ) • (P * M + M * P)

/-- The pair subspace of pair spin `Q − 1` in tensor positions `i, j`: the eigenspace of the pair
Casimir with eigenvalue `(Q−1)·Q = ℓ(ℓ+1)` at `ℓ = Q − 1`. For `Q ≥ 1` the pair spins are
`0, 1, …, Q`, whose Casimir values `ℓ(ℓ+1)` are pairwise distinct, so this eigenspace is exactly the
pair-spin-`(Q−1)` sector (tensored with the identity on the other positions). -/
def pairSpinSub {Q N : ℕ} (i j : Fin N) : Submodule ℂ (TensorSp Q N) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (pairCasimir (Q := Q) i j))
    (((Q : ℂ) - 1) * (Q : ℂ))

/-- `P^{(1)}_{ij}`: the orthogonal projector onto pair spin `Q − 1` in tensor positions `i, j`
(defined from its spin definition, NOT from the coefficient formula `lem:pair`). -/
def pairProj {Q N : ℕ} (i j : Fin N) : TensorSp Q N →ₗ[ℂ] TensorSp Q N :=
  ((pairSpinSub (Q := Q) i j).starProjection : TensorSp Q N →L[ℂ] TensorSp Q N)

/-- Unordered pairs `i < j` of `Fin N`. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2

/-- `H_{N,Q} = ∑_{1≤i<j≤N} P^{(1)}_{ij}`, each unordered pair with coefficient one, as an operator on
`U_Q^{⊗N}`. The physical Hamiltonian is its restriction to `Alt Q N = ∧^N U_Q`; all statements below
test it only on `Alt Q N`. For `N = 0, 1` the sum is empty, so `H_{0,Q} = H_{1,Q} = 0` as in the
source. -/
def HNQ (Q N : ℕ) : TensorSp Q N →ₗ[ℂ] TensorSp Q N :=
  ∑ p ∈ pairs N, pairProj (Q := Q) p.1 p.2

/-! ## The Fock space `F_Q = ⊕_{N=0}^{Q+1} ∧^N U_Q` and `H_Q = ⊕_N H_{N,Q}` -/

/-- Orthogonal (ℓ²) direct sum of the tensor spaces for `N = 0, …, Q+1`. -/
abbrev FockAmb (Q : ℕ) := PiLp 2 (fun N : Fin (Q + 2) => TensorSp Q (N : ℕ))

/-- `F_Q`: the vectors of `FockAmb Q` whose `N`-th component is antisymmetric for every `N`. -/
def Fock (Q : ℕ) : Submodule ℂ (FockAmb Q) where
  carrier := {Ψ | ∀ N : Fin (Q + 2), Ψ N ∈ Alt Q N}
  zero_mem' := by
    intro N
    rw [PiLp.zero_apply]
    exact (Alt Q N).zero_mem
  add_mem' := by
    intro a b ha hb N
    rw [PiLp.add_apply]
    exact (Alt Q N).add_mem (ha N) (hb N)
  smul_mem' := by
    intro c a ha N
    rw [PiLp.smul_apply]
    exact (Alt Q N).smul_mem c (ha N)

/-- `H_Q = ⊕_{N=0}^{Q+1} H_{N,Q}` acting blockwise on the Fock space. -/
def HFock (Q : ℕ) : FockAmb Q →ₗ[ℂ] FockAmb Q :=
  (WithLp.linearEquiv 2 ℂ (∀ N : Fin (Q + 2), TensorSp Q (N : ℕ))).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun N : Fin (Q + 2) => HNQ Q N ∘ₗ LinearMap.proj N) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (∀ N : Fin (Q + 2), TensorSp Q (N : ℕ))).toLinearMap

/-! ## The Laughlin vector and its projector -/

/-- `∏_{i<j} (u_i v_j − u_j v_i)^3` as a polynomial in the spinor variables; variable `(0, i)` is
`u_i`, variable `(1, i)` is `v_i`. -/
def laughlinPoly (N : ℕ) : MvPolynomial (Fin 2 × Fin N) ℤ :=
  ∏ p ∈ pairs N,
    (MvPolynomial.X (0, p.1) * MvPolynomial.X (1, p.2)
      - MvPolynomial.X (0, p.2) * MvPolynomial.X (1, p.1)) ^ 3

/-- The exponent vector of the monomial `∏_k u_k^(Q − x_k) v_k^(x_k)`; `x_k ≤ Q`, so the ℕ subtraction
does not truncate. -/
def monomialOf (Q N : ℕ) (x : Cfg Q N) : Fin 2 × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => if a.1 = 0 then Q - (x a.2 : ℕ) else (x a.2 : ℕ)

/-- `Ψ_{L,N}` as a vector of `U_Q^{⊗N}` with `Q = 3(N−1)` (each variable has degree `3(N−1)`).
A product of one-variable polynomials is identified with the tensor of the factors, and
`u^(Q−p) v^p = e_p / √(binom Q p)`, so the coordinate at `x` is
`coeff_x / ∏_k √(binom Q (x k))` (the denominator is `≥ 1`, never zero). The vector is
antisymmetric (odd power of an antisymmetric factor), hence lies in `Alt`. -/
def laughlinVec (N : ℕ) : TensorSp (3 * (N - 1)) N :=
  WithLp.toLp 2 fun x =>
    (((laughlinPoly N).coeff (monomialOf (3 * (N - 1)) N x) : ℤ) : ℂ) /
      ∏ k, ((Real.sqrt ((Nat.choose (3 * (N - 1)) (x k : ℕ) : ℕ) : ℝ) : ℝ) : ℂ)

/-- `P_{L,N}`: orthogonal projector onto the line `ℂ Ψ_{L,N}` (defined from the explicit vector). -/
def laughlinProj (N : ℕ) : TensorSp (3 * (N - 1)) N →ₗ[ℂ] TensorSp (3 * (N - 1)) N :=
  ((ℂ ∙ laughlinVec N).starProjection : TensorSp (3 * (N - 1)) N →L[ℂ] TensorSp (3 * (N - 1)) N)

/-! ## The plane: Bargmann space, homogeneous blocks, relative degree one

`𝓑` has orthonormal basis `e_j = z^j / √(j!)` (indeed `(1/π)∫|z|^{2j} e^{−|z|²} d²z = j!`).
`𝓑^{⊗N}` = entire functions of `z_1, …, z_N` with the product Gaussian weight; it has orthonormal
basis `e_x = ∏_k z_k^{x_k}/√(x_k!)`, `x : Fin N → ℕ`. It is the orthogonal Hilbert sum of the
finite-dimensional homogeneous blocks of total degree `L`, and every operator below preserves
total degree, so we work block by block. In the block of degree `L` each `x_k ≤ L`. -/

/-- Exponent vectors of total degree `L` (a finite set). -/
abbrev PCfg (N L : ℕ) := {x : Fin N → Fin (L + 1) // ∑ k, (x k : ℕ) = L}

/-- Homogeneous block of total degree `L` of `𝓑^{⊗N}`, in the orthonormal basis `e_x`. -/
abbrev PBlock (N L : ℕ) := EuclideanSpace ℂ (PCfg N L)

/-- Permuting the particles of a configuration keeps the total degree. -/
def PCfg.perm {N L : ℕ} (σ : Equiv.Perm (Fin N)) (x : PCfg N L) : PCfg N L :=
  ⟨x.1 ∘ σ, by
    have h := Equiv.sum_comp σ (fun k => ((x.1 k : Fin (L + 1)) : ℕ))
    simpa [Function.comp] using h.trans x.2⟩

/-- Antisymmetric part of the block: `∧^N 𝓑` in total degree `L`. -/
def PAlt (N L : ℕ) : Submodule ℂ (PBlock N L) where
  carrier := {ψ | ∀ (σ : Equiv.Perm (Fin N)) (x : PCfg N L),
    ψ (PCfg.perm σ x) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ψ x}
  zero_mem' := by intro σ x; simp
  add_mem' := by
    intro a b ha hb σ x
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [PiLp.add_apply, ha σ x, hb σ x, mul_add]
  smul_mem' := by
    intro c a ha σ x
    simp only [Set.mem_ofPred_eq] at ha
    simp [PiLp.smul_apply, ha σ x]
    ring

/-- `z_i ∂_j` on the block (matrix entry `(y, x)` is `⟪e_y, z_i ∂_j e_x⟫`):
`z_i ∂_i e_x = x_i e_x`, and for `i ≠ j`, `z_i ∂_j e_x = √(x_j (x_i+1)) e_y` with `y = x − δ_j + δ_i`. -/
def hop {N L : ℕ} (i j : Fin N) : Matrix (PCfg N L) (PCfg N L) ℂ := fun y x =>
  if i = j then (if y = x then (((x.1 i : ℕ) : ℝ) : ℂ) else 0)
  else if ((x.1 j : ℕ) = (y.1 j : ℕ) + 1 ∧ (y.1 i : ℕ) = (x.1 i : ℕ) + 1 ∧
      ∀ k, k ≠ i → k ≠ j → y.1 k = x.1 k) then
    ((Real.sqrt (((x.1 j : ℕ) : ℝ) * ((y.1 i : ℕ) : ℝ)) : ℝ) : ℂ)
  else 0

/-- Relative-degree operator `w ∂_w` of the pair `(i, j)`, `w = (z_i − z_j)/√2`,
`∂_w = (∂_i − ∂_j)/√2`: `w ∂_w = (z_i∂_i − z_i∂_j − z_j∂_i + z_j∂_j)/2`.
By Euler's identity in the variables `(w, Z)` its eigenvalue on `w^a Z^b` is `a`. -/
def relDeg {N L : ℕ} (i j : Fin N) : Matrix (PCfg N L) (PCfg N L) ℂ :=
  (1 / 2 : ℂ) • (hop i i - hop i j - hop j i + hop j j)

/-- `P^{(1)}_{ij}` on the plane (block of total degree `L`): the orthogonal projector onto relative
degree one, i.e. onto the eigenvalue-`1` eigenspace of `w ∂_w` (= the span of `w·Z^b·(rest)`, with no
restriction on the degree in `Z`). Defined from the degree definition, NOT from `v_p^pl`. -/
def planePairProj {N L : ℕ} (i j : Fin N) : PBlock N L →ₗ[ℂ] PBlock N L :=
  ((Module.End.eigenspace (Matrix.toEuclideanLin (relDeg (L := L) i j)) (1 : ℂ)).starProjection
    : PBlock N L →L[ℂ] PBlock N L)

/-- `H_N^pl = ∑_{i<j} P^{(1)}_{ij}` on the degree-`L` block (each pair with coefficient one). -/
def HPlane (N L : ℕ) : PBlock N L →ₗ[ℂ] PBlock N L :=
  ∑ p ∈ pairs N, planePairProj (L := L) p.1 p.2

/-! ## Claims -/

/-- `thm:fock`: for every `0 < γ < γ_*` there is an integer `Q_γ` such that for every integer
`Q ≥ Q_γ` (and `Q ≥ 1`, the source's standing assumption), `H_Q² ≥ γ H_Q` on the whole Fock space
`F_Q`; `Q_γ` does not depend on the particle number (it is chosen before `Q`, and the inequality
covers all sectors `N = 0, …, Q+1` at once). -/
theorem reading_thm_fock :
    ∀ γ : ℝ, 0 < γ → γ < γstar →
      ∃ Qγ : ℕ, ∀ Q : ℕ, 1 ≤ Q → Qγ ≤ Q →
        OpLE (Fock Q) ((γ : ℂ) • HFock Q) (HFock Q ∘ₗ HFock Q) := sorry

/-- `thm:main`: there is `N₀ ≥ 2` such that for every `N ≥ N₀` and `Q = 3(N − 1)`,
`H_{N,Q} ≥ (1/25)(I − P_{L,N})` on `∧^N U_Q`. (`N ≥ 2`, so `N − 1` does not truncate.) -/
theorem reading_thm_main :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      OpLE (Alt (3 * (N - 1)) N)
        ((1 / 25 : ℂ) • (LinearMap.id - laughlinProj N)) (HNQ (3 * (N - 1)) N) := sorry

/-- `cor:plane`, stated on every homogeneous block: for every `N ≥ 2` and every total degree `L`,
`(H_N^pl)² ≥ γ_* H_N^pl` on the antisymmetric degree-`L` block of `∧^N 𝓑`. Equivalent to the
statement on the whole (infinite-dimensional) `∧^N 𝓑`; see the comment block below. -/
theorem reading_cor_plane :
    ∀ N : ℕ, 2 ≤ N → ∀ L : ℕ,
      OpLE (PAlt N L) ((γstar : ℂ) • HPlane N L) (HPlane N L ∘ₗ HPlane N L) := sorry

end ReaderLA

end

/-!
## Ambiguities and choices (reader A)

1. **`U_Q`, basis, inner product.** `U_Q` is modelled as `ℂ^{Q+1}` with its standard inner product
   (conjugate-linear in the first slot, Mathlib's convention), the standard basis playing the role of
   the normalized lowering basis `e_0, …, e_Q` of `sections/03-spin.tex` (`e_0` highest weight,
   positive lowering coefficients `√((p+1)(Q−p))`). The `SU(2)`-invariant inner product on degree-`Q`
   polynomials is unique up to a scalar; matching the lowering coefficients forces
   `e_p = √(binom Q p) u^(Q−p) v^p`. The overall scale and the phases of the `e_p` play no role in any
   claim (all claims are about projectors and operator inequalities), except that the Laughlin vector
   must be expressed consistently, which `laughlinVec` does.

2. **`∧^N U_Q`.** Modelled as the antisymmetric subspace of `U_Q^{⊗N}` (convention
   `ψ(x∘σ) = sign σ · ψ(x)`). The source itself uses "the isometric identification of wedge and
   antisymmetric tensor spaces"; operator inequalities are invariant under any unitary identification.
   N is not restricted to `2 ≤ N ≤ Q+1` in `HNQ`/`Alt`: for `N > Q+1` the space `Alt Q N` is `{0}`,
   for `N ≤ 1` `HNQ` is the empty sum `0`, matching `H_{0,Q} = H_{1,Q} = 0`.

3. **Pair projector `P^{(1)}_{ij}` (sphere).** DEFINED FROM SPIN: orthogonal projector onto the
   eigenspace of the pair Casimir `(J^{(i)}+J^{(j)})²` with eigenvalue `(Q−1)Q`, the spin operators
   being built from the lowering coefficients stated in the source. The coefficient formula
   `lem:pair` (`v_p(i,j)`) is NOT used and NOT taken on trust; nor is the pair-annihilator form
   `eq:fockH`. For `Q = 0` the value `(Q−1)Q = 0` would coincide with the pair-spin-0 Casimir value
   (junk: "pair spin −1" does not exist), so `thm:fock` carries the source's standing assumption
   `Q ≥ 1`; `thm:main` has `Q = 3(N−1) ≥ 3`.
   `P^{(1)}_{ij}` is defined on all of `U_Q^{⊗N}`; the source says the sum preserves the antisymmetric
   subspace (true, since `∑_{i<j}` is permutation-symmetric). We do not prove that invariance; it is
   not needed for the statements, which test quadratic forms on antisymmetric vectors only. Given the
   invariance (and self-adjointness of the projectors) the quadratic-form statement
   `⟪ψ, H(Hψ)⟫ ≥ γ ⟪ψ, Hψ⟫ ∀ψ ∈ ∧^N` is exactly `(H|_{∧^N})² ≥ γ H|_{∧^N}`.

4. **Meaning of "≥".** `A ≥ B on S` := `⟪ψ, Bψ⟫ ≤ ⟪ψ, Aψ⟫` for all `ψ ∈ S` in the `ComplexOrder`
   partial order on `ℂ` (real parts ordered, imaginary parts equal), i.e. `A − B` positive
   semidefinite as a quadratic form on `S`. All operators involved are self-adjoint, so the
   imaginary-part clause is automatic, but it is kept so that the statement is the honest
   "positive semidefinite" one.

5. **Fock space and `H_Q`.** `F_Q = ⊕_{N=0}^{Q+1} ∧^N U_Q` is the ℓ² (orthogonal) direct sum
   (`PiLp 2`) of the tensor spaces, cut down to the subspace whose components are all antisymmetric;
   `H_Q` acts blockwise by `H_{N,Q}` (the definition given in `sections/01-introduction.tex`).
   The alternative description `H_Q = L_2(Π_{V_Q}) = ∑_p B_p†B_p` (`eq:fockH`) is a claim of the source
   that we do not use. Because `H_Q` is block diagonal, `H_Q² ≥ γ H_Q` on `F_Q` is equivalent to the
   same inequality on every `∧^N U_Q`, `0 ≤ N ≤ Q+1`, and the single threshold `Q_γ` is uniform in `N`.

6. **"There is an integer `Q_γ`"/"`N₀ ≥ 2`"/"sufficiently large".** Rendered as existentials over
   `ℕ`; nothing is lost because thresholds can be increased. In `thm:fock` the additional hypothesis
   `1 ≤ Q` reflects the source's "For an integer `Q ≥ 1`"; with an existential threshold this does not
   weaken the claim. In `thm:fock` the order of quantifiers is `∀ γ, ∃ Q_γ, ∀ Q`; no claim is made
   about `γ = γ_*` on finite spheres (the source says the proof does not give it).

7. **Laughlin vector and `P_{L,N}`.** `Ψ_{L,N} = ∏_{i<j}(u_iv_j − u_jv_i)^3` is expanded as an integer
   polynomial (`MvPolynomial`); the coordinate at configuration `x` is its coefficient of
   `∏_k u_k^{Q−x_k} v_k^{x_k}` divided by `∏_k √(binom Q x_k)` (change from monomials to the orthonormal
   basis). The overall normalization of `Ψ` is irrelevant for the projector onto its line. The
   projector `P_{L,N}` is DEFINED as the orthogonal projector onto `span{Ψ_{L,N}}` of this explicit
   vector (Mathlib's `starProjection` of `ℂ ∙ Ψ`). `Ψ_{L,N} ≠ 0` (it is a nonzero polynomial), so the
   line is genuine; we do not prove this, nor that it is the unique zero mode. The projector is an
   operator on the full tensor space; since `Ψ ∈ ∧^N` it maps into `∧^N` and its restriction is the
   projector of `∧^N` onto the line. `Q = 3(N−1)` is written with ℕ subtraction but only used with
   `N ≥ N₀ ≥ 2`.

8. **Plane.** Bargmann space `𝓑` with `‖f‖² = (1/π)∫|f|² e^{−|z|²}`, orthonormal basis
   `e_j = z^j/√(j!)`; `𝓑^{⊗N}` with basis `e_x`. Relative degree one for the pair `(i,j)` is defined
   via `w = (z_i − z_j)/√2`, `Z = (z_i + z_j)/√2` as the eigenvalue-1 eigenspace of the Euler operator
   `w∂_w = (z_i − z_j)(∂_i − ∂_j)/2` (no restriction on the `Z`-degree), computed in the orthonormal
   basis with `z_i∂_j e_x = √(x_j(x_i+1)) e_{x−δ_j+δ_i}` (`i ≠ j`), `z_i∂_i e_x = x_i e_x`. This is the
   DEGREE DEFINITION; the planar coefficient formula `v_p^pl` (not in the excerpt anyway) is NOT used.
   `w∂_w = a_w† a_w` is self-adjoint, so the eigenspace projector is its spectral projector.

9. **Plane: blocks versus the whole space (as the brief asks).** We state `cor:plane` on each
   homogeneous block (fixed `N`, total degree `L`). This is EQUIVALENT to the statement on the whole
   `∧^N 𝓑`: (a) `∧^N 𝓑` is the orthogonal Hilbert sum over `L ≥ 0` of its degree-`L` blocks (monomials
   of different total degree are orthogonal and span a dense subspace); (b) every `P_{ij}^{(1)}`
   preserves total degree (`w` and `Z` both have degree one) and its restriction to the degree-`L`
   block is the block projector defined above (a polynomial of degree `L` has relative degree exactly
   one iff it is of the form `w·g(Z, others)`, the eigenvalue-1 eigenspace of `w∂_w`); (c) hence
   `H_N^pl` is a bounded (norm `≤ binom N 2`) block-diagonal operator, and so is
   `T = (H_N^pl)² − γ_* H_N^pl`; for `ψ = ∑_L ψ_L`, `⟪ψ, Tψ⟫ = ∑_L ⟪ψ_L, T_L ψ_L⟫`, which is `≥ 0` for all
   `ψ` iff every block term is. The blocks with `L` too small to carry an antisymmetric state
   (`L < N(N−1)/2`) have `PAlt = {0}` and the inequality is vacuous there.
   The degree-`L` block is a sub-space of the UNTRUNCATED `𝓑^{⊗N}` (each `x_k ≤ L` automatically), so
   no truncation of `𝓑` is involved.

10. **The "Equivalently, `H ≥ γ_*(I − P_0)`" clause of `cor:plane`** is not separately stated; for a
    self-adjoint operator it is equivalent to `H² ≥ γ_* H` by the spectral theorem (spectrum in
    `{0} ∪ [γ_*, ∞)`).

11. **`γ_*`** is the real number `4616733319001/10^14` (the source also asserts `γ_* > 1/25`, which is
    arithmetic and not stated as a claim).
-/
