import Mathlib
/-! Readings of run 2026-12-09T0428Z (Laughlin family), concatenated verbatim from A/, B/, C/reading.lean (import lines dropped; each file wrapped in its own section so its `open`s stay local). -/
section ReadingFileA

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

end ReadingFileA

section ReadingFileB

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

end ReadingFileB

section ReadingFileC

/-!
# Blind reading C: Laughlin spectral gap (target O)

Written only from `BRIEF.md` and `sources/excerpts.tex`, plus Mathlib names.

## Modelling choices (summary)

* Single-particle space `U_Q` (spin Q/2, dimension Q+1). Its orthonormal basis is the
  normalized lowering basis `e_0, ..., e_Q` of the excerpt (`e_p` ~ u^{Q-p} v^p up to
  normalization). We represent it by its coordinates, i.e. the modes are `Fin (Q+1)`,
  with the standard inner product. This is a model, not a proof that it is SU(2)-covariant.
* Fock space `F_Q`: occupation basis `Finset (Fin (Q+1))`. A subset `S` is the normalized
  wedge `e_{s_1} ∧ ... ∧ e_{s_n}` with `s_1 < ... < s_n`. The N-particle space `∧^N U_Q`
  is the span of the basis vectors with `S.card = N`. So `F_Q = ⊕_{N=0}^{Q+1} ∧^N U_Q`
  automatically, and N ranges over all of 0..Q+1. Wedge basis vectors have norm one
  (the source's convention).
* Fermionic annihilators `c_j` are defined on this basis by the usual sign rule
  `c_j |T> = (-1)^{#{t in T : t < j}} |T \ {j}>` when `j` is in `T`, else `0`. These are
  the adjoints of left wedge multiplication by `e_j`. Matrix entry `(row T', col T)`.
* For a pair vector `a = sum_{i<j} a_{ij} e_i ∧ e_j` in `∧^2`, `B(a) = sum_{i<j} conj(a_{ij}) c_j c_i`.
  This is the source's conjugate-linear `B` on `∧^2`, using `B(e_i ∧ e_j) = B(e_j) B(e_i)`
  from `B(v ∧ w) = B(w) B(v)`.
* `H_Q = sum_p B_p† B_p` (source eq. `fockH`), with `B_p = B(v_p)` for an orthonormal
  basis `v_p` of the pair-spin-(Q-1) summand `V_Q ⊂ ∧^2 U_Q`.
* `H_{N,Q}` is the restriction of `H_Q` to the `N`-particle block. The restriction of
  `H_Q` to `∧^N` is the source's physical sum over pairs of `P^{(1)}_{ij}` only by the
  source's own identity (eq. `fockH` and the sentence after it). We take that identity
  on trust and do not prove it here.

## How each projector is defined

* Pair projector `P^{(1)}` onto pair spin Q-1 (sphere). It is defined as
  `sum_p |v_p><v_p|` with coefficients `v_p(i,j)` taken from the source's Lemma `lem:pair`
  (formula `eq:pair`), that is, ON TRUST. Here `v_p(i,j) = 0` unless `i<j` and `i+j = p+1`.
  The orthonormality of the family and the spin-(Q-1) membership are the source's claims.
  So this link rests on the source's lemma, not on a Casimir definition from scratch.
* Pair projector `P^{(1)}` on the plane. It is derived here from the definition
  "relative degree one": in the two-particle block of total degree `m`, the antisymmetric
  states are spanned by `e_i ∧ e_j` (i<j, i+j=m). The relative-degree-one subspace is the
  one-dimensional span of `w Z^{m-1}`, with `w = (z1-z2)/sqrt 2`, `Z = (z1+z2)/sqrt 2`.
  Its coefficients come from expanding `(z1 - z2)(z1+z2)^{m-1}`, with the tensor-to-Fock
  factor `sqrt(i! j!)`, then normalized. This is a DERIVED definition, not taken on trust.
  The overall `2^{m/2}` factor and any phase are irrelevant to the projector.
* Laughlin projector `P_{L,N}`. It is `|Ψ><Ψ| / ||Ψ||^2`, where `Ψ` is the coefficient
  vector of `∏_{i<j}(u_i v_j - u_j v_i)^3` in the Fock basis, computed as an actual
  `MvPolynomial` coefficient extraction (not taken on trust). `Ψ(S)` is the coefficient of
  `∏_i u_i^{Q - s_i} v_i^{s_i}` (with `s` the increasing enumeration of `S`), divided by
  `∏_i sqrt(binom(Q, s_i))` to match the normalized basis `e_p ∝ sqrt(binom(Q,p)) u^{Q-p} v^p`.
  Global scalars are irrelevant to the projector.

## Ambiguities and choices

1. Inner products and normalizations. The source uses orthonormal wedge bases with norm-one
   wedges. The inner product on `∧^N` is the one induced by the Fock basis `{e_S}`.
   The single-particle inner product is the standard one on `ℂ^{Q+1}` in the basis `e_p`.
2. Signs and phases. The source fixes `v_0 = -e_0 ∧ e_1`. This is consistent with the
   formula `eq:pair` at `p=0`, which gives `v_0(0,1) = -1`. The Fock sign rule above is the
   standard one for `c_j`. Ψ is defined up to a global scalar; the projector does not see it.
3. "≥" between self-adjoint operators means `A - B` positive semidefinite, in the sense of
   `Matrix.PosSemidef` (Hermitian with nonnegative quadratic form on finitely supported
   vectors).
4. "Sufficiently large". Theorem `thm:fock` is existential in `Q_γ`. We add `2 ≤ Q_γ`
   (the source states its operator argument for `Q ≥ 2`). This is a harmless strengthening,
   since any larger threshold also works. For the corollary, `N_0 ≥ 2`, and `Q = 3(N-1)`
   is evaluated only for `N ≥ 2`, so there is no ℕ underflow.
5. Domain of each inequality. Theorem `thm:fock` is on all of `F_Q` (all N in 0..Q+1). The
   corollary is on `∧^N U_Q` with `N ≥ N_0`. The planar corollary is per block (N, L)
   (fixed particle number and fixed total degree), as the brief allows. A per-block
   statement for all L implies the statement on the whole finitely-supported space, because
   `H^pl_N` preserves total degree and each finitely supported vector splits into finitely
   many blocks. The reverse direction is trivial. The model is finite because the block
   `(N, L)` lives on modes `Fin (L+1)`, and every mode in a state of total degree `L` is at
   most `L`.
6. Junk values. `sphereCoef` and `planarH` use ℕ subtraction only where the index is
   guaranteed non-negative (`2*Q-2`, `m-1` under `i<j, i+j=m`, and `Q - s_i` with `s_i ≤ Q`).
   Divisions by zero can occur only at `Q < 2` (sphere coefficient) or `Ψ = 0`
   (projector). Both are excluded by the hypotheses of the claims or are known nonzero.
   `Matrix.PosSemidef` is used, not `sSup`/`sInf`, and nothing uses `Nat.card`/`ncard`.
7. Whether N ranges over all of 0..Q+1. Yes, in `F_Q` the N-block is `Finset` cardinality `N`
   and is empty for `N > Q+1`. The corollary uses `N ≥ N_0` and `Q = 3(N-1) ≥ N-1`, so
   `N ≤ Q+1` holds (`3(N-1) + 1 ≥ N`).
-/

open Matrix MvPolynomial
open scoped ComplexOrder

namespace ReaderLC

/-! ## Fock machinery on modes `Fin M` -/

/-- Fermionic sign `(-1)^{#{t ∈ T : t < j}}`. -/
def fsign {M : ℕ} (j : Fin M) (T : Finset (Fin M)) : ℂ :=
  (-1) ^ (T.filter (· < j)).card

/-- Annihilator `c_j` on the occupation basis. Entry `(T', T)` is `⟨e_{T'}, c_j e_T⟩`. -/
def cAnn {M : ℕ} (j : Fin M) : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ :=
  fun T' T => if j ∈ T ∧ T' = T.erase j then fsign j (T.erase j) else 0

/-- `B(a) = ∑_{i<j} conj(a_{ij}) c_j c_i` for the pair vector `a = ∑_{i<j} a_{ij} e_i ∧ e_j`.
Here `B(e_i ∧ e_j) = c_j c_i`, following `B(v ∧ w) = B(w) B(v)`. -/
def Bop {M : ℕ} (a : Fin M → Fin M → ℂ) : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ :=
  ∑ i : Fin M, ∑ j : Fin M, if i < j then (star (a i j)) • (cAnn j * cAnn i) else 0

/-- Restriction of a Fock-space matrix to the states satisfying `P`. -/
def restrictTo {M : ℕ} (P : Finset (Fin M) → Prop) [DecidablePred P]
    (A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) : Matrix {S // P S} {S // P S} ℂ :=
  fun S T => A S.1 T.1

/-! ## Sphere -/

/-- The constant `γ_* = 4616733319001 / 10^14 > 1/25` (source `sec:intro`). -/
noncomputable def gammaStar : ℝ := 4616733319001 / 10 ^ 14

/-- Pair-spin-(Q-1) coefficients `v_p(i,j)` (source `lem:pair`, eq. `pair`), TAKEN ON TRUST.
Zero unless `i < j` and `i + j = p + 1`. Requires `Q ≥ 2` to avoid `2*Q-2` underflow. -/
noncomputable def sphereCoef (Q p i j : ℕ) : ℝ :=
  if i < j ∧ i + j = p + 1 then
    ((i : ℝ) - (j : ℝ)) * Real.sqrt
      ((Q.descFactorial i : ℝ) * (Q.descFactorial j : ℝ) * (p.factorial : ℝ) /
        ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ)))
  else 0

/-- `H_Q = ∑_{p=0}^{2Q-2} B_p† B_p` with `B_p = B(v_p)` (source eq. `fockH`), on `F_Q`. -/
noncomputable def sphereH (Q : ℕ) : Matrix (Finset (Fin (Q + 1))) (Finset (Fin (Q + 1))) ℂ :=
  ∑ p : Fin (2 * Q - 1),
    (Bop (fun i j : Fin (Q + 1) => ((sphereCoef Q p.1 i.1 j.1 : ℝ) : ℂ)))ᴴ *
      Bop (fun i j : Fin (Q + 1) => ((sphereCoef Q p.1 i.1 j.1 : ℝ) : ℂ))

/-- `H_{N,Q}`: restriction of `H_Q` to `∧^N U_Q`. -/
noncomputable def sphereRes (Q N : ℕ) :
    Matrix {S : Finset (Fin (Q + 1)) // S.card = N} {S : Finset (Fin (Q + 1)) // S.card = N} ℂ :=
  restrictTo (fun S : Finset (Fin (Q + 1)) => S.card = N) (sphereH Q)

/-- Laughlin polynomial `∏_{i<j} (u_i v_j - u_j v_i)^3` in variables `(u_i, v_i) = (X (i,0), X (i,1))`. -/
noncomputable def laughPoly (N : ℕ) : MvPolynomial (Fin N × Fin 2) ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
    (X (p.1, 0) * X (p.2, 1) - X (p.2, 0) * X (p.1, 1)) ^ 3

/-- Laughlin vector `Ψ_{L,N}` in the Fock basis of `∧^N U_Q`, with `Q = 3(N-1)` in the corollary.
`Ψ(S)` is the coefficient of `∏_i u_i^{Q - s_i} v_i^{s_i}` (with `s` the increasing enumeration of `S`),
divided by `∏_i sqrt(binom(Q, s_i))`. -/
noncomputable def laughVec (Q N : ℕ) :
    {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ :=
  fun S =>
    let s : Fin N → Fin (Q + 1) := fun i => S.1.orderEmbOfFin S.2 i
    let e : (Fin N × Fin 2) →₀ ℕ := (Finsupp.equivFunOnFinite).symm
      (fun x : Fin N × Fin 2 => if x.2 = 0 then Q - (s x.1 : ℕ) else (s x.1 : ℕ))
    (laughPoly N).coeff e / ∏ i : Fin N, (((Nat.choose Q (s i : ℕ) : ℝ)).sqrt : ℂ)

/-- Laughlin projector `P_{L,N} = |Ψ><Ψ| / ||Ψ||^2` on `∧^N U_Q`. -/
noncomputable def laughProj (Q N : ℕ) :
    Matrix {S : Finset (Fin (Q + 1)) // S.card = N} {S : Finset (Fin (Q + 1)) // S.card = N} ℂ :=
  (((∑ S, Complex.normSq (laughVec Q N S))⁻¹ : ℝ) : ℂ) •
    Matrix.vecMulVec (laughVec Q N) (star (laughVec Q N))

/-! ## Plane (Bargmann, per block) -/

/-- Unnormalized coefficient of `z1^i z2^j` (i+j=m) in `(z1 - z2)(z1+z2)^{m-1}`, times `sqrt(i! j!)`
(tensor-to-Fock factor). Guard `1 ≤ i` avoids the ℕ underflow `i - 1`. -/
noncomputable def rawPl (m i j : ℕ) : ℝ :=
  ((if 1 ≤ i then ((m - 1).choose (i - 1) : ℝ) else 0) - ((m - 1).choose i : ℝ)) *
    Real.sqrt ((i.factorial : ℝ) * (j.factorial : ℝ))

/-- Unit pair vector of total degree `m` in `∧^2 𝓑`, the span of `w Z^{m-1}` (relative degree one).
Zero unless `i < j` and `i + j = m`. -/
noncomputable def pairVecPl (m i j : ℕ) : ℝ :=
  if i < j ∧ i + j = m then
    rawPl m i j / Real.sqrt (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      if a < b ∧ a + b = m then rawPl m a b ^ 2 else 0)
  else 0

/-- Planar two-body operator on Fock modes `Fin M`: `∑_{m<M} B_m† B_m` with `B_m = B(pairVecPl m)`. -/
noncomputable def planarH (M : ℕ) : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ :=
  ∑ m : Fin M,
    (Bop (fun i j : Fin M => ((pairVecPl m.1 i.1 j.1 : ℝ) : ℂ)))ᴴ *
      Bop (fun i j : Fin M => ((pairVecPl m.1 i.1 j.1 : ℝ) : ℂ))

/-- Planar `H^pl_N` restricted to the block of fixed particle number `N` and total degree `L`.
Modes are `Fin (L+1)`, which is enough because every mode of a degree-`L` state is at most `L`. -/
noncomputable def planarBlock (N L : ℕ) :
    Matrix {S : Finset (Fin (L + 1)) // S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L}
      {S : Finset (Fin (L + 1)) // S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L} ℂ :=
  restrictTo (fun S : Finset (Fin (L + 1)) => S.card = N ∧ ∑ i ∈ S, (i : ℕ) = L) (planarH (L + 1))

/-! ## Claims -/

/-- Theorem `thm:fock`. For `0 < γ < γ_*` there is `Q_γ ≥ 2` such that `H_Q² - γ H_Q ⪰ 0` on `F_Q`
for every `Q ≥ Q_γ`. -/
theorem reading_fock : ∀ γ : ℝ, 0 < γ → γ < gammaStar →
    ∃ Qγ : ℕ, 2 ≤ Qγ ∧ ∀ Q : ℕ, Qγ ≤ Q →
      ((sphereH Q) * (sphereH Q) - (γ : ℂ) • sphereH Q).PosSemidef := by
  sorry

/-- Corollary `thm:main`. There is `N_0 ≥ 2` such that for `N ≥ N_0` and `Q = 3(N-1)`,
`H_{N,Q} - (1/25)(I - P_{L,N}) ⪰ 0` on `∧^N U_Q`. -/
theorem reading_main : ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
    (sphereRes (3 * (N - 1)) N -
      ((1 / 25 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - laughProj (3 * (N - 1)) N)).PosSemidef := by
  sorry

/-- Corollary `cor:plane`, per block. For every `N ≥ 2` and every total degree `L`,
`(H^pl)² - γ_* H^pl ⪰ 0` on the block `(N, L)` of `∧^N 𝓑`. -/
theorem reading_plane : ∀ N : ℕ, 2 ≤ N → ∀ L : ℕ,
    (planarBlock N L * planarBlock N L - ((gammaStar : ℝ) : ℂ) • planarBlock N L).PosSemidef := by
  sorry

end ReaderLC

end ReadingFileC

