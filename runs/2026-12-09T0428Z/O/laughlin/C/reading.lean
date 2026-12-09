import Mathlib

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
