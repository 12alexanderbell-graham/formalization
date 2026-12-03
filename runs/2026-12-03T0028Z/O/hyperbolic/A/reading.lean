import Mathlib

/-!
# Reader A: a hyperbolicity cone that is not spectrahedral (O123)

Blind reading of the abstract, the introduction, Theorem 1.1 and Corollary 1.2 of
"A Nonspectrahedral Hyperbolicity Cone".

Polynomials are `MvPolynomial σ ℝ` over a finite index type `σ`; a point of the ambient
space is a coordinate vector `σ → ℝ`. The 23-dimensional space `Sym⁴ × Sym⁴ × ℝ³` is
coordinatized by the index type `Idx = SymIdx ⊕ SymIdx ⊕ Fin 3`, where `SymIdx` is the set of
pairs `(i, j)` of `Fin 4` with `i ≤ j` (ten of them): the coordinate `(i, j)` of a symmetric
matrix is its `(i, j)` entry (equal to its `(j, i)` entry).
-/

namespace ReaderA

open Matrix

/-! ## General notions -/

section General

variable {σ : Type*} [Fintype σ]

/-- The univariate polynomial `t ↦ p(t e - x)`. -/
noncomputable def restrictLine (p : MvPolynomial σ ℝ) (e x : σ → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

/-- `p` is a homogeneous polynomial of some degree `d ≥ 1`, hyperbolic with respect to `e`:
`p(e) ≠ 0` and, for every `x`, every (complex) root of `t ↦ p(t e - x)` is real. -/
def IsHyperbolic (p : MvPolynomial σ ℝ) (e : σ → ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ p.IsHomogeneous d ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ x : σ → ℝ, ∀ z : ℂ, Polynomial.aeval z (restrictLine p e x) = 0 → z.im = 0

/-- The closed hyperbolicity cone `Λ₊(p, e)`: the points `x` all of whose roots
`λ_j(x)` (the roots of `t ↦ p(t e - x)`) are `≥ 0`. For hyperbolic `p` every root is real, so
it is enough to ask that every real root be nonnegative. -/
def hypCone (p : MvPolynomial σ ℝ) (e : σ → ℝ) : Set (σ → ℝ) :=
  {x | ∀ t : ℝ, (restrictLine p e x).eval t = 0 → 0 ≤ t}

/-- A cone `K` is spectrahedral if `K = {x : ∑ xᵢ Aᵢ ⪰ 0}` for real symmetric `N × N`
matrices `Aᵢ`, for some finite `N ≥ 1`. -/
def IsSpectrahedral (K : Set (σ → ℝ)) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ A : σ → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x | (∑ i, x i • A i).PosSemidef}

end General

/-! ## Coordinates on `Sym⁴ × Sym⁴ × ℝ³` -/

/-- Upper-triangular index pairs of a `4 × 4` symmetric matrix (ten of them). -/
abbrev SymIdx : Type := {ij : Fin 4 × Fin 4 // ij.1 ≤ ij.2}

/-- Coordinates of `Sym⁴ × Sym⁴ × ℝ³`: entries of `X`, entries of `Z`, then `y`. -/
abbrev Idx : Type := SymIdx ⊕ SymIdx ⊕ Fin 3

/-- The symmetric matrix whose `(i, j)` and `(j, i)` entries are `v (i, j)` for `i ≤ j`. -/
def symOf {S : Type*} (v : SymIdx → S) : Matrix (Fin 4) (Fin 4) S :=
  Matrix.of fun i j =>
    if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), (not_le.mp h).le⟩

/-- The coordinate vector of `(X, Z, y)` (only the upper triangles of `X`, `Z` are read;
this is used only on symmetric `X`, `Z`). -/
def toPoint (X Z : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 3 → ℝ) : Idx → ℝ
  | Sum.inl ij => X ij.1.1 ij.1.2
  | Sum.inr (Sum.inl ij) => Z ij.1.1 ij.1.2
  | Sum.inr (Sum.inr k) => y k

/-- The point `e = (I₄, I₄, 0)`. -/
def ePt : Idx → ℝ := toPoint 1 1 0

/-! ## The explicit polynomial -/

/-- `Q(y) ∈ Sym³`: `Q(y)ᵢᵢ = yᵢ² + y_{i+1}²` and `Q(y)ᵢⱼ = - yᵢ yⱼ` for `i ≠ j`, indices
cyclic (addition in `Fin 3` is cyclic). -/
def Qmat {S : Type*} [CommRing S] (y : Fin 3 → S) : Matrix (Fin 3) (Fin 3) S :=
  Matrix.of fun i j => if i = j then y i ^ 2 + y (i + 1) ^ 2 else -(y i * y j)

/-- The Choi–Lam form `b(z, y)` (recorded for reference; `b(z, y) = zᵀ Q(y) z`). -/
def bForm {S : Type*} [CommRing S] (z y : Fin 3 → S) : S :=
  (∑ i, z i ^ 2 * y i ^ 2) - 2 * (∑ i, ∑ j, if i < j then z i * y i * z j * y j else 0)
    + ∑ i, z i ^ 2 * y (i + 1) ^ 2

/-- `Φ_y`: writing a `4 × 4` matrix in blocks `[[a, rᵀ], [r, T]]` (sizes `1 + 3`),
`Φ_y = [[tr(Q(y) T), -rᵀ Q(y)], [-Q(y) r, a Q(y)]]`. The column `r` is read from the lower-left
block (for symmetric input the upper-right block is `rᵀ`). -/
def Phi {S : Type*} [CommRing S] (y : Fin 3 → S) (M : Matrix (Fin 4) (Fin 4) S) :
    Matrix (Fin 4) (Fin 4) S :=
  let M' : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) S :=
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 3)).symm
      (finSumFinEquiv (m := 1) (n := 3)).symm M
  let a : S := M'.toBlocks₁₁ 0 0
  let r : Matrix (Fin 3) (Fin 1) S := M'.toBlocks₂₁
  let T : Matrix (Fin 3) (Fin 3) S := M'.toBlocks₂₂
  let Q := Qmat y
  Matrix.reindex (finSumFinEquiv (m := 1) (n := 3)) (finSumFinEquiv (m := 1) (n := 3))
    (Matrix.fromBlocks (Matrix.of fun _ _ => Matrix.trace (Q * T)) (-(rᵀ * Q)) (-(Q * r))
      (a • Q))

/-- The generic symmetric matrix `X` of variables. -/
noncomputable def Xvar : Matrix (Fin 4) (Fin 4) (MvPolynomial Idx ℝ) :=
  symOf fun ij => MvPolynomial.X (Sum.inl ij)

/-- The generic symmetric matrix `Z` of variables. -/
noncomputable def Zvar : Matrix (Fin 4) (Fin 4) (MvPolynomial Idx ℝ) :=
  symOf fun ij => MvPolynomial.X (Sum.inr (Sum.inl ij))

/-- The variables `y`. -/
noncomputable def yvar : Fin 3 → MvPolynomial Idx ℝ :=
  fun k => MvPolynomial.X (Sum.inr (Sum.inr k))

/-- `p(X, Z, y) = det((det X) Z - Φ_y(adj X))`, as a polynomial in the 23 coordinates
(determinant and adjugate are taken over the polynomial ring, so `p` is a polynomial). -/
noncomputable def pPoly : MvPolynomial Idx ℝ :=
  Matrix.det (Matrix.det Xvar • Zvar - Phi yvar (Matrix.adjugate Xvar))

/-- `det X` as a polynomial in the 23 coordinates. -/
noncomputable def detX : MvPolynomial Idx ℝ := Matrix.det Xvar

/-- The closed hyperbolicity cone `K = Λ₊(p, e)`. -/
def Kcone : Set (Idx → ℝ) := hypCone pPoly ePt

/-! ## Theorem 1.1 -/

/-- Theorem 1.1, part 1: `p` is homogeneous of degree `20`. -/
theorem reading_thm_1_1_homogeneous : pPoly.IsHomogeneous 20 := sorry

/-- Theorem 1.1, part 2: `p` is hyperbolic with respect to `e = (I₄, I₄, 0)`. -/
theorem reading_thm_1_1_hyperbolic : IsHyperbolic pPoly ePt := sorry

/-- Theorem 1.1, part 3: `p(e) = 1`. -/
theorem reading_thm_1_1_value : MvPolynomial.eval ePt pPoly = 1 := sorry

/-- Theorem 1.1, part 4: `K` is not spectrahedral: for every finite `N ≥ 1` and every real
linear map `L` from the 23-dimensional space to `Sym^N`, `K ≠ {L ⪰ 0}`. -/
theorem reading_thm_1_1_not_spectrahedral :
    ∀ N : ℕ, 1 ≤ N → ∀ L : (Idx → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
      (∀ x, (L x).IsSymm) → Kcone ≠ {x | (L x).PosSemidef} := sorry

/-- Theorem 1.1, part 4, in the form of the definition `(1.1)`. -/
theorem reading_thm_1_1_not_spectrahedral' : ¬ IsSpectrahedral Kcone := sorry

/-! ## Corollary 1.2 -/

/-- Corollary 1.2: `q = p / det X` extends to a homogeneous polynomial of degree `16` in the
same 23 variables, hyperbolic w.r.t. `e`, with `q(e) = 1`, `Λ₊(q, e) = K`, not spectrahedral.
"Extends" is stated pointwise where `det X ≠ 0` (no polynomial division). -/
theorem reading_cor_1_2 :
    ∃ q : MvPolynomial Idx ℝ,
      (∀ x : Idx → ℝ, MvPolynomial.eval x detX ≠ 0 →
        MvPolynomial.eval x q = MvPolynomial.eval x pPoly / MvPolynomial.eval x detX) ∧
      q.IsHomogeneous 16 ∧ IsHyperbolic q ePt ∧ MvPolynomial.eval ePt q = 1 ∧
      hypCone q ePt = Kcone ∧ ¬ IsSpectrahedral (hypCone q ePt) := sorry

/-! ## The abstract -/

/-- Abstract: there is a homogeneous polynomial of degree `16` in `23` real variables whose
hyperbolicity cone (w.r.t. some `e` for which it is hyperbolic) is not spectrahedral. -/
theorem reading_abstract :
    ∃ q : MvPolynomial (Fin 23) ℝ, q.IsHomogeneous 16 ∧
      ∃ e : Fin 23 → ℝ, IsHyperbolic q e ∧ ¬ IsSpectrahedral (hypCone q e) := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Polynomial representation. `MvPolynomial σ ℝ` with `σ` finite. Homogeneity of degree `d`
   is `MvPolynomial.IsHomogeneous p d`. `p(t e - x)` is the univariate polynomial
   `restrictLine p e x`, obtained by substituting `C (e i) * X - C (x i)` for each variable.

2. "Every root is real". Stated as: every complex root `z` of `t ↦ p(t e - x)` has
   `z.im = 0`. Under homogeneity of degree `d` and `p(e) ≠ 0`, the leading coefficient of this
   univariate polynomial is `p(e) ≠ 0`, so it is never the zero polynomial; no junk arises.

3. Hyperbolicity includes "homogeneous of degree `d ≥ 1`" as an existential over `d`.

4. The cone `Λ₊(p, e)`. The roots with multiplicity `λ₁(x), …, λ_d(x)` are not named; the cone
   is the set of `x` all of whose real roots are nonnegative. For hyperbolic `p` (all roots
   real) this is exactly "`λ_j(x) ≥ 0` for all `j`". For non-hyperbolic polynomials the two
   readings could differ, but the cone is only used for hyperbolic polynomials.

5. Spectrahedral. `∃ N ≥ 1, ∃ symmetric Aᵢ, K = {x | (∑ xᵢ Aᵢ).PosSemidef}`; `Matrix.PosSemidef`
   includes Hermitian (here symmetric). The symmetric-`Aᵢ` requirement is `Matrix.IsSymm`.

6. Coordinates. `Sym⁴ × Sym⁴ × ℝ³` is identified with `Idx → ℝ`, `Idx` = ten upper-triangular
   entries of `X`, ten of `Z`, three of `y` (23 coordinates). A real linear map on
   `Sym⁴ × Sym⁴ × ℝ³` is the same as a real linear map on `Idx → ℝ`, so Theorem 1.1 part 4 is
   stated with `L : (Idx → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ` taking symmetric values (the
   paper's `L` lands in `Sym^N`). Equivalently (`reading_thm_1_1_not_spectrahedral'`) the cone
   is not of the form `(1.1)`. `e = (I₄, I₄, 0)` is `toPoint 1 1 0`.

7. The polynomial. `X`, `Z` are generic symmetric matrices of variables (`symOf`), and
   `p = det((det X) Z - Φ_y(adj X))` is computed over the ring `MvPolynomial Idx ℝ`; the
   adjugate over a commutative ring is polynomial in the entries, so "polynomial even when `X`
   is singular" is automatic; no inverse of `X` is used.

8. `Φ_y` uses the block decomposition `1 + 3` of `Fin 4` (`finSumFinEquiv`), with `a` the
   `(0, 0)` entry, `r` the lower-left `3 × 1` block and `T` the lower-right `3 × 3` block. The
   paper defines `Φ_y` on `Sym⁴`, where the upper-right block is `rᵀ`; for non-symmetric input
   our `Φ_y` ignores the upper-right block. It is only applied to `adj X` with `X` symmetric,
   which is symmetric. "Indices cyclic": `i + 1` is addition in `Fin 3`.

9. Corollary 1.2. "`q = p / det X` extends to a polynomial" is stated as: there is a polynomial
   `q` with `q(x) = p(x) / det X(x)` wherever `det X(x) ≠ 0` (real division with nonzero
   denominator, so no `x / 0` junk and no polynomial division). The rest is literal.

10. The abstract. "A homogeneous polynomial of degree `16` in `23` real variables" is
    `MvPolynomial (Fin 23) ℝ` homogeneous of degree `16`; "its hyperbolicity cone" presupposes
    a direction `e` of hyperbolicity, existentially quantified; "no representation by a finite
    homogeneous real symmetric linear matrix inequality" is `¬ IsSpectrahedral`. The abstract
    does not say which `e`; the corollary gives `e = (I₄, I₄, 0)`.

11. `bForm` (the Choi–Lam form) is defined for reference only; the identity `b = zᵀ Q z` is
    not stated as a claim.

Junk-value audit: no ℕ subtraction; the only division is in Corollary 1.2 under the hypothesis
that the denominator is nonzero; no `sSup`/`sInf`, logarithms, powers, cardinalities,
derivatives or integrals; `Matrix.det` appears only as a polynomial, never in a real power.
-/
