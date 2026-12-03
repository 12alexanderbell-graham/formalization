import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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
end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open scoped Matrix

namespace ReaderB

/-! Hyperbolicity cones without semidefinite lifts: reading of the statements. -/

/-! ## Generic notions -/

section Generic

variable {ι : Type*} [Fintype ι]

/-- The univariate polynomial `t ↦ p(t e - x)`, built by substituting `C (e i) * X - C (x i)`
for the `i`-th variable. -/
noncomputable def rootPoly (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

/-- `p` is a homogeneous polynomial of degree `d ≥ 1` hyperbolic with respect to `e`:
`p(e) ≠ 0` and, for every `x`, the polynomial `t ↦ p(t e - x)` splits over `ℝ`
(equivalently, all its complex roots are real). -/
def IsHyperbolic (p : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ) : Prop :=
  1 ≤ d ∧ p.IsHomogeneous d ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ x : ι → ℝ, Polynomial.Splits (rootPoly p e x)

/-- The closed hyperbolicity cone: all roots (as a multiset, so with multiplicity) of
`t ↦ p(t e - x)` are `≥ 0`. Only meaningful when `p` is hyperbolic w.r.t. `e`
(then `rootPoly p e x ≠ 0`, so `roots` is not a junk value). -/
def closedCone (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ t ∈ (rootPoly p e x).roots, 0 ≤ t}

/-- A cone `K` is spectrahedral: `K = {x | L x ⪰ 0}` for a linear map `L` into the real
symmetric `N × N` matrices (`L x = ∑ xᵢ Aᵢ`), for some finite `N ≥ 1`. -/
def IsSpectrahedral (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ L : (ι → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
    (∀ x, (L x).IsSymm) ∧ K = {x | (L x).PosSemidef}

end Generic

/-! ## The explicit polynomial -/

/-- Coordinates of `𝕊⁴`: the ten entries `(i, j)` with `i ≤ j`. -/
abbrev Idx : Type := {q : Fin 4 × Fin 4 // q.1 ≤ q.2}

/-- The ambient space `𝕊⁴ × 𝕊⁴ × ℝ³`, coordinatized by `10 + 10 + 3 = 23` real numbers. -/
abbrev Amb : Type := Idx ⊕ Idx ⊕ Fin 3

theorem reading_dim_Amb : Fintype.card Amb = 23 := by
  sorry

/-- The symmetric `4 × 4` matrix with the given upper-triangular coordinates. -/
def symMat (c : Idx → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_lt (not_le.1 h)⟩

/-- `Q(y) ∈ 𝕊³`, indices cyclic (`Fin 3` addition wraps): `Q_ii = y_i² + y_{i+1}²`,
`Q_ij = -y_i y_j` for `i ≠ j`. -/
def Qm (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then y i ^ 2 + y (i + 1) ^ 2 else -(y i * y j)

/-- The coefficient-one Choi–Lam biquadratic form `b(z, y)`. -/
def bform (z y : Fin 3 → ℝ) : ℝ :=
  (∑ i, z i ^ 2 * y i ^ 2) - 2 * (∑ i, ∑ j with i < j, z i * y i * z j * y j)
    + ∑ i, z i ^ 2 * y (i + 1) ^ 2

/-- `b(z, y) = zᵀ Q(y) z`. -/
theorem reading_b_eq_quadratic (z y : Fin 3 → ℝ) :
    bform z y = z ⬝ᵥ (Qm y *ᵥ z) := by
  sorry

/-- The linear map `Φ_y : 𝕊⁴ → 𝕊⁴`, written for a matrix `S = [[a, rᵀ], [r, T]]`
(first row/column of index `0`, the `3 × 3` block of indices `1,2,3` is `T`):
`Φ_y S = [[tr(Q T), -rᵀ Q], [-Q r, a Q]]`. -/
def Phi (y : Fin 3 → ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a : ℝ := S 0 0
  let r : Fin 3 → ℝ := fun k => S 0 k.succ
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => S i.succ j.succ
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) (Matrix.trace (Qm y * T)) (fun j' => -((r ᵥ* Qm y) j')) j)
      (fun i' => Fin.cases (motive := fun _ => ℝ) (-((Qm y *ᵥ r) i')) (fun j' => a * Qm y i' j') j)
      i

/-- The `𝕊⁴`-coordinates of `X`. -/
def Xof (v : Amb → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := symMat fun q => v (Sum.inl q)
/-- The `𝕊⁴`-coordinates of `Z`. -/
def Zof (v : Amb → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := symMat fun q => v (Sum.inr (Sum.inl q))
/-- The `ℝ³`-coordinates `y`. -/
def yof (v : Amb → ℝ) : Fin 3 → ℝ := fun k => v (Sum.inr (Sum.inr k))

/-- `p(X, Z, y) = det((det X) Z - Φ_y(adj X))`, as a function on the coordinatized space. -/
noncomputable def pfun (v : Amb → ℝ) : ℝ :=
  Matrix.det ((Matrix.det (Xof v)) • Zof v - Phi (yof v) (Matrix.adjugate (Xof v)))

/-- The point `e = (I₄, I₄, 0)`. -/
def eAmb : Amb → ℝ
  | Sum.inl q => if q.1.1 = q.1.2 then 1 else 0
  | Sum.inr (Sum.inl q) => if q.1.1 = q.1.2 then 1 else 0
  | Sum.inr (Sum.inr _) => 0

/-- `P` is a polynomial representing the function `pfun` (a polynomial over the infinite field
`ℝ` is determined by its values, so this pins `P` down uniquely). -/
def RepP (P : MvPolynomial Amb ℝ) : Prop := ∀ v, MvPolynomial.eval v P = pfun v

/-- `p` is given by a polynomial, i.e. the formula is polynomial even for singular `X`. -/
theorem reading_p_is_polynomial : ∃ P : MvPolynomial Amb ℝ, RepP P := by
  sorry

/-- Theorem 1.1, part 1: `p` is homogeneous of degree 20. -/
theorem reading_thm11_homogeneous :
    ∃ P : MvPolynomial Amb ℝ, RepP P ∧ P.IsHomogeneous 20 := by
  sorry

/-- Theorem 1.1, part 2: `p` is hyperbolic w.r.t. `e = (I₄, I₄, 0)` (degree 20). -/
theorem reading_thm11_hyperbolic :
    ∀ P : MvPolynomial Amb ℝ, RepP P → IsHyperbolic P 20 eAmb := by
  sorry

/-- Theorem 1.1, part 3: `p(e) = 1`. -/
theorem reading_thm11_value_at_e : pfun eAmb = 1 := by
  sorry

/-- Theorem 1.1, part 4: the cone `K = Λ₊(p, e)` is not spectrahedral: for every `N ≥ 1` and
every real linear map `L` into `𝕊^N`, `K ≠ {L ⪰ 0}`. -/
theorem reading_thm11_not_spectrahedral :
    ∀ P : MvPolynomial Amb ℝ, RepP P →
      ∀ N : ℕ, 1 ≤ N → ∀ L : (Amb → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
        (∀ x, (L x).IsSymm) → closedCone P eAmb ≠ {x | (L x).PosSemidef} := by
  sorry

/-- `Q` extends `p / det X`: `Q · det X = p` pointwise (equivalently `Q = p / det X`
wherever `det X ≠ 0`, a dense set, so `Q` is unique). No polynomial division is used. -/
def RepQ (Q : MvPolynomial Amb ℝ) : Prop :=
  ∀ v, MvPolynomial.eval v Q * Matrix.det (Xof v) = pfun v

/-- Corollary 1.2: `q = p / det X` extends to a homogeneous polynomial of degree 16, hyperbolic
w.r.t. `e`, with `q(e) = 1`, same cone `K`, and `K` is not spectrahedral. -/
theorem reading_cor12_exists_homogeneous :
    ∃ Q : MvPolynomial Amb ℝ, RepQ Q ∧ Q.IsHomogeneous 16 := by
  sorry

theorem reading_cor12_hyperbolic :
    ∀ Q : MvPolynomial Amb ℝ, RepQ Q → IsHyperbolic Q 16 eAmb := by
  sorry

theorem reading_cor12_value_at_e :
    ∀ Q : MvPolynomial Amb ℝ, RepQ Q → MvPolynomial.eval eAmb Q = 1 := by
  sorry

theorem reading_cor12_same_cone :
    ∀ P Q : MvPolynomial Amb ℝ, RepP P → RepQ Q → closedCone Q eAmb = closedCone P eAmb := by
  sorry

theorem reading_cor12_not_spectrahedral :
    ∀ Q : MvPolynomial Amb ℝ, RepQ Q →
      ∀ N : ℕ, 1 ≤ N → ∀ L : (Amb → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
        (∀ x, (L x).IsSymm) → closedCone Q eAmb ≠ {x | (L x).PosSemidef} := by
  sorry

/-- The abstract: a homogeneous polynomial of degree 16 in 23 real variables (`Fin 23`),
hyperbolic w.r.t. some point, whose closed hyperbolicity cone is not spectrahedral
(no finite homogeneous real symmetric LMI representation). -/
theorem reading_abstract :
    ∃ (q : MvPolynomial (Fin 23) ℝ) (e : Fin 23 → ℝ),
      IsHyperbolic q 16 e ∧ ¬ IsSpectrahedral (closedCone q e) := by
  sorry

/-!
Ambiguities and choices.

* Polynomial: `MvPolynomial ι ℝ`. The polynomial `p` is given as a function `pfun` and linked
  to an `MvPolynomial` by `RepP` (evaluation agrees everywhere); over `ℝ` this determines it.
  Hyperbolicity of "the function" is stated for every representing polynomial (vacuous only if
  none exists, excluded by `reading_p_is_polynomial`).
* "Every root real": `Polynomial.Splits (rootPoly p e x)` over `ℝ`, i.e. the univariate real
  polynomial is a product of linear factors. The univariate polynomial is nonzero when
  `p` is homogeneous with `p(e) ≠ 0` (its leading behaviour is `p(e) tᵈ`), so no junk case.
* Degree exactly `d`: `IsHomogeneous d` plus `p(e) ≠ 0` (forces `p ≠ 0`); `1 ≤ d` included.
* Roots with multiplicity: `Polynomial.roots` is a multiset; `closedCone` asks each element
  `≥ 0`. For nonzero `rootPoly` this is exactly the paper's `λⱼ(x) ≥ 0`. For a non-hyperbolic
  `p` the definition would use only the real roots, so `closedCone` is only used under
  hyperbolicity hypotheses or, in the not-spectrahedral parts, as the set stated.
  (In the not-spectrahedral parts hyperbolicity is a separate theorem.)
* Spectrahedral: a linear map `L` into `Matrix (Fin N) (Fin N) ℝ` with every value symmetric;
  `PosSemidef` for real matrices is the usual notion. Equivalent to `∑ xᵢ Aᵢ`, `Aᵢ = L(eᵢ)`.
* Coordinates of `𝕊⁴`: ten entries `(i ≤ j)` (`Idx`), 23 total (`reading_dim_Amb`); the matrix
  `symMat` is symmetric by construction. `Phi` splits `S` as `[[a, rᵀ],[r, T]]` using
  `Fin.cases`, index `0` for the first row/column, `k.succ` for the `3 × 3` block.
  Cyclic indices are `Fin 3` addition. `bform`: the pair sum is over `i < j`.
* `(det X) • Z - Φ_y (adj X)` has `adjugate` (polynomial in entries, fine for singular `X`);
  no inverse and no division appears. The `det` is a plain polynomial determinant,
  no real powers, no `Real.log`, no `x/0`. No `sSup`/`sInf`, no `ℕ` subtraction.
* Corollary 1.2: "`q` extends `p/det X`" is rendered as `eval Q * det X = pfun` (no division of
  polynomials); `q(e) = 1` and the degree-16 homogeneity, hyperbolicity, same cone are separate.
* The abstract: read as the existence of a degree-16 hyperbolic polynomial in `Fin 23 → ℝ`
  with a non-spectrahedral cone, "finite homogeneous real symmetric LMI" being
  `IsSpectrahedral` (finite `N ≥ 1`, linear matrix map, symmetric values). This is the
  statement for some hyperbolicity direction `e`; it is a consequence of the corollary
  but is stated independently of `Amb` (transfer via a coordinate bijection is not proved here).
-/

end ReaderB
end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading of the hyperbolicity-cone paper (O123), written from the excerpt only.
Coordinates: the ambient space is `VS := ↥(SymM 4) × ↥(SymM 4) × (Fin 3 → ℝ)`, a real
vector space of dimension 10 + 10 + 3 = 23. Symmetric matrices are the submodule `SymM N`
of `Matrix (Fin N) (Fin N) ℝ` cut out by `Matrix.IsSymm`.
-/

namespace ReaderC

/-- The real symmetric N × N matrices, as a real submodule of all N × N matrices. -/
def SymM (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c

/-- The ambient 23-dimensional space Sym^4 × Sym^4 × R^3 (coordinates X, Z, y). -/
abbrev VS := ↥(SymM 4) × ↥(SymM 4) × (Fin 3 → ℝ)

section generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `p` is homogeneous of degree `d`: `p (c • x) = c ^ d * p x` for all real `c` and all `x`. -/
def IsHomogeneousOfDegree (p : V → ℝ) (d : ℕ) : Prop :=
  ∀ (c : ℝ) (x : V), p (c • x) = c ^ d * p x

/-- `p` is a polynomial function with `n` real coordinates: there is a linear coordinate
isomorphism `φ : V ≃ ℝ^n` and a polynomial `P` in `n` variables with `p = P ∘ φ`. -/
def IsPolynomialFunctionIn (n : ℕ) (p : V → ℝ) : Prop :=
  ∃ (φ : V ≃ₗ[ℝ] (Fin n → ℝ)) (P : MvPolynomial (Fin n) ℝ),
    ∀ v : V, p v = MvPolynomial.eval (φ v) P

/-- `p` is a polynomial function in some finite number of real coordinates. -/
def IsPolynomialFunction (p : V → ℝ) : Prop :=
  ∃ n : ℕ, IsPolynomialFunctionIn n p

/-- For every `x`, the univariate restriction `t ↦ p (t e - x)` is a polynomial in `t`
whose complex roots are all real. This is the statement that the roots of `t ↦ p(te - x)`
are real (the univariate polynomial splits over ℝ, with multiplicity). -/
def HasRealRootsAlongLines (p : V → ℝ) (e : V) : Prop :=
  ∀ x : V, ∃ U : Polynomial ℝ, (∀ t : ℝ, U.eval t = p (t • e - x)) ∧
    ∀ z : ℂ, (U.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0

/-- Hyperbolicity of `p` of degree `d` with respect to `e`. -/
def IsHyperbolic (p : V → ℝ) (d : ℕ) (e : V) : Prop :=
  1 ≤ d ∧ IsHomogeneousOfDegree p d ∧ IsPolynomialFunction p ∧ p e ≠ 0 ∧
    HasRealRootsAlongLines p e

/-- The closed hyperbolicity cone `Λ₊(p, e)`: all roots `t` of `t ↦ p(te - x)` are `≥ 0`.
Roots are taken among complex numbers; for a hyperbolic `p` they are all real. -/
def HypCone (p : V → ℝ) (e : V) : Set V :=
  {x : V | ∃ U : Polynomial ℝ, (∀ t : ℝ, U.eval t = p (t • e - x)) ∧
    ∀ z : ℂ, (U.map (algebraMap ℝ ℂ)).eval z = 0 → 0 ≤ z.re}

/-- A set `K` in `V` is spectrahedral: `K = {x | L x ⪰ 0}` for a real linear map `L` into
real symmetric `N × N` matrices, for some finite `N ≥ 1`. -/
def IsSpectrahedral (K : Set V) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ L : V →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
    (∀ x : V, (L x).IsSymm) ∧ K = {x : V | (L x).PosSemidef}

end generic

/-- The Choi–Lam form `b(z, y)`, as displayed in the excerpt (cyclic indices mod 3,
`Fin 3` addition wraps around). -/
def bForm (z y : Fin 3 → ℝ) : ℝ :=
  (∑ i, z i ^ 2 * y i ^ 2) - 2 * (∑ i, ∑ j, if i < j then z i * y i * (z j * y j) else 0)
    + (∑ i, z i ^ 2 * y (i + 1) ^ 2)

/-- `Q(y) ∈ Sym^3`: diagonal `y_i^2 + y_{i+1}^2`, off-diagonal `-y_i y_j`. -/
def Qm (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then y i ^ 2 + y (i + 1) ^ 2 else -(y i * y j)

/-- The linear map `Φ_y : Sym^4 → Sym^4` on block form `[[a, rᵀ], [r, T]]`
(`a = M 0 0`, `r i = M i.succ 0`, `T i j = M i.succ j.succ`), with output
`[[tr(Q T), -rᵀ Q], [-Q r, a Q]]`. It is defined on all 4 × 4 matrices by the same formula. -/
def Phi (y : Fin 3 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i =>
    Fin.cases (motive := fun _ => Fin 4 → ℝ)
      (Fin.cases (motive := fun _ => ℝ)
        (∑ k, ∑ l, Qm y k l * M l.succ k.succ)
        (fun j => -(∑ k, M k.succ 0 * Qm y k j)))
      (fun i' => Fin.cases (motive := fun _ => ℝ)
        (-(∑ k, Qm y i' k * M k.succ 0))
        (fun j => M 0 0 * Qm y i' j)) i

/-- `p(X, Z, y) = det((det X) Z - Φ_y(adj X))` on `VS`. This is a polynomial in the 23
coordinates; the formula is used as is, even where `X` is singular. -/
def pFun (v : VS) : ℝ :=
  Matrix.det (Matrix.det (v.1 : Matrix (Fin 4) (Fin 4) ℝ) • (v.2.1 : Matrix (Fin 4) (Fin 4) ℝ)
    - Phi v.2.2 (Matrix.adjugate (v.1 : Matrix (Fin 4) (Fin 4) ℝ)))

/-- The point `e = (I₄, I₄, 0)`. -/
def eVec : VS := (⟨1, Matrix.isSymm_one⟩, ⟨1, Matrix.isSymm_one⟩, 0)

/-! Theorem 1.1 of the excerpt: four parts, stated separately. -/

theorem reading_thm1_1_homogeneous_deg20 : IsHomogeneousOfDegree pFun 20 := sorry

theorem reading_thm1_1_polynomial : IsPolynomialFunction pFun := sorry

theorem reading_thm1_1_hyperbolic : IsHyperbolic pFun 20 eVec := sorry

theorem reading_thm1_1_p_at_e : pFun eVec = 1 := sorry

theorem reading_thm1_1_not_spectrahedral :
    ∀ N : ℕ, 1 ≤ N → ∀ L : VS →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
      (∀ x : VS, (L x).IsSymm) → HypCone pFun eVec ≠ {x : VS | (L x).PosSemidef} := sorry

theorem reading_thm1_1_not_spectrahedral_cone :
    ¬ IsSpectrahedral (HypCone pFun eVec) := sorry

/-! Corollary 1.2: the reduced polynomial `q`, extending `p / det X`, of degree 16. -/

theorem reading_cor1_2 :
    ∃ q : VS → ℝ, (∀ v : VS, (v.1 : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0 →
        q v = pFun v / (v.1 : Matrix (Fin 4) (Fin 4) ℝ).det) ∧
      IsHomogeneousOfDegree q 16 ∧ IsHyperbolic q 16 eVec ∧ q eVec = 1 ∧
      HypCone q eVec = HypCone pFun eVec ∧ ¬ IsSpectrahedral (HypCone q eVec) := sorry

/-! The abstract's sentence: a degree-16 polynomial in 23 real variables whose hyperbolicity
cone has no representation by a finite homogeneous real symmetric linear matrix inequality. -/

theorem reading_abstract :
    ∃ q : VS → ℝ, IsPolynomialFunctionIn 23 q ∧ IsHomogeneousOfDegree q 16 ∧
      ∃ e : VS, IsHyperbolic q 16 e ∧ ¬ IsSpectrahedral (HypCone q e) := sorry

/-! Comment block: choices and ambiguities.

* Coordinates. The 23-dimensional space is the real vector space `VS` = Sym^4 × Sym^4 × ℝ^3,
  where `Sym^4` is the submodule `SymM 4` of 4 × 4 real matrices. No coordinates are chosen;
  "polynomial in 23 real variables" is `IsPolynomialFunctionIn 23`, which asks for a linear
  isomorphism of `VS` with `Fin 23 → ℝ` and an `MvPolynomial` in 23 variables.
* Hyperbolicity. The paper's "every root of `t ↦ p(te - x)` is real" is rendered as: there
  is a real polynomial `U` in `t` with `U(t) = p(te - x)` for all real `t`, and every complex
  root of `U` has zero imaginary part. This includes multiplicity implicitly (complex roots of
  a nonzero polynomial over ℂ with real coefficients), and avoids Mathlib's splitting API.
  The polynomial `U` is unique because it is determined by its values on ℝ.
* Hyperbolicity cone. `HypCone p e` is `{x | all roots t of t ↦ p(te - x) satisfy 0 ≤ re t}`,
  i.e. `λ_j(x) ≥ 0` for all `j`. Complex roots are included in the `re`-test but do not occur
  for hyperbolic `p`, so this is faithful for the paper's `p`. For non-hyperbolic `p` the set
  would be a different object; the theorems only use it for hyperbolic `p`.
* Degree-`d` homogeneity is `p (c • x) = c ^ d * p x` for all real `c`. The `1 ≤ d` clause of
  `IsHyperbolic` is the paper's `d ≥ 1`.
* Spectrahedral. `IsSpectrahedral K` means `K = {x | L x ⪰ 0}` for a real linear map
  `L : V → Matrix (Fin N) (Fin N) ℝ` with symmetric values (the values lie in `Sym^N`), for some
  `N ≥ 1`. `Matrix.PosSemidef` includes Hermitian (symmetric over ℝ). The literal theorem
  quantifies over `L` with symmetric values, as the brief requires.
* `Phi`. The block formula is written with `match` on `Fin 4` indices: entry `(0,0)` is
  `tr(QT) = Σ_{k,l} Q_{kl} T_{lk}`, entry `(0, j+1)` is `-(rᵀQ)_j`, entry `(i+1, 0)` is
  `-(Qr)_i`, entry `(i+1, j+1)` is `a Q_{ij}`, where `a = M 0 0`, `r_i = M (i+1) 0`,
  `T_{ij} = M (i+1) (j+1)`. Since `Q` is symmetric, `tr(QT)` and the transposes agree with the
  paper. `Φ_y` is linear in its matrix argument, and it is evaluated on `adj X` (all of
  `Matrix (Fin 4) (Fin 4) ℝ`); `adj X` is symmetric when `X` is, so no symmetry issue arises.
* `b`. The paper's `b(z, y)` is written as `bForm` (not used in `pFun`, which uses only
  `Q`). The identity `b(z, y) = zᵀ Q(y) z` holds with the chosen `Q`; this is not stated as a
  theorem, since it is not a claim of the paper's theorems.
* Cyclic indices. `Fin 3` addition wraps, so `i + 1` is cyclic mod 3 as in the paper.
* `det` and division. `pFun` is an honest `Matrix.det`, no division. Corollary 1.2 states the
  extension property only where `det X ≠ 0`, so no division by zero occurs; the extension `q`
  itself is a total function, with its values at `det X = 0` existentially chosen.
* Corollary 1.2 "Λ₊(q, e) = K". Stated as `HypCone q eVec = HypCone pFun eVec`.
* Theorem 1.1 part "p(e) = 1" is `pFun eVec = 1`.
* The abstract's "finite homogeneous real symmetric LMI" is `IsSpectrahedral` (linear
  homogeneous, any finite `N ≥ 1`). "23 real variables" is `IsPolynomialFunctionIn 23`.
* No junk values: no `ℕ` subtraction, no division by zero in the theorems, no `sSup`/`sInf`,
  no logs or real powers of negatives. The only real power is `c ^ d` for a natural exponent.
-/

end ReaderC
end WrapC

