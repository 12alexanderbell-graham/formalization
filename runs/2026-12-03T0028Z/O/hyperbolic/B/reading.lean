import Mathlib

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
