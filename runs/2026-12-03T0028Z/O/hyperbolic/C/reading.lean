import Mathlib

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
