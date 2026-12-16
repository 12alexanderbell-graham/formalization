import Mathlib

/-!
Blind reading C (Haiku) of the scope paragraph "Let F be the field generated over Qbar by
iterated integrals along paths with algebraic endpoints on smooth affine curves over Qbar ...".
Only `sorry` appears in the five claim theorems. Every notion is a definition.
-/

open Filter Set

open Classical

noncomputable section

namespace ReaderCurveC

/-- The `p`-adic absolute value needs the primality fact for each selected prime. -/
instance instFactPrime (p : {p : ℕ // p.Prime}) : Fact p.1.Prime := ⟨p.2⟩

/-! ## Algebraic numbers inside ℂ -/

/-- The algebraic numbers in ℂ: the set of complex numbers algebraic over ℚ. This is the same
set as the image of `algebraicClosure ℚ ℂ`, i.e. the relative algebraic closure of ℚ in ℂ. -/
def Qbar : Set ℂ := {z | IsAlgebraic ℚ z}

/-! ## Smooth affine curves over Qbar (as subsets of ℂⁿ) -/

/-- A polynomial with complex coefficients has algebraic (Qbar) coefficients. -/
def IsQbarPoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ m, f.coeff m ∈ Qbar

/-- A smooth affine curve over Qbar, given by finitely many equations with Qbar coefficients
whose Jacobian (Jacobian criterion) has rank `n - 1` at every point of the zero set.
Disconnected curves, several components and punctures are all allowed. -/
structure SmoothAffineCurve where
  n : ℕ
  eqs : List (MvPolynomial (Fin n) ℂ)
  eqs_qbar : ∀ f ∈ eqs, IsQbarPoly f
  jacobian_rank : ∀ p : Fin n → ℂ, (∀ f ∈ eqs, MvPolynomial.eval p f = 0) →
    (Matrix.of fun (i : Fin eqs.length) (j : Fin n) =>
      MvPolynomial.eval p (MvPolynomial.pderiv j (eqs.get i))).rank = n - 1

namespace SmoothAffineCurve

/-- The ℂ-points of the curve. -/
def points (C : SmoothAffineCurve) : Set (Fin C.n → ℂ) :=
  {p | ∀ f ∈ C.eqs, MvPolynomial.eval p f = 0}

end SmoothAffineCurve

/-- A path on the curve `C` with parameter interval [0,1]: continuous, and piecewise C¹ in the
sense that there is a finite set of break points `S` such that every closed subinterval of
[0,1] containing no break point in its interior is mapped C¹. Its image lies in `C`. -/
def IsAdmissiblePath (C : SmoothAffineCurve) (γ : ℝ → Fin C.n → ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C.points) ∧
  ∃ S : Finset ℝ, ∀ a b : ℝ, a < b → Icc a b ⊆ Icc (0 : ℝ) 1 → (∀ c ∈ S, c ∉ Ioo a b) →
    ContDiffOn ℝ 1 γ (Icc a b)

/-! ## Iterated integrals along paths -/

/-- An algebraic one-form on the curve, written as a finite sum `∑ f_k dg_k` of pairs `(f_k, g_k)`
of polynomials with Qbar coefficients (regular functions on the affine curve). -/
abbrev Form (n : ℕ) := List (MvPolynomial (Fin n) ℂ × MvPolynomial (Fin n) ℂ)

/-- All coefficients of all `f_k`, `g_k` are algebraic. -/
def IsAlgForm {n : ℕ} (ω : Form n) : Prop :=
  ∀ fg ∈ ω, IsQbarPoly fg.1 ∧ IsQbarPoly fg.2

/-- Pullback of `f dg` along `γ`: `f(γ t) * d/dt (g(γ t))`, with `d/dt g(γ t) = ∑_j ∂_j g(γ t) γ_j'(t)`. -/
def pullPair {n : ℕ} (f g : MvPolynomial (Fin n) ℂ) (γ : ℝ → Fin n → ℂ) (t : ℝ) : ℂ :=
  MvPolynomial.eval (γ t) f *
    ∑ j : Fin n, MvPolynomial.eval (γ t) (MvPolynomial.pderiv j g) * deriv (fun s => γ s j) t

/-- Pullback of a finite-sum one-form. -/
def pullForm {n : ℕ} (ω : Form n) (γ : ℝ → Fin n → ℂ) (t : ℝ) : ℂ :=
  (ω.map (fun fg => pullPair fg.1 fg.2 γ t)).sum

/-- Nested integrals. `iterAux [φ_r, ..., φ_1] t` is the iterated integral over
`0 < t_1 < ... < t_r < t` of `φ_1(t_1) ... φ_r(t_r)`, with `φ_r` the outermost (latest) letter.
The empty list gives the value 1. -/
def iterAux : List (ℝ → ℂ) → ℝ → ℂ
  | [], _ => 1
  | φ :: w, t => ∫ s in (0 : ℝ)..t, iterAux w s * φ s

/-- Iterated integral of a word `ω_1 ... ω_r` (Chen convention: `ω_1` is the earliest letter,
the empty word gives 1) along `γ` on [0,1]. -/
def iteratedIntegral {n : ℕ} (γ : ℝ → Fin n → ℂ) (word : List (Form n)) : ℂ :=
  iterAux ((word.map (fun ω => pullForm ω γ)).reverse) 1

/-- The iterated integrals with algebraic endpoints on smooth affine curves over Qbar. -/
def curveIteratedIntegrals : Set ℂ :=
  {z | ∃ (C : SmoothAffineCurve) (γ : ℝ → Fin C.n → ℂ) (word : List (Form C.n)),
    IsAdmissiblePath C γ ∧
    (∀ i : Fin C.n, γ 0 i ∈ Qbar ∧ γ 1 i ∈ Qbar) ∧
    (∀ ω ∈ word, IsAlgForm ω) ∧
    z = iteratedIntegral γ word}

/-- The field generated over Qbar by these iterated integrals: the smallest subfield of ℂ
containing Qbar and all of them. -/
def fieldF : Subfield ℂ :=
  Subfield.closure (Qbar ∪ curveIteratedIntegrals)

/-! ## Irrationality exponent -/

/-- Coprime pairs `(p, q)` with `q ≥ 1` and `|x - p/q| < q^(-μ)`. -/
def goodApprox (x μ : ℝ) : Set (ℤ × ℕ) :=
  {pq | 0 < pq.2 ∧ Int.gcd pq.1 (pq.2 : ℤ) = 1 ∧
    |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-μ)}

/-- Irrationality exponent: the supremum, in `EReal` (so no junk value: it is `⊤` if
unbounded), of the exponents `μ` for which there are infinitely many coprime good
approximations. -/
noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  sSup {e : EReal | ∃ μ : ℝ, e = (μ : EReal) ∧ (goodApprox x μ).Infinite}

/-! ## Polynomial approximation -/

/-- Minimum of `|P(x)|` over nonzero integer polynomials of degree at most `d` and coefficient
height at most `H` (real `H`). The set is finite and nonempty for `H ≥ 1` (take `P = 1`),
so `sInf` is the minimum there. -/
noncomputable def polyMinVal (x : ℝ) (d : ℕ) (H : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ d ∧
    (∀ i, |(P.coeff i : ℝ)| ≤ H) ∧ v = |Polynomial.aeval x P|}

/-! ## Simultaneous approximation -/

/-- Simultaneous error of `q` for `x`: maximum over `j = 1..d` of the distance from `q x^j`
to the nearest integer. -/
noncomputable def simErr (x : ℝ) (d q : ℕ) : ℝ :=
  ⨆ j : Fin d, |(q : ℝ) * x ^ ((j : ℕ) + 1) - (round ((q : ℝ) * x ^ ((j : ℕ) + 1)) : ℝ)|

/-- Least simultaneous error over integers `1 ≤ q ≤ H`. -/
noncomputable def leastSimErr (x : ℝ) (d : ℕ) (H : ℝ) : ℝ :=
  sInf ((fun q : ℕ => simErr x d q) '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H})

/-! ## p-adic and number field absolute values -/

/-- The p-adic absolute value on `PadicAlgCl p` (the spectral norm extending the p-adic norm). -/
noncomputable def padicAbs (p : {p : ℕ // p.Prime}) (y : PadicAlgCl p.1) : ℝ :=
  ‖y‖

/-- Normalized absolute value at a finite place `v` of a number field `K`:
`|x|_v = N(v)^{ord_v x}` with `N(v)` the absolute norm, `|0|_v = 0`. -/
noncomputable def finAbs (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (y : K) : ℝ :=
  if y = 0 then 0 else ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (WithZero.log (v.valuation K y))

/-- Local degree of the place of `ι` over `ℚ_p`: the number of embeddings `K → PadicAlgCl p`
inducing the same absolute value. -/
noncomputable def localDeg (K : Type) [Field K] [NumberField K] (p : {p : ℕ // p.Prime})
    (ι : K →+* PadicAlgCl p.1) : ℕ :=
  Set.ncard {τ : K →+* PadicAlgCl p.1 | ∀ x : K, padicAbs p (τ x) = padicAbs p (ι x)}

/-- A selected finite place of `K`: a height-one prime `v`, a prime `p` below it, and an
embedding `ι : K → PadicAlgCl p` inducing `v`, i.e. the normalized absolute value of `v` is the
p-adic one raised to the local degree. -/
structure SelectedFinitePlace (K : Type) [Field K] [NumberField K] where
  v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)
  p : {p : ℕ // p.Prime}
  ι : K →+* PadicAlgCl p.1
  link : ∀ x : K, finAbs K v x = padicAbs p (ι x) ^ localDeg K p ι

/-- Relative height of `x ∈ K^n` (a point of projective space): product over all infinite places
(normalized by `mult`) and all finite places of the maximum of the normalized absolute values
of the coordinates. `finprod` is finite because only finitely many factors differ from 1. -/
noncomputable def heightRel (K : Type) [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) : ℝ :=
  (∏ᶠ w : NumberField.InfinitePlace K, ⨆ j : Fin n, ‖w.embedding (x j)‖ ^ w.mult) *
    ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ⨆ j : Fin n, finAbs K v (x j)

/-! ## Claims -/

/-- Claim 1. Every irrational real element of F has irrationality exponent two. -/
theorem reading_irrationality_exponent :
    ∀ x : ℝ, Irrational x → (x : ℂ) ∈ fieldF → irrationalityExponent x = (2 : EReal) := by
  sorry

/-- Claim 2. For a transcendental real x in F and every d ≥ 1, the minimum of |P(x)| is
H^(-d+o(1)) as H → ∞ (two-sided with every ε > 0, for all large H). -/
theorem reading_polynomial_approximation :
    ∀ x : ℝ, Transcendental ℚ x → (x : ℂ) ∈ fieldF →
    ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℝ in atTop,
      H ^ (-(d : ℝ) - ε) ≤ polyMinVal x d H ∧ polyMinVal x d H ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

/-- Claim 3. For a transcendental real x in F and every d ≥ 1, the least simultaneous error
over 1 ≤ q ≤ H is H^(-1/d+o(1)) as H → ∞. -/
theorem reading_simultaneous_approximation :
    ∀ x : ℝ, Transcendental ℚ x → (x : ℂ) ∈ fieldF →
    ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℝ in atTop,
      H ^ (-(1 / (d : ℝ)) - ε) ≤ leastSimErr x d H ∧
        leastSimErr x d H ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

/-- Claim 4. Subspace theorem for integer vectors (Schmidt, n ≥ 2). Archimedean forms have
coefficients in F and are linearly independent (det ≠ 0); the forms at the chosen finite primes
have algebraic coefficients in PadicAlgCl p (normalized by the p-adic norm). For every ε > 0 the
nonzero integer solutions of the product inequality lie in finitely many proper ℚ-subspaces. -/
theorem reading_subspace_integer :
    ∀ n : ℕ, 2 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ i j, A i j ∈ fieldF) → A.det ≠ 0 →
    ∀ T : Finset {p : ℕ // p.Prime},
    ∀ B : (p : {p : ℕ // p.Prime}) → Matrix (Fin n) (Fin n) (PadicAlgCl p.1),
    (∀ p ∈ T, (B p).det ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (B p i j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ V : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ V, W ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i, ‖∑ j, A i j * (x j : ℂ)‖) *
            (∏ p ∈ T, ∏ i, padicAbs p (∑ j, B p i j * (x j : PadicAlgCl p.1)))
          < (‖fun j => (x j : ℝ)‖) ^ (-ε) →
        ∃ W ∈ V, (fun j => (x j : ℚ)) ∈ W := by
  sorry

/-- Claim 5. Subspace theorem for projective points over a number field K (Evertse–Schlickewei
form: product over all places in S of ∏_i |L_{iv}(x)|_v / ‖x‖_v below H(x)^(-n-ε), with
S = all infinite places plus the selected finite places). Infinite forms have coefficients in F,
finite forms have algebraic coefficients. The solutions lie in finitely many proper K-subspaces. -/
theorem reading_subspace_projective :
    ∀ (K : Type) [Field K] [NumberField K], ∀ n : ℕ, 2 ≤ n →
    ∀ Bw : NumberField.InfinitePlace K → Matrix (Fin n) (Fin n) ℂ,
    (∀ w, (∀ i j, Bw w i j ∈ fieldF) ∧ (Bw w).det ≠ 0) →
    ∀ S : Finset (SelectedFinitePlace K),
    ∀ Bs : (s : SelectedFinitePlace K) → Matrix (Fin n) (Fin n) (PadicAlgCl s.p.1),
    (∀ s ∈ S, (Bs s).det ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (Bs s i j)) →
    ∀ ε : ℝ, 0 < ε →
    ∃ V : Finset (Submodule K (Fin n → K)), (∀ W ∈ V, W ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        (∏ w : NumberField.InfinitePlace K, ∏ i : Fin n,
            (‖∑ j, Bw w i j * w.embedding (x j)‖ ^ w.mult) /
              (⨆ j : Fin n, ‖w.embedding (x j)‖ ^ w.mult)) *
          (∏ s ∈ S, ∏ i : Fin n,
            (padicAbs s.p (∑ j, Bs s i j * s.ι (x j)) ^ localDeg K s.p s.ι) /
              (⨆ j : Fin n, finAbs K s.v (x j)))
        < (heightRel K x) ^ (-(n : ℝ) - ε) →
        ∃ W ∈ V, x ∈ W := by
  sorry

end ReaderCurveC

end
