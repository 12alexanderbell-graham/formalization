import Mathlib

/-!
Blind reading A (run 2026-12-16T1227Z, target O, family 382: curve periods).

Source sentence (lean/docs/382.md, Scope, fourth paragraph):
"Let F be the field generated over ℚ̄ by iterated integrals along paths with algebraic endpoints on
smooth affine curves over ℚ̄. Every irrational real element of F has irrationality exponent two. For a
transcendental real x in F, including x = π, the minimum of |P(x)| over nonzero integer polynomials of
degree at most d ≥ 1 and coefficient height at most H is H^{-d+o(1)}. The least simultaneous error in
approximating qx, …, qx^d by integers with 1 ≤ q ≤ H is H^{-1/d+o(1)}. Lean also proves the subspace
theorem with coefficients in F at the infinite places and algebraic coefficients at the selected finite
places."
-/

open scoped Polynomial
open Filter Topology NumberField IsDedekindDomain

namespace ReaderCurveA

/-! ## ℚ̄ inside ℂ -/

/-- `ℚ̄`, the algebraic numbers inside `ℂ`: the relative algebraic closure of `ℚ` in `ℂ`.
Its carrier is `{z | IsAlgebraic ℚ z}` (`mem_algebraicClosure_iff`). -/
noncomputable abbrev Qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- Sanity check: the carrier of `Qbar` is `{z | IsAlgebraic ℚ z}`. -/
example (z : ℂ) : z ∈ Qbar ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- Sanity check: the `ℚ̄`-algebra structure on `ℂ` is the inclusion. -/
example (a : Qbar) : algebraMap Qbar ℂ a = (a : ℂ) := rfl

/-! ## Smooth affine curves over ℚ̄, their complex points, paths, iterated integrals -/

/-- A smooth affine curve over `ℚ̄`: (the coordinate ring of) a smooth `ℚ̄`-algebra (formally smooth and of
finite presentation, so of finite type: affine) whose module of Kähler differentials has rank one at every
prime (relative dimension one everywhere). No connectedness/irreducibility is imposed, so disconnected
curves, curves with several components and punctured curves (any affine open of a smooth curve) are
included. -/
structure SmoothAffineCurve where
  /-- the coordinate ring -/
  A : Type
  [instCommRing : CommRing A]
  [instAlgebra : Algebra Qbar A]
  [instSmooth : Algebra.Smooth Qbar A]
  relDimOne : ∀ P : PrimeSpectrum A, Module.rankAtStalk (Ω[A⁄Qbar]) P = 1

attribute [instance] SmoothAffineCurve.instCommRing SmoothAffineCurve.instAlgebra
  SmoothAffineCurve.instSmooth

/-- Complex points of the curve: `ℚ̄`-algebra homomorphisms from the coordinate ring to `ℂ`. -/
abbrev SmoothAffineCurve.Point (X : SmoothAffineCurve) : Type := X.A →ₐ[Qbar] ℂ

/-- A complex point is a `ℚ̄`-point ("algebraic point") when every regular function takes an algebraic
value at it, i.e. the homomorphism factors through `ℚ̄ ⊆ ℂ`. -/
def SmoothAffineCurve.IsAlgebraicPoint (X : SmoothAffineCurve) (φ : X.Point) : Prop :=
  ∀ a : X.A, φ a ∈ Qbar

/-- A (C¹) path on `X(ℂ)`, parametrized by `[0,1]` (values outside `[0,1]` are irrelevant): every regular
function is `C¹` along it on `[0,1]` (this includes continuity for the analytic topology, which is the
coarsest topology making all regular functions continuous). -/
structure SmoothAffineCurve.CPath (X : SmoothAffineCurve) where
  /-- the parametrization -/
  γ : ℝ → X.Point
  contDiff : ∀ a : X.A, ContDiffOn ℝ 1 (fun t => γ t a) (Set.Icc 0 1)

/-- Auxiliary recursion: for a word written in REVERSED order `ω_k :: … :: ω_1`, where the pair `(f, g)`
stands for the algebraic one-form `f dg`, the function
`s ↦ ∫_{0 ≤ t_1 ≤ … ≤ t_k ≤ s} γ^*ω_1(t_1) ⋯ γ^*ω_k(t_k)`; the empty word gives `1`. -/
noncomputable def iterRev (X : SmoothAffineCurve) (γ : ℝ → X.Point) :
    List (X.A × X.A) → ℝ → ℂ
  | [], _ => 1
  | (f, g) :: w, s =>
      ∫ t in (0 : ℝ)..s, iterRev X γ w t * (γ t f * deriv (fun u => γ u g) t)

/-- The iterated integral `∫_γ ω_1 ω_2 ⋯ ω_k = ∫_{0 ≤ t_1 ≤ ⋯ ≤ t_k ≤ 1} γ^*ω_1(t_1) ⋯ γ^*ω_k(t_k)`
(Chen's convention, `ω_1` integrated first), of the word `w = [ω_1, …, ω_k]`, `ω_i = f_i dg_i`. -/
noncomputable def iteratedIntegral (X : SmoothAffineCurve) (γ : ℝ → X.Point)
    (w : List (X.A × X.A)) : ℂ :=
  iterRev X γ w.reverse 1

/-- All iterated integrals of algebraic one-forms along paths with algebraic endpoints on smooth affine
curves over `ℚ̄`. -/
def curvePeriods : Set ℂ :=
  {z | ∃ (X : SmoothAffineCurve) (γ : X.CPath) (w : List (X.A × X.A)),
    X.IsAlgebraicPoint (γ.γ 0) ∧ X.IsAlgebraicPoint (γ.γ 1) ∧ z = iteratedIntegral X γ.γ w}

/-- `F`: the field generated over `ℚ̄` by the curve periods. -/
noncomputable def F : IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar curvePeriods

/-! ## Diophantine notions -/

/-- Irrationality exponent: the supremum (in `EReal`) of the real `μ` such that infinitely many rationals
`r` (in lowest terms, denominator `r.den ≥ 1`) satisfy `|x - r| < r.den ^ (-μ)`. -/
noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  sSup ((fun μ : ℝ => (μ : EReal)) ''
    {μ : ℝ | {r : ℚ | |x - (r : ℝ)| < ((r.den : ℝ)) ^ (-μ)}.Infinite})

/-- The minimum of `|P(x)|` over nonzero `P ∈ ℤ[X]` with `deg P ≤ d` and coefficient height
(max of the absolute values of the coefficients) at most `H`. For `H ≥ 1` the set is finite and
nonempty (`P = 1`), so `sInf` is an attained minimum. -/
noncomputable def polyMin (x : ℝ) (d H : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i, |P.coeff i| ≤ (H : ℤ)) ∧
    r = |Polynomial.aeval x P|}

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (y : ℝ) : ℝ := |y - (round y : ℝ)|

/-- The least simultaneous error: the minimum over integers `1 ≤ q ≤ H` of
`max_{1 ≤ j ≤ d} ‖q x^j‖` (`‖·‖` = distance to the nearest integer). For `H ≥ 1`, `d ≥ 1` this is an
attained minimum of a finite nonempty set, and the `⨆` over `Fin d` is a maximum. -/
noncomputable def simErr (x : ℝ) (d H : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ q ≤ H ∧
    r = ⨆ j : Fin d, distToInt ((q : ℝ) * x ^ (j.val + 1))}

/-! ## Places, absolute values and heights for the subspace theorems -/

instance instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.prop⟩

/-- Sup norm `max_i |x_i|` of an integer vector. -/
noncomputable def intSupNorm {n : ℕ} (x : Fin n → ℤ) : ℝ := ⨆ i, |(x i : ℝ)|

variable (K : Type) [Field K] [NumberField K]

/-- Local degree `[K_v : ℚ_p] = [ℚ_p(σ K) : ℚ_p]` of the finite place given by `σ : K → ℚ̄_p`. -/
noncomputable def finLocalDeg {p : ℕ} [Fact p.Prime] (σ : K →+* PadicAlgCl p) : ℕ :=
  Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range σ))

/-- `σ : K → ℚ̄_p` induces the finite place `v` (prime `v` of `𝓞 K`). -/
def Induces (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} [Fact p.Prime] (σ : K →+* PadicAlgCl p) : Prop :=
  ∀ x : 𝓞 K, ‖σ (x : K)‖ < 1 ↔ x ∈ v.asIdeal

/-- Normalized absolute value at an infinite place `w`, on `ℂ`: `|y|^{[K_w:ℝ]/[K:ℚ]}`. -/
noncomputable def infAbs (w : InfinitePlace K) (y : ℂ) : ℝ :=
  ‖y‖ ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ))

/-- Normalized absolute value at the finite place given by `σ : K → ℚ̄_p`, on `ℚ̄_p`:
`|y|_p^{[K_v:ℚ_p]/[K:ℚ]}` with `|p|_p = 1/p`. -/
noncomputable def finAbs {p : ℕ} [Fact p.Prime] (σ : K →+* PadicAlgCl p) (y : PadicAlgCl p) : ℝ :=
  ‖y‖ ^ ((finLocalDeg K σ : ℝ) / (Module.finrank ℚ K : ℝ))

/-- Absolute multiplicative (projective) Weil height of `x ∈ K^n`:
`H(x) = ∏_{all places w} max_i |x_i|_w` with `|·|_w` normalized by `[K_w:ℚ_w]/[K:ℚ]`
(at finite `v`: `|x|_v^{[K:ℚ]} = N(v)^{-ord_v x}`). -/
noncomputable def height {n : ℕ} (x : Fin n → K) : ℝ :=
  ((∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ (w.mult : ℝ)) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, NumberField.HeightOneSpectrum.adicAbv K v (x i)) ^
    ((1 : ℝ) / (Module.finrank ℚ K : ℝ))

/-! ## The claims -/

/-- Claim 1: every irrational real element of `F` has irrationality exponent two. -/
theorem reading_irrationality_exponent (x : ℝ) (hxF : (x : ℂ) ∈ F) (hx : Irrational x) :
    irrationalityExponent x = 2 := sorry

/-- Claim 2: polynomial approximation, `min |P(x)| = H^{-d+o(1)}` as `H → ∞`. -/
theorem reading_polynomial_approximation (x : ℝ) (hxF : (x : ℂ) ∈ F) (hx : Transcendental ℚ x)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (H : ℝ) ^ (-(d : ℝ) - ε) ≤ polyMin x d H ∧ polyMin x d H ≤ (H : ℝ) ^ (-(d : ℝ) + ε) := sorry

/-- Claim 3: simultaneous approximation, least error `= H^{-1/d+o(1)}` as `H → ∞`. -/
theorem reading_simultaneous_approximation (x : ℝ) (hxF : (x : ℂ) ∈ F) (hx : Transcendental ℚ x)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (H : ℝ) ^ (-1 / (d : ℝ) - ε) ≤ simErr x d H ∧ simErr x d H ≤ (H : ℝ) ^ (-1 / (d : ℝ) + ε) :=
  sorry

/-- Claim 4: Schmidt–Schlickewei subspace theorem for integer vectors, with linearly independent forms
with coefficients in `F` at `∞` and with algebraic coefficients in `ℚ̄_p` at each selected prime `p ∈ S`. -/
theorem reading_subspace_integer (n : ℕ) (hn : 2 ≤ n) (S : Finset Nat.Primes)
    (Linf : Fin n → Fin n → ℂ) (hLinfF : ∀ i j, Linf i j ∈ F)
    (hLinf : LinearIndependent ℂ Linf)
    (Lp : (p : Nat.Primes) → Fin n → Fin n → PadicAlgCl p)
    (hLpAlg : ∀ p ∈ S, ∀ i j, IsAlgebraic ℚ (Lp p i j))
    (hLp : ∀ p ∈ S, LinearIndependent (PadicAlgCl p) (Lp p))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i, ‖∑ j, Linf i j * (x j : ℂ)‖) *
            (∏ p ∈ S, ∏ i, ‖∑ j, Lp p i j * (x j : PadicAlgCl p)‖) ≤ intSupNorm x ^ (-ε) →
          ∃ W ∈ T, (fun i => (x i : ℚ)) ∈ W := sorry

/-- Claim 5: subspace theorem for projective points over a number field `K` (Evertse–Schlickewei
projective form), `S` = all infinite places plus finitely many selected finite places; coefficients in
`F` at the infinite places, algebraic coefficients in `ℚ̄_p` at the selected finite places. -/
theorem reading_subspace_projective (n : ℕ) (hn : 2 ≤ n)
    (σinf : InfinitePlace K → (K →+* ℂ)) (hσinf : ∀ w, InfinitePlace.mk (σinf w) = w)
    (Linf : InfinitePlace K → Fin n → Fin n → ℂ) (hLinfF : ∀ w i j, Linf w i j ∈ F)
    (hLinf : ∀ w, LinearIndependent ℂ (Linf w))
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : HeightOneSpectrum (𝓞 K) → Nat.Primes)
    (σ : (v : HeightOneSpectrum (𝓞 K)) → K →+* PadicAlgCl (p v))
    (hσ : ∀ v ∈ S, Induces K v (σ v))
    (Lf : (v : HeightOneSpectrum (𝓞 K)) → Fin n → Fin n → PadicAlgCl (p v))
    (hLfAlg : ∀ v ∈ S, ∀ i j, IsAlgebraic ℚ (Lf v i j))
    (hLf : ∀ v ∈ S, LinearIndependent (PadicAlgCl (p v)) (Lf v))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        (∏ w : InfinitePlace K, ∏ i,
            infAbs K w (∑ j, Linf w i j * σinf w (x j)) / ⨆ k, infAbs K w (σinf w (x k))) *
          (∏ v ∈ S, ∏ i,
            finAbs K (σ v) (∑ j, Lf v i j * σ v (x j)) / ⨆ k, finAbs K (σ v) (σ v (x k)))
          ≤ height K x ^ (-(n : ℝ) - ε) →
          ∃ W ∈ T, x ∈ W := sorry

end ReaderCurveA

/-
## Ambiguities, choices, and why none of them makes a claim easier than the source means

1. ℚ̄. `algebraicClosure ℚ ℂ` (an `IntermediateField ℚ ℂ`); its carrier is `{z | IsAlgebraic ℚ z}` by
   `mem_algebraicClosure_iff` (algebraic ⇔ integral over a field), checked by an `example` above. `ℂ` is a
   `ℚ̄`-algebra by the inclusion (checked by `rfl`).

2. Smooth affine curve over ℚ̄. Algebraic definition: a `ℚ̄`-algebra `A : Type` with `Algebra.Smooth`
   (formally smooth + finitely presented, hence of finite type: affine of finite type) and
   `Module.rankAtStalk Ω[A⁄ℚ̄] P = 1` at every prime `P` (relative dimension one; for smooth `A`, `Ω` is
   finite projective and its rank at `P` is the dimension of the component through `P`). This is exactly
   the class of smooth affine ℚ̄-schemes of pure dimension one; no connectedness is imposed, so
   disconnected curves, several components, punctured curves (`Spec` of a localization `B[1/f]` is again
   finitely presented and smooth of relative dimension one) are included. The zero ring (empty curve)
   is allowed vacuously and contributes no paths. Restricting `A` to universe `Type` loses nothing
   (every finitely presented algebra is isomorphic to a quotient of `MvPolynomial (Fin m) ℚ̄`).
   Complex points: `A →ₐ[ℚ̄] ℂ`. Algebraic endpoints: points with all values in ℚ̄, i.e. ℚ̄-points.

3. Paths. `γ : ℝ → X(ℂ)` with every regular function `t ↦ γ t a` being `C¹` on `[0,1]`
   (`ContDiffOn ℝ 1 … (Icc 0 1)`); this contains continuity in the analytic topology (the coarsest one
   making regular functions continuous, which for a finitely generated algebra is the topology of an
   embedding in ℂ^m). Choice of regularity does not change F: all algebraic 1-forms on a curve are
   holomorphic, hence closed, and ω_i ∧ ω_{i+1} = 0 (no (2,0)-forms on a curve), so iterated integrals are
   homotopy invariant relative to endpoints (Chen); every continuous / piecewise C¹ path with algebraic
   endpoints is homotopic rel endpoints to a C¹ one (corners can be removed by a reparametrization with
   zero speed at the break points, and iterated integrals are reparametrization invariant). So C¹ gives
   the same set of values as continuous, piecewise C¹ or smooth paths.
   `deriv` is used inside `∫ t in 0..s`; only the values on the open interval matter (a.e.), where
   `deriv` is the true derivative, and it is bounded there, so the integrals are genuine (no junk).

4. Forms and iterated integrals. A form is a pair `(f, g)` of regular functions meaning `f dg`. Every
   Kähler differential is a finite sum of such, and iterated integrals are multilinear in the letters, so
   the field generated by iterated integrals of words of general algebraic 1-forms equals the field
   generated by words of `f dg`'s: F is neither larger nor smaller. Convention (Chen):
   `∫_γ ω_1⋯ω_k = ∫_{0≤t_1≤⋯≤t_k≤1} γ*ω_1(t_1)⋯γ*ω_k(t_k)`, empty word = 1. The opposite convention gives
   the same set up to sign (reverse the path: ∫_{γ⁻¹} ω_k⋯ω_1 = (-1)^k ∫_γ ω_1⋯ω_k, and γ⁻¹ also has
   algebraic endpoints), hence the same F. "The field generated over ℚ̄" = `IntermediateField.adjoin ℚ̄`.
   Words of length 1 give ordinary periods: e.g. on ℂ^× = Spec ℚ̄[z,1/z], the C¹ loop t ↦ e^{2πit} based
   at the algebraic point 1 (a path with algebraic endpoints) gives ∫ z⁻¹ dz = 2πi, and π = 2πi/(2i) ∈ F
   since i ∈ ℚ̄; so π ∈ F, as the source's "including x = π" requires.

5. Irrationality exponent. `sSup` in `EReal` of the real `μ` such that infinitely many rationals `r` (in
   lowest terms: `r : ℚ`, denominator `r.den`) satisfy `|x - r| < r.den^{-μ}`. Coprime vs. arbitrary pairs
   `(p,q)`, `q ≥ 1`: for irrational x the infiniteness of the solution set is the same for every μ (for
   μ > 0 infinitely many non-reduced solutions give infinitely many distinct reduced ones, since a fixed
   fraction p/q has |x - p/q| > 0 and only finitely many multiples (kp,kq) satisfy it; for μ ≤ 0 both
   sets are infinite), so the supremum is the same. Junk: the set is nonempty (contains every μ ≤ 2 by
   Dirichlet); if it is unbounded the `sSup` is `⊤ ≠ 2`, so the claim cannot hold vacuously. `<` vs `≤`
   in the defining inequality does not change the supremum.

6. Polynomial approximation. Coefficient height = max |coeff| (encoded as `∀ i, |P.coeff i| ≤ H`),
   degree ≤ d as `natDegree ≤ d`, P ≠ 0. For H ≥ 1 the set of P is finite and nonempty (P = 1), so the
   `sInf` is an attained minimum; H = 0 (empty set, junk `sInf ∅ = 0`) is excluded by "eventually".
   `H^{-d+o(1)}` (H → ∞) is read as: for every ε > 0, for all large H, `H^{-d-ε} ≤ m(H) ≤ H^{-d+ε}`.
   This is equivalent to `m(H) = H^{-d+δ(H)}` with `δ(H) → 0` (for transcendental x, m(H) > 0, so
   δ(H) = d + log m(H)/log H is defined for H ≥ 2). H natural vs real: m depends only on ⌊H⌋ and
   ⌊H⌋^{c} / H^{c} → 1, absorbed by the o(1); so the natural-number form is equivalent.
   "Transcendental real x" = `Transcendental ℚ x` (same as over ℤ).

7. Simultaneous approximation. Least simultaneous error = `min_{1≤q≤H} max_{1≤j≤d} ‖q x^j‖`, with
   `‖y‖ = |y - round y|` the distance to the nearest integer (= `min_p |q x^j - p|`, so it is the same as
   minimizing over q and integer p_1,…,p_d of max_j |q x^j − p_j|). For H ≥ 1, d ≥ 1 the set is finite and
   nonempty and the `⨆` over `Fin d` is a max. o(1) as in 6.

8. Subspace theorem, integer form (Schmidt 1972, p-adic version Schlickewei 1977): n ≥ 2 variables; at ∞,
   n linearly independent linear forms with coefficients in F ⊆ ℂ (the source replaces "algebraic" by
   F at the infinite place); for each prime p of a finite set S ("the selected finitely many primes"), n
   linearly independent linear forms with coefficients in ℚ̄_p = `PadicAlgCl p` that are algebraic over ℚ
   (an element of ℂ_p algebraic over ℚ already lies in ℚ̄_p, so ℂ_p would give the same statement). The
   norm on `PadicAlgCl p` is the (spectral) extension of the p-adic norm, |p| = 1/p. For ε > 0 the nonzero
   integer solutions of `∏_i |L_{∞,i}(x)| · ∏_{p∈S} ∏_i |L_{p,i}(x)|_p ≤ ‖x‖^{-ε}`, ‖x‖ = max |x_i|, lie in
   finitely many proper ℚ-subspaces of ℚ^n. Choices: (a) `x ≠ 0` instead of primitive x: if x = m·y, y
   primitive, then LHS(x) ≥ LHS(y) (the factor is the prime-to-S part of |m|, ≥ 1, to the n-th power) and
   ‖x‖^{-ε} ≤ ‖y‖^{-ε}, so x a solution ⇒ y a solution, and x, y span the same line: equivalent.
   (b) `≤` rather than `<`: `≤ ‖x‖^{-ε}` implies `< ‖x‖^{-ε/2}` for ‖x‖ ≥ 2 and there are finitely many x
   with ‖x‖ = 1, so the two forms are equivalent; `≤` is the formally stronger one.
   (c) n ≥ 2: needed for the statement to make sense; for n = 1 the only proper subspace is {0} and the
   statement would say "no nonzero solutions", which is false already for algebraic coefficients (take
   L_∞ = c x with |c| tiny and S = ∅: x = 1 is a solution). Standard statements assume n ≥ 2.
   (d) The forms at p ∉ S are irrelevant data (dependent function on all primes, constrained only on S).

9. Subspace theorem, projective form over a number field K (Evertse / Evertse–Schlickewei form;
   Schlickewei's number field generalization of Schmidt). S = all infinite places of K together with a
   finite set of selected finite places (primes v of 𝓞 K). Allowing S without all infinite places is
   implied (add the coordinate forms x_1,…,x_n at missing places: each factor |x_i|_w/‖x‖_w ≤ 1).
   Infinite place w: an embedding σ_w : K → ℂ inducing w (any of the two for complex w, chosen freely, so
   no dependence on Mathlib's `w.embedding`), n linearly independent forms with coefficients in F.
   Normalized |y|_w = |y|^{[K_w:ℝ]/[K:ℚ]} (`w.mult` = 1 or 2). Finite selected place v: a prime p and an
   embedding σ_v : K → ℚ̄_p inducing v (`‖σ_v x‖ < 1 ↔ x ∈ v` on 𝓞 K; such σ_v exists for the p below v),
   n linearly independent forms with coefficients in ℚ̄_p algebraic over ℚ, normalized
   |y|_v = ‖y‖_p^{[K_v:ℚ_p]/[K:ℚ]}, with `[K_v:ℚ_p] = [ℚ_p(σ_v K):ℚ_p]` (finrank of `adjoin ℚ_p (range σ_v)`;
   ℚ_p(σ_v K) is the completion K_v). On K this agrees with Mathlib's `adicAbv K v` (= N(v)^{-ord_v}) to the
   power 1/[K:ℚ]. Height: absolute multiplicative Weil height
   `H(x) = (∏_w max_i |x_i|_w^{m_w} · ∏ᶠ_v max_i N(v)^{-ord_v x_i})^{1/[K:ℚ]}` (finprod over all primes;
   finite support for x ≠ 0). Inequality (scale-invariant at each place, and H scale-invariant by the
   product formula, so it is a condition on the projective point):
   `∏_{v∈S} ∏_{i=1}^n |L_{v,i}(x)|_v / ‖x‖_v ≤ H(x)^{-n-ε}`, ‖x‖_v = max_k |x_k|_v; conclusion: the nonzero
   solutions x ∈ K^n lie in finitely many proper K-subspaces of K^n (= proper projective subspaces of
   P^{n-1}(K)). For K = ℚ, x primitive, this reduces to 8 (‖x‖_p = 1, ‖x‖_∞ = H(x)), which confirms the
   exponent −n−ε. `≤` vs `<` and n ≥ 2: as in 8 (Northcott: finitely many points of height ≤ 2 in
   P^{n-1}(K)). The source says "projective points over a number field" (table row), so this projective
   form is the one named.
   The selected finite places are a `Finset` of primes of 𝓞 K, so a place cannot be selected twice.

10. Things the source leaves open: whether "subspace theorem" means the exact form above or a variant
   with heights of the linear forms / effective counts (I took the standard qualitative finiteness
   statement); which completion of ℚ̄ at p (ℚ̄_p vs ℂ_p — equivalent for algebraic coefficients); whether
   "iterated integrals" include the iterated integrals of length ≥ 2 regularized at punctures (not: paths
   are inside the curve with algebraic endpoints, so no regularization); the source does not name which
   absolute value normalization or height it uses — any standard normalization gives an equivalent
   statement after rescaling ε (the normalization here is the usual absolute one).
   No choice above enlarges the hypothesis set in a way that could make a claim vacuous: all definitions
   are total and the junk values (`sInf ∅`, `sSup` unbounded, `finprod` of infinite support) are never
   reached for the relevant inputs (H ≥ 1, irrational x, x ≠ 0).
-/
