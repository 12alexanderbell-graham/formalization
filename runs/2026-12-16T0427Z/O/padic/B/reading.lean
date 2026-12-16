import Mathlib

namespace ReaderPadicB

open scoped NumberField

section Defs

variable (p : ℕ) [Fact p.Prime]

/-- The logarithmic series `log(1+z) = ∑_{n≥0} (-1)^n z^(n+1)/(n+1)`, summed in `ℂ_[p]`
(it converges exactly for `‖z‖ < 1`; elsewhere `tsum` gives a junk value that is never used). -/
noncomputable def logSeries (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, (-1 : ℂ_[p]) ^ n * z ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])

open Classical in
/-- The normalized `p`-adic logarithm `ℂ_[p]ˣ → ℂ_[p]`.  For `x ≠ 0` choose `n ≥ 1` and `m : ℤ` with
`‖x^n * p^(-m) - 1‖ < 1` (they exist: write `x = p^q * u` with `q ∈ ℚ`, `u` a unit; a power of the
residue class of `u` is 1 since the residue field is `𝔽̄_p`), and put
`log_p x = (1/n) * logSeries (x^n * p^(-m) - 1)`.  For `x = 0` (and only there, the `dite` fails) the value is `0`. -/
noncomputable def logp (x : ℂ_[p]) : ℂ_[p] :=
  if h : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ (-m) - 1‖ < 1 then
    (1 / (h.choose : ℂ_[p])) *
      logSeries p (x ^ h.choose * (p : ℂ_[p]) ^ (-h.choose_spec.2.choose) - 1)
  else 0

end Defs

/-- `ℚ̄` : the abstract algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-! ### Claim 1 -/

theorem reading_logs_indep (p : ℕ) [Fact p.Prime] (ι : Qbar →+* ℂ_[p]) (s : ℕ)
    (α : Fin s → Qbar) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => logp p (ι (α i)))) :
    AlgebraicIndependent ι.fieldRange (fun i => logp p (ι (α i))) := sorry

/-! ### Claim 2 -/

theorem reading_prime_logs (p : ℕ) [Fact p.Prime] (ι : Qbar →+* ℂ_[p]) :
    AlgebraicIndependent ι.fieldRange
      (fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => logp p (ι (ℓ.1 : Qbar))) := sorry

/-! ### Claim 3 -/

theorem reading_log_relations (p : ℕ) [Fact p.Prime] (ι : Qbar →+* ℂ_[p]) (s : ℕ)
    (α : Fin s → Qbar) (hα : ∀ i, α i ≠ 0) :
    RingHom.ker (MvPolynomial.aeval (R := ι.fieldRange) (fun i => logp p (ι (α i)))) =
      Ideal.span {P : MvPolynomial (Fin s) ι.fieldRange |
        ∃ c : Fin s → ℚ, ∑ i, c i • logp p (ι (α i)) = 0 ∧
          P = ∑ i, MvPolynomial.C (algebraMap ℚ ι.fieldRange (c i)) * MvPolynomial.X i} := sorry

/-! ### Claims 4, 5: number-field setup -/

section NF

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]

/-- `(ε j)` is a system of fundamental units: every unit is a root of unity times a unique
integral monomial in the `ε j`. -/
def IsFundamentalSystem {r : ℕ} (ε : Fin r → (𝓞 F)ˣ) : Prop :=
  ∀ u : (𝓞 F)ˣ, ∃! n : Fin r → ℤ, ∃ ζ ∈ NumberField.Units.torsion F, u = ζ * ∏ j, ε j ^ n j

/-- the embedding `σ : F → ℂ_p` induces the finite place `v` of `F`:
`v` is the contraction of the maximal ideal of `ℂ_p`. -/
def Induces (σ : F →+* ℂ_[p]) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ ‖σ (x : F)‖ < 1

/-- `p`-units of `F`: the units of `𝓞_F[1/p]`, i.e. the `u ∈ Fˣ` with `v u = 1` at every finite
place `v` not above `p`. -/
def IsPUnit (u : Fˣ) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal →
    v.valuation F (u : F) = 1

/-- the places of `F` above `p`. -/
abbrev SpPlaces : Type :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

open Classical in
/-- `log_p N_{F_v/ℚ_p}(u) = ∑_{σ : F → ℂ_p inducing v} log_p σ(u)`, as an element of `ℂ_p`. -/
noncomputable def localNormLog (u : Fˣ) (v : SpPlaces p F) : ℂ_[p] :=
  ∑ σ ∈ Finset.univ.filter (fun σ : F →+* ℂ_[p] => Induces p F σ v.1), logp p (σ (u : F))

end NF

/-! ### Claim 4 -/

theorem reading_leopoldt (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (ε : Fin (NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F - 1)
      → (𝓞 F)ˣ)
    (hε : IsFundamentalSystem F ε) :
    (∀ c : Fin (NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F - 1) → ℚ_[p],
      (∀ σ : F →+* ℂ_[p], ∑ j, algebraMap ℚ_[p] ℂ_[p] (c j) * logp p (σ ((ε j : 𝓞 F) : F)) = 0) → c = 0) ∧
    (Matrix.of (fun (σ : F →+* ℂ_[p]) j => logp p (σ ((ε j : 𝓞 F) : F)))).rank =
      NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F - 1 := sorry

/-! ### Claim 5 -/

theorem reading_gross_kuzmin (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] :
    Submodule.span ℚ_[p] (Set.range fun u : {u : Fˣ // IsPUnit p F u} =>
        (fun v : SpPlaces p F => localNormLog p F u.1 v)) =
      {y : SpPlaces p F → ℂ_[p] | ∃ z : SpPlaces p F → ℚ_[p],
        ∑ᶠ v, z v = 0 ∧ y = fun v => algebraMap ℚ_[p] ℂ_[p] (z v)} := sorry

/-! ### Claim 6 -/

theorem reading_padic_four_exp (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p])
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hconv : ∀ i j, ‖x i * y j‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) :
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j)) := sorry

/-! ### Claims 7, 8 -/

theorem reading_poly_measure (p : ℕ) [Fact p.Prime] (ι : Qbar →+* ℂ_[p]) (s : ℕ)
    (α : Fin s → Qbar) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => logp p (ι (α i)))) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 → A.totalDegree ≤ k →
        (∀ m, ((|A.coeff m| : ℤ) : ℝ) ≤ H) →
        ‖MvPolynomial.aeval (fun i => logp p (ι (α i))) A‖ ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.aeval (fun i => logp p (ι (α i))) A‖ ≤
          (2 : ℝ) ^ ((Real.logb 2 H) ^ C) := sorry

theorem reading_poly_measure_nf (p : ℕ) [Fact p.Prime] (ι : Qbar →+* ℂ_[p]) (s : ℕ)
    (α : Fin s → Qbar) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => logp p (ι (α i)))) (k : ℕ) (hk : 2 ≤ k)
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ r₀ →
      ∀ A : MvPolynomial (Fin s) Qbar, A ≠ 0 → A.totalDegree ≤ k →
        (∀ m, A.coeff m ∈ K) → (∀ m, NumberField.absMulHeight₁ (A.coeff m) ≤ H) →
        ‖MvPolynomial.eval₂ ι (fun i => logp p (ι (α i))) A‖ ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.eval₂ ι (fun i => logp p (ι (α i))) A‖ ≤
          (2 : ℝ) ^ ((Real.logb 2 H) ^ C) := sorry

/-
COMMENTS (ambiguities and choices)

* ℂ_p: Mathlib's `ℂ_[p]` (needs `[Fact p.Prime]`), norm with ‖p‖ = p⁻¹ (`Padic.norm_p`,
  `PadicComplex.norm_extends'`), matching the source's |p|_p = p^{-1}.
* ℚ̄ = `AlgebraicClosure ℚ`; ι_p is an arbitrary ring hom `Qbar →+* ℂ_[p]` (universally quantified, as in
  the source "for every such p and ι_p"); "ι_p(ℚ̄)" is `ι.fieldRange` (a subfield, so `AlgebraicIndependent`
  over it makes sense).  Since ℂ_p is algebraically closed, ι.fieldRange is always the set of algebraic
  elements of ℂ_p, so ι is only a parametrisation; keeping it makes the statement literal.
  Hypotheses `α i ≠ 0` stand for ℚ̄^×.
* log_p: defined above concretely (no choice of something that might not exist: `h.choose` is applied only
  when the existence hypothesis `h` holds, and the dite's `else` covers only x = 0).  Pins down a unique
  function: any homomorphism ℂ_p^× → ℂ_p that is the logarithmic series on 1+𝔪 and kills p is determined by
  its values on x^n p^{-m} ∈ 1+𝔪 (n·log x = log(x^n p^{-m}) + m·log p = series).  Conversely the value in the
  def is independent of the choice of (n,m): two choices give x^{nn'}p^{-mn'} and x^{nn'}p^{-m'n} both in
  1+𝔪 whose ratio is a power of p, which lies in 1+𝔪 only if the exponent is 0; and log is multiplicative on
  1+𝔪.  Value at 0 is irrelevant (0 here); every use is at a unit/nonzero argument.
  In claims 4-5 `logp p (σ u)` for σ: F → ℂ_p and u ≠ 0.
* "algebraic numbers in ℂ_p" = ι.fieldRange (= algebraicClosure ℚ ℂ_[p]).  Linear independence over ℚ uses
  the ℚ-module structure of ℂ_[p] (`LinearIndependent ℚ`).
* Claim 3: the source text is cut after "the ideal of polynomial relations among L_1..L_s over ι_p(ℚ̄)";
  I took the brief's description: it equals the ideal of ι_p(ℚ̄)[X_1..X_s] generated by the linear forms
  ∑ c_i X_i with c_i ∈ ℚ and ∑ c_i L_i = 0.  The α_i are not assumed independent.
* Claim 4: the source map 𝓞_F^× ⊗ ℚ_p → ∏_{v|p} F_v, u ↦ (log_p u)_v.  I use embeddings σ: F → ℂ_p instead of
  completions F_v.  F ⊗ ℚ_p = ∏_v F_v and each F_v embeds ℚ_p-linearly into ℂ_p via any σ over v, log_p on F_v
  being the restriction of log_p on ℂ_p (Galois equivariant), so injectivity into ∏_v F_v is equivalent to
  injectivity into ∏_σ ℂ_p.  Unit lattice mod torsion is expressed through a fundamental system ε
  (`IsFundamentalSystem`, arbitrary such family: exists by Dirichlet; the statement does not depend on the
  choice).  Injectivity of the ℚ_p-linear extension on 𝓞_F^× ⊗ ℚ_p = ℚ_p^r is the first conjunct (c=0);
  rank r of the (σ,j) matrix over ℂ_p (the source's matrix form) is the second conjunct; both equivalent by
  descent (columns lie in the image of F ⊗ ℚ_p, whose ℂ_p-span is F ⊗ ℂ_p ≅ ∏_σ ℂ_p).  r = r₁+r₂-1 with natural
  subtraction (r₁+r₂ ≥ 1 so harmless).  Mathlib's `Matrix.rank` is the ℂ_p-rank.
* Claim 5: p-units = u ∈ Fˣ with v(u)=1 for all finite v ∤ p, equal to (𝓞_F[1/p])^× (Dedekind).  N_{F_v/ℚ_p}(u) =
  ∏_{σ over v} σ(u) (product over the [F_v:ℚ_p] ℚ_p-embeddings F_v → ℂ_p, which correspond to the σ : F→ℂ_p
  inducing v); log_p of it = ∑ log_p σ(u) by multiplicativity of log_p.  "σ induces v" is `Induces`:
  v = σ^{-1}(maximal ideal) on 𝓞_F.  Source statement is cut after the map; I use the brief: image is the sum-zero
  hyperplane of ℚ_p^{S_p(F)}.  Since the values are computed in ℂ_p, I state: the ℚ_p-span of the vectors
  (log N_v u)_v (= image of the ℚ_p-linear extension) equals the set of ℂ_p-vectors that are images of ℚ_p-vectors
  with coordinate sum 0; this also says the values lie in ℚ_p.  `∑ᶠ` over the finite set S_p(F).
* Claim 6: `NormedSpace.exp` is Mathlib's series ∑ x^n/n! (ℚ-algebra structure on ℂ_p exists); within the stated
  disc it converges and is exp_p; the hypothesis ‖x_i y_j‖ < p^{-1/(p-1)} is exactly the strict convergence
  condition.  Transcendental ℚ = not algebraic over ℚ.
* Claims 7-8: "for all sufficiently large H" = ∃ H₀ ∀ H ≥ H₀, with H real; C, H₀ chosen after (L,k) (and r₀) but
  before the field K and the polynomial A (uniformity).  Height of integer polynomial = max |coefficient|.
  I added the conjunct ‖A(L)‖ ≠ 0 (a consequence of claim 1) so that log of 0 junk cannot make it vacuous.
  The inequality is -log₂‖A(L)‖ ≤ 2^((log₂ H)^C) with real powers.  Claim 8: the common number field is an
  intermediate field K of ℚ̄/ℚ of finite degree ≤ r₀ (any number field with an embedding into ℚ̄ arises so, and
  the ι_p-evaluation is through ι); weight = `NumberField.absMulHeight₁` (Mathlib's absolute multiplicative Weil
  height: mulHeight₁ in ℚ⟮x⟯ raised to 1/[ℚ⟮x⟯:ℚ]); coefficients zero have height 1.  The degree bound k and
  r₀ ≥ 1, k ≥ 2 are hypotheses as in the source.
* The source gives no explicit dependence of C on s; s and α are fixed in advance (they are part of L).
* The "tuple of logarithms" in the source is not assumed pairwise distinct; independence forces it.
-/

end ReaderPadicB
