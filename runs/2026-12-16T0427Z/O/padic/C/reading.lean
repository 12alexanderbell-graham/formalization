import Mathlib

/-!
Blind reading C (family 382, target O, round 4). Written only from BRIEF.md and
sources/excerpts.tex, with Mathlib names checked in the pinned Mathlib source.

Conventions
* `ℂ_[p]` is Mathlib's `PadicComplex p` (`Complex.lean`), the completion of an algebraic closure
  of `ℚ_[p]`. Its norm extends the p-adic norm, so `‖(p : ℂ_[p])‖ = p⁻¹`
  (`Padic.norm_extends'`, `PadicComplex.norm_extends'`). This is the normalization |p|_p = p^{-1}
  used in the source.
* `Q̄` is `AlgebraicClosure ℚ`. `ι : Q̄ →ₐ[ℚ] ℂ_[p]` is an embedding ι_p (any ℚ-algebra map out of a
  field is injective). "Algebraic numbers in ℂ_p" is `ι.range`, a subalgebra of ℂ_p over ℚ; this is the
  set of elements of ℂ_p algebraic over ℚ. The claims quantify over all ι.
* `log` (log_p) is NOT in Mathlib. It is given as a function `ℂ_[p] → ℂ_[p]` satisfying `IsPadicLog`,
  and every claim quantifies over all such functions (see the notes at the end).
* `exp_p` is handled the same way with `IsPadicExp`.
-/

noncomputable section

namespace ReaderPadicC

/-- The normalized p-adic logarithm log_p : ℂ_p → ℂ_p, given by properties.
(i) on the open unit disc around 1, `f x` is the sum of the logarithmic series
    `∑_{n≥0} (-1)^n (x-1)^(n+1)/(n+1)`;
(ii) `f` is additive on products of nonzero elements (a homomorphism ℂ_p^× → ℂ_p);
(iii) `f p = 0`.
Value at 0 is unconstrained and is never used by the claims (they only use log at nonzero
elements). Uniqueness: on 1 + 𝔪 the series fixes f. For a unit u, the residue of u has finite order d prime to
p (residue field F̄_p), so u^d ∈ 1 + 𝔪 and d·f(u) = f(u^d) fixes f(u) (ℂ_p is a ℚ-vector space).
For general x ≠ 0, the value group of ℂ_p is ℚ, so some power x^n equals p^m·u with m ∈ ℤ and u a unit;
then n·f(x) = m·f(p) + f(u) = f(u) is fixed. Existence is the standard Iwasawa
construction (log_p x = (1/d) log(u^d) with u, d as above). -/
structure IsPadicLog (p : ℕ) [Fact p.Prime] (f : ℂ_[p] → ℂ_[p]) : Prop where
  series : ∀ x : ℂ_[p], ‖x - 1‖ < 1 →
    HasSum (fun n : ℕ => (-1 : ℂ_[p]) ^ n * (x - 1) ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])) (f x)
  hom : ∀ x y : ℂ_[p], x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f (p : ℂ_[p]) = 0

/-- The exponential series on its disc of convergence |x|_p < p^{-1/(p-1)}. Outside the disc
nothing is required of `E`. Existence is standard; uniqueness holds because `E` is fixed on the
disc by the series. -/
structure IsPadicExp (p : ℕ) [Fact p.Prime] (E : ℂ_[p] → ℂ_[p]) : Prop where
  series : ∀ x : ℂ_[p], ‖x‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) →
    HasSum (fun n : ℕ => x ^ n / ((n.factorial : ℕ) : ℂ_[p])) (E x)

/-- Places above p of a number field F, as classes of embeddings F → ℂ_p. Two embeddings are
equivalent when they induce the same absolute value on F. Every embedding induces an absolute value
extending |·|_p, two such agree iff they define the same place, and every place above p arises. -/
def placeSetoid (F : Type) [Field F] (p : ℕ) [Fact p.Prime] : Setoid (F →+* ℂ_[p]) where
  r σ τ := ∀ x : F, ‖σ x‖ = ‖τ x‖
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h h' x => (h x).trans (h' x)⟩

/-- A chosen embedding F → ℂ_p in the class of a place v (Quotient.out; no existence issue). -/
def repr (F : Type) [Field F] (p : ℕ) [Fact p.Prime] (v : Quotient (placeSetoid F p)) :
    F →+* ℂ_[p] :=
  Quotient.out v

/-- The completion F_v, realized in ℂ_p as the closure of the image of F under `repr v`. -/
def Fv (F : Type) [Field F] (p : ℕ) [Fact p.Prime] (v : Quotient (placeSetoid F p)) :
    Set ℂ_[p] :=
  closure (Set.range fun x : F => repr F p v x)

/-- Fundamental units: ε j is a lift of the j-th element of Mathlib's ℤ-basis of
(𝓞 F)ˣ / torsion (`NumberField.Units.basisModTorsion`, Dirichlet). The claims are invariant under
GL_r(ℤ) change of basis, so quantifying over this one basis loses nothing (see notes). -/
def IsFundamentalUnits (F : Type) [Field F] [NumberField F]
    (ε : Fin (NumberField.Units.rank F) → (NumberField.RingOfIntegers F)ˣ) : Prop :=
  ∀ j, Additive.ofMul (QuotientGroup.mk (ε j)) = NumberField.Units.basisModTorsion F j

/-- The p-units: nonzero x in F with v(x) = 1 at every prime P of 𝓞 F not above p.
These are exactly the units of 𝓞_F[1/p]. -/
def pUnitSet (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Set F :=
  {x | x ≠ 0 ∧ ∀ P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
    (p : NumberField.RingOfIntegers F) ∉ P.asIdeal → P.valuation F x = 1}

/-- Local norm N_{F_v/ℚ_p}(u) = ∏ σ(u) over the embeddings σ : F → ℂ_p inducing v. Each
ℚ_p-embedding of F_v into ℂ_p is the continuous extension of exactly one such σ, so this product is
the norm of F_v/ℚ_p. The finprod is over a finite set. -/
def localNorm (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (v : Quotient (placeSetoid F p)) (u : F) : ℂ_[p] :=
  ∏ᶠ (σ : F →+* ℂ_[p]) (_ : Quotient.mk (placeSetoid F p) σ = v), σ u

/-- Radius of convergence p^{-1/(p-1)} of exp_p. -/
def expRadius (p : ℕ) [Fact p.Prime] : ℝ := (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))

/-! ### Claims -/

/-- Theorem thm:padic-logarithms, first sentence. -/
theorem reading_logs_indep (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log)
    (s : ℕ) (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => log (ι (α i)))) :
    AlgebraicIndependent (↥(ι.range : Subalgebra ℚ ℂ_[p])) (fun i => log (ι (α i))) := by
  sorry

/-- Theorem thm:padic-logarithms, "In particular" sentence: the family over rational primes ℓ ≠ p. -/
theorem reading_prime_logs (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log) :
    AlgebraicIndependent (↥(ι.range : Subalgebra ℚ ℂ_[p]))
      (fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => log ((ℓ.1 : ℕ) : ℂ_[p])) := by
  sorry

/-- Theorem thm:padic-logarithms, second paragraph (the case of linearly dependent logarithms).
The ideal of polynomial relations over ι(Q̄) among L_i = log ι(α_i) is generated by the rational
linear forms ∑ q_i X_i with ∑ q_i L_i = 0. The source excerpt is cut off inside this sentence; the
statement follows the brief's description. -/
theorem reading_log_relations (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log)
    (s : ℕ) (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0) :
    RingHom.ker
        (MvPolynomial.aeval (R := ↥(ι.range : Subalgebra ℚ ℂ_[p]))
          (fun i => log (ι (α i)))).toRingHom
      = Ideal.span
          {P | ∃ q : Fin s → ℚ, (∑ i, algebraMap ℚ ℂ_[p] (q i) * log (ι (α i)) = 0) ∧
            P = ∑ i, MvPolynomial.C (algebraMap ℚ ↥(ι.range : Subalgebra ℚ ℂ_[p]) (q i)) *
              MvPolynomial.X i} := by
  sorry

/-- Theorem thm:regulator-ranks (i), Leopoldt. The ℚ_p-linear extension of u ↦ (log_p σ_v u)_v on
(𝓞_F^× ⊗ ℚ_p) ≅ ℚ_p^r is injective. Coordinates are taken with respect to a fundamental system ε,
and the target is ∏_v F_v, realized inside ℂ_p (the values lie in F_v). -/
theorem reading_leopoldt (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log)
    (ε : Fin (NumberField.Units.rank F) → (NumberField.RingOfIntegers F)ˣ)
    (hε : IsFundamentalUnits F ε) :
    Function.Injective (fun c : Fin (NumberField.Units.rank F) → ℚ_[p] =>
      fun v : Quotient (placeSetoid F p) =>
        ∑ j, algebraMap ℚ_[p] ℂ_[p] (c j) *
          log (repr F p v (((ε j : NumberField.RingOfIntegers F) : F)))) := by
  sorry

/-- Theorem thm:regulator-ranks (ii), Gross–Kuz'min. The ℚ_p-span of the vectors
(log_p N_v(u))_v, for p-units u, is the sum-zero hyperplane of ℚ_p^{S_p(F)}. The span is the image
of the ℚ_p-linear extension of the map on 𝓞_F[1/p]^× ⊗ ℚ_p. The sum is finite because S_p(F) is
finite; `∑ᶠ` is used to avoid a Fintype instance. -/
theorem reading_gross_kuzmin (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log) :
    ((Submodule.span ℚ_[p]
        {y : Quotient (placeSetoid F p) → ℂ_[p] |
          ∃ u ∈ pUnitSet F p, ∀ v, y v = log (localNorm F p v u)} : Submodule ℚ_[p] _) :
        Set (Quotient (placeSetoid F p) → ℂ_[p]))
      = {y | (∀ v, y v ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∑ᶠ v, y v = 0} := by
  sorry

/-- Corollary cor:four-exponentials, p-adic four exponentials. -/
theorem reading_padic_four_exp (p : ℕ) [Fact p.Prime] (E : ℂ_[p] → ℂ_[p]) (hE : IsPadicExp p E)
    (x y : Fin 2 → ℂ_[p]) (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hconv : ∀ i j, ‖x i * y j‖ < expRadius p) :
    ∃ i j, ¬ IsAlgebraic ℚ (E (x i * y j)) := by
  sorry

/-- Theorem thm:polynomial-measure, first paragraph. Constants and threshold depend on L (through
ι, log, α) and k only. -/
theorem reading_poly_measure (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log)
    (s : ℕ) (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => log (ι (α i)))) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 → A.totalDegree ≤ k →
        (∀ m ∈ A.support, |((A.coeff m : ℤ) : ℝ)| ≤ H) →
        MvPolynomial.eval (fun i => log (ι (α i)))
            (MvPolynomial.map (Int.castRingHom ℂ_[p]) A) ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.eval (fun i => log (ι (α i)))
            (MvPolynomial.map (Int.castRingHom ℂ_[p]) A)‖ ≤ (2 : ℝ) ^ ((Real.logb 2 H) ^ C) := by
  sorry

/-- Theorem thm:polynomial-measure, second paragraph. Coefficients lie in a number field
K ⊆ Q̄ of degree ≤ r₀ over ℚ (FiniteDimensional is needed, since finrank of an infinite
extension is 0). Coefficients have absolute multiplicative Weil height ≤ H, and A is evaluated
through ι restricted to K. C and H₀ depend on L, k, r₀ and are uniform in K and A. -/
theorem reading_poly_measure_nf (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) (log : ℂ_[p] → ℂ_[p]) (hlog : IsPadicLog p log)
    (s : ℕ) (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ (fun i => log (ι (α i)))) (k : ℕ) (hk : 2 ≤ k)
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ K → Module.finrank ℚ K ≤ r₀ → ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial (Fin s) K, A ≠ 0 → A.totalDegree ≤ k →
        (∀ m ∈ A.support, NumberField.absMulHeight₁ ((A.coeff m : K) :
            AlgebraicClosure ℚ) ≤ H) →
        MvPolynomial.eval (fun i => log (ι (α i)))
            (MvPolynomial.map (ι.toRingHom.comp K.val.toRingHom) A) ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.eval (fun i => log (ι (α i)))
            (MvPolynomial.map (ι.toRingHom.comp K.val.toRingHom) A)‖
          ≤ (2 : ℝ) ^ ((Real.logb 2 H) ^ C) := by
  sorry

/-!
## Notes on ambiguities and choices

1. log_p. Mathlib has no p-adic logarithm on ℂ_[p]. `IsPadicLog` pins it down: on 1 + 𝔪 it is the
   series, it is a homomorphism on ℂ_p^×, and log p = 0. Uniqueness holds as explained in the
   docstring (ℂ_p^× modulo p-power and roots of unity of order prime to p is divisible by torsion
   argument above; ℂ_p is a ℚ-vector space). Existence is the standard Iwasawa construction; it is not
   proved here. Every claim quantifies over all f with `IsPadicLog p f`, so a claim is vacuous only
   if no such f exists, which is not the case. The value at 0 is free; the claims only use log at
   nonzero elements. The "for all f" form avoids `Classical.choose`/`tsum` junk values.
   Could this make a claim easier than the source? Only if IsPadicLog were inconsistent, and it is
   not; the series-only definition on 1+𝔪 would not suffice, so the hom and at_p clauses are needed.

2. exp_p is handled the same way: quantified over E with the series on the open disc. Outside
   the disc the source does not constrain exp_p, and the hypotheses keep all arguments inside it.

3. Embeddings and places. The source's places above p are represented as classes of embeddings
   F → ℂ_p under equal absolute values (Setoid `placeSetoid`). Two embeddings giving the same
   absolute value give the same place, and conversely; the normalization forces the power 1
   because both restrict to |·|_p on ℚ. The completion F_v is the closure of the image of an
   embedding (`Fv`), which is complete since it is a finite-dimensional ℚ_p-subspace.

4. Leopoldt: the source map is O_F^× ⊗ ℚ_p → ∏_v F_v. I fix ε as lifts of Mathlib's
   `NumberField.Units.basisModTorsion` (a specific ℤ-basis of units mod torsion). Changing the basis
   by GL_r(ℤ) changes the coordinate map by an invertible integer matrix, so injectivity is
   basis-independent; the specific choice is therefore equivalent to quantifying over all bases.
   (Writing the ℤ-basis condition as a Module.Basis hit a Module ℤ instance failure on
   Additive of the quotient, so the lift condition is stated directly.) Injectivity of the tensor map is equivalent to injectivity
   of c ↦ (∑_j c_j log σ_v ε_j)_v on ℚ_p^r, since torsion maps to 0 under log (a root of unity ζ of
   order m gives m·log ζ = 0). Changing the representative σ_v in a class composes each coordinate
   with a continuous ℚ_p-automorphism of ℂ_p, so injectivity does not depend on the choice.
   Could this be easier than the source? No: "injective" is the stated content, and the rank
   r₁+r₂−1 = `NumberField.Units.rank F` follows from injectivity and the Dirichlet count.

5. Gross–Kuz'min: the source's regulator map (ℚ_p-linear extension) has image equal to the ℚ_p-span
   of its values on p-units. I state the claim as span = sum-zero hyperplane, with the values
   required to lie in ℚ_p (the logs of local norms of p-units are ℚ_p-valued). Local norms are
   finprods over the embeddings in the class v. The sum over places is `∑ᶠ` (S_p(F) is finite). A
   p-unit is an element with v(x)=1 at all primes not above p (equivalently a unit of 𝓞_F[1/p]).
   Using `∑ᶠ` cannot make the claim easier, because S_p(F) is finite so finsum is the actual sum.

6. Four exponentials: "transcendental over ℚ" is ¬IsAlgebraic ℚ. The disc condition
   |x_i y_j| < p^{-1/(p-1)} is `expRadius`. Hypotheses `LinearIndependent ℚ` on Fin 2 families.

7. Polynomial measure: "for all sufficiently large H" is ∃ H₀, ∀ H ≥ H₀. The constant C > 0 and H₀
   are chosen after L and k and before A. The statement includes A(L) ≠ 0 explicitly: otherwise
   −log|0| is +∞ and the bound would be false. The estimate is on −log₂ of the p-adic norm.
   Coefficient height for ℤ-polynomials is the max of |coefficients| ≤ H. For the number field
   version, the height of a coefficient is Mathlib's `NumberField.absMulHeight₁`, the absolute
   multiplicative Weil height (defined for algebraic elements of any char-0 field); it equals the
   standard formula (Mahler measure of the minimal polynomial, power 1/deg).
   Choices that could make the claims weaker than the source: the field K must be finite-dimensional
   over ℚ inside Q̄ with finrank ≤ r₀ (we require FiniteDimensional, since otherwise finrank = 0).
   This matches "coefficients in a common number field of degree at most r₀".

8. The excerpt of Theorem thm:padic-logarithms ends inside its second paragraph (line 74). The
   statement of `reading_log_relations` is taken from the brief's description ("generated by the
   rational linear forms that vanish at L"), not from the source text.

9. Mathlib names checked in the pin: `PadicComplex` (notation `ℂ_[p]`), `PadicComplex.norm_extends'`,
   `AlgebraicClosure ℚ`, `AlgebraicIndependent` (with explicit R), `AlgHom.range`,
   `IsDedekindDomain.HeightOneSpectrum.valuation`, `NumberField.Units.rank`,
   `NumberField.Units.torsion`, `NumberField.Units.basisModTorsion`, `NumberField.absMulHeight₁`,
   `MvPolynomial.aeval`, `MvPolynomial.map`, `MvPolynomial.totalDegree`.

10. Not formalized: the source's remark that the log is an isometry on principal units (Yu's bound)
    and Proposition basis (only motivation, not a claim).

-/

end ReaderPadicC
