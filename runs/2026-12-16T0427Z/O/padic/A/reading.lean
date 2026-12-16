import Mathlib

/-!
# Blind reading A of family 382, p-adic part (run 2026-12-16T0427Z, target O)

Source: `sources/excerpts.tex` (Leopoldt / Gross–Kuz'min preprint, Theorems `thm:padic-logarithms`,
`thm:regulator-ranks`, Corollary `cor:four-exponentials`, Theorem `thm:polynomial-measure`).
Every definition below is written from the excerpt and the standard meaning of the words; the
claims are `sorry`. The comment block at the end lists ambiguities and choices.
-/

namespace ReaderPadicA

open NumberField

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-! ## `ℂ_p` and its normalization

`ℂ_[p]` is Mathlib's `PadicComplex p`, the completion of an algebraic closure of `ℚ_[p]` for the
spectral norm extending the `p`-adic norm. Its norm satisfies `‖p‖ = p⁻¹` (proved below), i.e.
Mathlib's `‖·‖` on `ℂ_[p]` is exactly the source's `|·|_p` with `|p|_p = p^{-1}`. -/

/-- Sanity check of the normalization `|p|_p = p^{-1}` used in `cor:four-exponentials`. -/
theorem norm_p_eq : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by simp
  rw [← h, PadicComplex.norm_extends', Padic.norm_p]

/-! ## The normalized `p`-adic logarithm -/

/-- The logarithmic series `log z = ∑_{k ≥ 1} (-1)^{k+1} (z-1)^k / k`, as an (unconditional) sum in
`ℂ_[p]`. For `‖z - 1‖ < 1` the terms tend to `0` (`‖(z-1)^k / k‖ ≤ k ‖z-1‖^k`), so in the complete
ultrametric field `ℂ_[p]` the family is summable and `tsum` is the genuine sum. -/
def logSeries (z : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, (-1 : ℂ_[p]) ^ k * (z - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℂ_[p])

/-- Admissible data `(n, m)` for `x`: `n ≥ 1` and `x^n p^m` lies in the open disc `‖· - 1‖ < 1`
where the logarithmic series converges. -/
def LogData (x : ℂ_[p]) (d : ℕ × ℤ) : Prop :=
  0 < d.1 ∧ ‖x ^ d.1 * (p : ℂ_[p]) ^ d.2 - 1‖ < 1

/-- The normalized (Iwasawa) `p`-adic logarithm `log_p : ℂ_p^× → ℂ_p`:
`log_p x = (1/n) · logSeries (x^n p^m)` for any admissible `(n, m)`.

Why this is the intended function (and well defined):
* Every `x ≠ 0` has admissible data: `‖x‖ = p^{-a/b}` (value group of `ℂ_p` is `p^ℚ`), so `x^b p^a`
  is a unit; its reduction lies in `F̄_p^×`, a union of finite groups, so `(x^b p^a)^N ≡ 1` for some
  `N ≥ 1`; take `(n, m) = (bN, aN)`. If no data existed the value would be the junk `0`, but this
  case does not occur for `x ≠ 0` (it does for `x = 0`, where the value `0` is irrelevant: the
  source only uses `log_p` on `ℂ_p^×`).
* The value does not depend on the chosen data: for two data `(n, m)`, `(n', m')` put
  `y = x^n p^m`, `y' = x^{n'} p^{m'}`; then `y^{n'} / y'^{n} = p^{m n' - m' n}` lies in the disc
  `‖· - 1‖ < 1`, forcing `m n' = m' n`, so `y^{n'} = y'^{n}`; since `logSeries` is a homomorphism on
  that disc, `n' logSeries y = n logSeries y'`.
* Hence `log_p` is a homomorphism `ℂ_p^× → (ℂ_p, +)` (data for `x` and `x'` give data for `x x'`
  after passing to a common `n`), it equals the logarithmic series near `1` (take `(1, 0)`), and
  `log_p p = 0` (take `(1, -1)`, `logSeries 1 = 0`).
* Uniqueness: any homomorphism `f` with these two properties satisfies
  `n f(x) = f(x^n p^m) - m f(p) = logSeries (x^n p^m)`, and `ℂ_p` has characteristic `0`; so
  `f = log_p` on `ℂ_p^×`.
`Classical.choose` is only applied under the hypothesis `h` that data exist, so nothing is vacuous. -/
def logp (x : ℂ_[p]) : ℂ_[p] :=
  haveI := Classical.propDecidable
  if h : ∃ d : ℕ × ℤ, LogData p x d then
    logSeries p (x ^ (Classical.choose h).1 * (p : ℂ_[p]) ^ (Classical.choose h).2) /
      ((Classical.choose h).1 : ℂ_[p])
  else 0

/-- The datum `(1, -1)` is admissible at `p` (so `log_p p` is computed by the series at `1`). -/
theorem logData_p : LogData p (p : ℂ_[p]) (1, -1) := by
  have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨Nat.one_pos, ?_⟩
  simp [hp]

/-- The `p`-adic exponential `exp_p z = ∑ z^n / n!`; it converges exactly on the disc
`‖z‖ < p^{-1/(p-1)}`, which is where the source uses it. (Same series as Mathlib's
`NormedSpace.exp`; written out to make the series visible.) -/
def expp (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, z ^ n / (n.factorial : ℂ_[p])

/-! ## Number fields: fundamental units, places above `p`, local norms, `p`-units -/

variable (F : Type*) [Field F] [NumberField F]

/-- `ε` is a system of fundamental units: every unit is uniquely a root of unity times a product of
integer powers of the `ε j` (i.e. the images of `ε` form a `ℤ`-basis of `𝓞_F^× / torsion`).
Mathlib's `NumberField.Units.fundSystem F` is one (`Units.exist_unique_eq_mul_prod`). -/
def IsFundamentalSystem (ε : Fin (Units.rank F) → (𝓞 F)ˣ) : Prop :=
  ∀ x : (𝓞 F)ˣ, ∃! ζe : Units.torsion F × (Fin (Units.rank F) → ℤ),
    x = ζe.1 * ∏ i, ε i ^ ζe.2 i

/-- Two embeddings `F → ℂ_p` induce the same place `v ∣ p` iff they induce the same absolute value
on `F` (both restrict to `|·|_p` on `ℚ`, so equivalence of absolute values is equality). -/
def samePlace : Setoid (F →+* ℂ_[p]) where
  r σ τ := ∀ x : F, ‖σ x‖ = ‖τ x‖
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩

/-- `S_p(F)`: the places of `F` above `p`, as classes of embeddings `F → ℂ_p`. Every place `v ∣ p`
arises (the completion `F_v` is a finite extension of `ℚ_p` and embeds in `ℂ_p`), and the class of
`v` is in bijection with the `ℚ_p`-embeddings `F_v → ℂ_p` (an embedding `σ` inducing `v` extends
uniquely by continuity to `F_v`). -/
def PlacesAbove : Type _ := Quotient (samePlace p F)

instance : Fintype (PlacesAbove p F) := by
  classical
  exact Quotient.fintype (samePlace p F)

instance : DecidableEq (PlacesAbove p F) := Classical.decEq _

/-- The embeddings `F → ℂ_p` inducing the place `v`. -/
def embeddingsAt (v : PlacesAbove p F) : Finset (F →+* ℂ_[p]) := by
  classical
  exact Finset.univ.filter fun σ => (Quotient.mk (samePlace p F) σ : PlacesAbove p F) = v

/-- The local norm `N_{F_v/ℚ_p}(u) = ∏_{σ inducing v} σ(u)`, the product over the `ℚ_p`-embeddings
of `F_v` into the algebraically closed `ℂ_p` (`F_v / ℚ_p` is separable); it lies in `ℚ_p ⊂ ℂ_p`. -/
def localNorm (v : PlacesAbove p F) (u : F) : ℂ_[p] :=
  ∏ σ ∈ embeddingsAt p F v, σ u

/-- `u` is a `p`-unit: a unit of `𝓞_F[1/p] = {x ∈ F | ∃ n, p^n x ∈ 𝓞_F}`, i.e. `u ≠ 0` and both
`u` and `u⁻¹` lie in `𝓞_F[1/p]`. -/
def IsPUnit (u : F) : Prop :=
  u ≠ 0 ∧ ∃ n : ℕ, IsIntegral ℤ ((p : F) ^ n * u) ∧ IsIntegral ℤ ((p : F) ^ n * u⁻¹)

/-! ## The claims -/

/-- `thm:padic-logarithms`, first sentence. For every prime `p` and embedding
`ι_p : \bar ℚ → ℂ_p`, nonzero algebraic `α_1, …, α_s`, `L_i = log_p ι_p(α_i)`: if the `L_i` are
`ℚ`-linearly independent, they are algebraically independent over `ι_p(\bar ℚ)`. -/
theorem reading_logs_indep (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {s : ℕ}
    (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ fun i => logp p (ι (α i))) :
    AlgebraicIndependent ι.fieldRange fun i => logp p (ι (α i)) :=
  sorry

/-- `thm:padic-logarithms`, "In particular": `{log_p ℓ : ℓ prime, ℓ ≠ p}` (the whole infinite
family) is algebraically independent over `ι_p(\bar ℚ)`. (`ι_p(ℓ) = ℓ` for a rational integer.) -/
theorem reading_prime_logs (ι : AlgebraicClosure ℚ →+* ℂ_[p]) :
    AlgebraicIndependent ι.fieldRange
      fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => logp p (ι ((ℓ : ℕ) : AlgebraicClosure ℚ)) :=
  sorry

/-- `thm:padic-logarithms`, second paragraph: for arbitrary nonzero algebraic `α_i` (the `L_i` may
be `ℚ`-linearly dependent), the ideal of polynomial relations among `L_1, …, L_s` over
`ι_p(\bar ℚ)` is generated by the rational linear forms `∑ c_i X_i` vanishing at `L`. -/
theorem reading_log_relations (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {s : ℕ}
    (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0) :
    RingHom.ker (MvPolynomial.aeval (R := ι.fieldRange) fun i => logp p (ι (α i))) =
      Ideal.span {P | ∃ c : Fin s → ℚ, (∑ i, (c i : ℂ_[p]) * logp p (ι (α i))) = 0 ∧
        P = ∑ i, MvPolynomial.C (algebraMap ℚ ι.fieldRange (c i)) * MvPolynomial.X i} :=
  sorry

/-- `thm:regulator-ranks` (i), Leopoldt. Through a system of fundamental units `ε`,
`𝓞_F^× ⊗_ℤ ℚ_p ≅ ℚ_p^r` (torsion dies). The map `u ↦ (log_p u)_{v ∣ p} ∈ ∏_{v∣p} F_v` is
composed with the injective `ℚ_p`-linear embedding `∏_{v∣p} F_v → ℂ_p^{Hom(F, ℂ_p)}`,
`(a_v)_v ↦ (σ(a_v))_{σ inducing v}`, which commutes with `log_p`; so injectivity of the
`ℚ_p`-linear extension is `ℚ_p`-linear independence of the columns `(log_p σ(ε_j))_σ`.
We state: injective, its rank (dimension of the image) is `r_1 + r_2 - 1`, and (the intro's
formulation) the matrix `(log_p σ(ε_j))_{σ, j}` over `ℂ_p` has rank `r_1 + r_2 - 1`. -/
theorem reading_leopoldt (ε : Fin (Units.rank F) → (𝓞 F)ˣ) (hε : IsFundamentalSystem F ε) :
    LinearIndependent ℚ_[p]
        (fun j (σ : F →+* ℂ_[p]) => logp p (σ ((ε j : 𝓞 F) : F))) ∧
      Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range
        (fun j (σ : F →+* ℂ_[p]) => logp p (σ ((ε j : 𝓞 F) : F))))) =
        InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 ∧
      (Matrix.of fun (σ : F →+* ℂ_[p]) (j : Fin (Units.rank F)) =>
        logp p (σ ((ε j : 𝓞 F) : F))).rank =
        InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 :=
  sorry

/-- `thm:regulator-ranks` (ii), Gross–Kuz'min. The image of the `ℚ_p`-linear extension of
`𝓞_F[1/p]^× → ℚ_p^{S_p(F)}`, `u ↦ (log_p N_{F_v/ℚ_p}(u))_{v ∣ p}`, i.e. the `ℚ_p`-span of the
vectors for all `p`-units `u`, is the sum-zero hyperplane of `ℚ_p^{S_p(F)}` (here viewed inside
`ℂ_p^{S_p(F)}` through `ℚ_p ⊂ ℂ_p`). -/
theorem reading_gross_kuzmin :
    (Submodule.span ℚ_[p] (Set.range fun u : {u : F // IsPUnit p F u} =>
        fun v : PlacesAbove p F => logp p (localNorm p F v u.1)) : Set (PlacesAbove p F → ℂ_[p])) =
      {x | (∀ v, x v ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∑ v, x v = 0} :=
  sorry

/-- `cor:four-exponentials`. `x_1, x_2` and `y_1, y_2` each `ℚ`-linearly independent in `ℂ_p`,
`|x_i y_j|_p < p^{-1/(p-1)}` (with `|p|_p = p^{-1}`, see `norm_p_eq`): some `exp_p(x_i y_j)` is
transcendental over `ℚ`. -/
theorem reading_padic_four_exp (x y : Fin 2 → ℂ_[p]) (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y)
    (hconv : ∀ i j, ‖x i * y j‖ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) :
    ∃ i j, Transcendental ℚ (expp p (x i * y j)) :=
  sorry

/-- `thm:polynomial-measure`, first paragraph. `L = (log_p ι_p(α_i))_i` rationally independent.
For every `k ≥ 2` there are `C > 0` and a threshold `H₀` (depending on `L`, `k` only) such that for
all `H ≥ H₀` and every nonzero `A₀ ∈ ℤ[X_1..X_s]` of total degree `≤ k` with all coefficients of
absolute value `≤ H`: `A₀(L) ≠ 0` and `-log₂ |A₀(L)|_p ≤ 2^{(log₂ H)^C}`. -/
theorem reading_poly_measure (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {s : ℕ}
    (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ fun i => logp p (ι (α i))) :
    ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A₀ : MvPolynomial (Fin s) ℤ, A₀ ≠ 0 → A₀.totalDegree ≤ k →
        (∀ m, ((|A₀.coeff m| : ℤ) : ℝ) ≤ H) →
        MvPolynomial.aeval (fun i => logp p (ι (α i))) A₀ ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.aeval (fun i => logp p (ι (α i))) A₀‖ ≤
          (2 : ℝ) ^ (Real.logb 2 H ^ C) :=
  sorry

/-- `thm:polynomial-measure`, second paragraph. For `k ≥ 2` and `r₀ ≥ 1` there are `C > 0` and `H₀`
(depending on `L`, `k`, `r₀` only; uniform in the field and in `A₀`) such that for all `H ≥ H₀`,
every number field `K ⊂ \bar ℚ` with `[K : ℚ] ≤ r₀`, and every nonzero `A₀ ∈ \bar ℚ[X_1..X_s]` of
total degree `≤ k` with coefficients in `K`, each of absolute multiplicative Weil height `≤ H`:
`ι_p(A₀)(L) ≠ 0` and `-log₂ |ι_p(A₀)(L)|_p ≤ 2^{(log₂ H)^C}`.
The Weil height is Mathlib's `NumberField.absMulHeight₁`:
`H(a) = (∏_{w | ∞} max(1, |a|_w)^{n_w} · ∏_{v finite} max(1, |a|_v))^{1/[ℚ(a):ℚ]}` over the places
of `ℚ(a)`, with `n_w ∈ {1, 2}` and `|a|_v = N(v)^{-ord_v a}`. -/
theorem reading_poly_measure_nf (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {s : ℕ}
    (α : Fin s → AlgebraicClosure ℚ) (hα : ∀ i, α i ≠ 0)
    (hL : LinearIndependent ℚ fun i => logp p (ι (α i))) :
    ∀ k : ℕ, 2 ≤ k → ∀ r₀ : ℕ, 1 ≤ r₀ → ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ K →
        Module.finrank ℚ K ≤ r₀ →
      ∀ A₀ : MvPolynomial (Fin s) (AlgebraicClosure ℚ), A₀ ≠ 0 → A₀.totalDegree ≤ k →
        (∀ m, A₀.coeff m ∈ K) → (∀ m, NumberField.absMulHeight₁ (A₀.coeff m) ≤ H) →
        MvPolynomial.eval₂ ι (fun i => logp p (ι (α i))) A₀ ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.eval₂ ι (fun i => logp p (ι (α i))) A₀‖ ≤
          (2 : ℝ) ^ (Real.logb 2 H ^ C) :=
  sorry

end

end ReaderPadicA

/-!
## Ambiguities, choices, and what the source leaves open

1. **`ℂ_p` and its norm.** `ℂ_[p]` (Mathlib) with its norm; `norm_p_eq` proves `‖p‖ = p⁻¹`, the
   source's normalization `|p|_p = p^{-1}`. The polynomial-measure theorem does not restate the
   normalization; we use the same one (a different normalization `|·|^c` only rescales `-log₂|·|`
   by `c`, which a change of `C` and threshold absorbs, so nothing hinges on it).
2. **The embedding `ι_p`.** Quantified over every ring hom `ι : AlgebraicClosure ℚ →+* ℂ_[p]`
   (any such is injective, as `AlgebraicClosure ℚ` is a field). The image `ι(\bar ℚ)` is
   `ι.fieldRange`; it equals the set of elements of `ℂ_p` algebraic over `ℚ` (`algebraicClosure ℚ
   ℂ_[p]`) for every `ι`, because the image is algebraically closed and algebraic over `ℚ`. So the
   claims do not depend on `ι`; keeping it is the literal reading. "Algebraic over the algebraic
   numbers in ℂ_p" = `AlgebraicIndependent ι.fieldRange`. Not easier: the coefficient field is all
   of `\bar ℚ`.
3. **`log_p`.** Defined explicitly (see `logp`): `(1/n) logSeries(x^n p^m)` for admissible data,
   junk `0` only where no data exist, i.e. only at `x = 0` (the value at `0` is irrelevant: all
   arguments are images of nonzero algebraic numbers, units, or nonzero local norms). Independence
   of the choice and uniqueness of the normalized homomorphism are argued in its docstring. Not
   easier than intended: it is the Iwasawa logarithm, not a function chosen by properties that
   might not be satisfiable. `logSeries` uses `tsum`; on `‖z - 1‖ < 1` the series is summable in
   `ℂ_[p]` (terms → 0, complete ultrametric), so `tsum` is the true sum there; we never use
   `logSeries` outside that disc except at junk.
4. **`exp_p`.** `∑ z^n/n!` via `tsum`; the corollary assumes `|x_i y_j| < p^{-1/(p-1)}`, the disc of
   convergence, so no junk value is used. Real power `(p:ℝ)^(-1/(p-1))`; for `p = 2` this is
   `1/2`, i.e. `|z|_2 < 1/2` (`4 | z`-type condition), the standard one.
5. **Linear independence over `ℚ`.** `LinearIndependent ℚ` via the `ℚ`-algebra structure of the
   characteristic-zero field `ℂ_[p]` (unique). Algebraic independence of a family includes
   injectivity of the family; for primes this is part of the claim and is true (distinct primes have
   ℚ-independent logs by the theorem itself).
6. **"In particular" (primes).** Family indexed by `{ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}` (infinite);
   `AlgebraicIndependent` for an infinite family means every finite subfamily is independent, as
   the source means. We write `log_p ι(ℓ)`; `ι(ℓ) = ℓ` anyway.
7. **Relations ideal.** The excerpt is cut after "over ι_p(\bar ℚ)"; we follow the brief: the kernel
   of `MvPolynomial.aeval L : ι(\bar ℚ)[X_1..X_s] → ℂ_p` equals the ideal generated by the
   polynomials `∑ c_i X_i`, `c ∈ ℚ^s`, with `∑ c_i L_i = 0`. Hypothesis `α_i ≠ 0` kept; no
   independence hypothesis. Contains the first claim as the case of trivial relations.
8. **Leopoldt.** Fundamental units: any `ε` satisfying `IsFundamentalSystem` (unique writing
   `ζ ∏ ε_j^{n_j}`); Mathlib's `Units.fundSystem` is one, so the hypothesis is satisfiable.
   `𝓞_F^× ⊗ ℚ_p ≅ ℚ_p^r` through `ε`. `F_v` and the logarithm on `∏ F_v`: via the embeddings
   `σ : F → ℂ_p`; `∏_{v∣p} F_v = F ⊗ ℚ_p → ℂ_p^{Hom(F,ℂ_p)}` is injective and `ℚ_p`-linear, and
   `σ ∘ log_{F_v} = log_p ∘ σ` (the series and normalization are preserved by continuous field
   embeddings), so injectivity of the map in (i) ⇔ `LinearIndependent ℚ_[p]` of the columns.
   "Rank": stated both as `finrank` of the `ℚ_p`-span (rank of the map; follows from injectivity)
   and as `Matrix.rank` over `ℂ_p` of `(log_p σ ε_j)` (the intro's form). The latter is equivalent
   to `ℚ_p`-injectivity by flat base change `F ⊗ ℂ_p ≅ ℂ_p^{Hom}`, so it adds nothing beyond the
   source. `r_1 + r_2 - 1` written as `nrRealPlaces + nrComplexPlaces - 1` (= `Units.rank F`).
   Note `log_p p = 0` is irrelevant here (units have norm 1).
9. **Gross–Kuz'min.** `p`-units = units of `𝓞_F[1/p]`, where `𝓞_F[1/p] = {x | ∃ n, p^n x ∈ 𝓞_F}`
   (localization of `𝓞_F` at powers of `p`, inside `F`). Places above `p`: classes of embeddings
   `F → ℂ_p` with equal induced absolute values. `N_{F_v/ℚ_p}(u) = ∏_{σ ↦ v} σ(u)` (product over
   the `ℚ_p`-embeddings of `F_v` in `ℂ_p`); we take `log_p` of that product, literally. The image of
   the `ℚ_p`-linear extension of the map on `𝓞_F[1/p]^× ⊗ ℚ_p` is the `ℚ_p`-span of the vectors
   for `p`-units; the target `ℚ_p^{S_p}` is identified with the `ℚ_p`-valued vectors in
   `ℂ_p^{S_p}`. The claim is set equality of that span with `{x ∈ ℚ_p^{S_p} | ∑_v x_v = 0}`; the
   inclusion ⊆ is the evident relation, ⊇ is the conjecture. Here `log_p p = 0` matters
   (`N_{F/ℚ}(u) = ±p^k`); our `logp` has it.
10. **Polynomial measure.** "Integer polynomial" = `MvPolynomial (Fin s) ℤ`; "total degree ≤ k" =
    `totalDegree ≤ k`; "coefficient height ≤ H" = all `|coeff| ≤ H`. `H` ranges over reals (for
    integer heights, real vs. natural `H` is equivalent since the bound is monotone in `H`).
    "For all sufficiently large H" = `∃ H₀, ∀ H ≥ H₀`. Quantifier order `∀ k ∃ C ∃ H₀ ∀ H ∀ A₀`,
    after fixing `ι, α` (so `C, H₀` depend on `L, k` only). We added the conjunct `A₀(L) ≠ 0`:
    with Mathlib's `logb 2 0 = 0` the inequality would be trivially true at a zero value, whereas
    the source's `-log₂ 0 = +∞` makes it false; so the conjunct is what the source means (and
    follows from the first claim). `-log₂|·|_p` uses `Real.logb 2` and `‖·‖`.
11. **Number-field version.** Coefficients in `\bar ℚ` (`MvPolynomial (Fin s) (AlgebraicClosure
    ℚ)`), all in one intermediate field `K` with `FiniteDimensional ℚ K` and `finrank ≤ r₀` (the
    `FiniteDimensional` hypothesis prevents the junk `finrank = 0` of an infinite extension),
    evaluated via `ι` (`eval₂ ι L`). Weil height: Mathlib's `NumberField.absMulHeight₁`, which is
    `mulHeight₁` in `ℚ(a)` (product over infinite places with multiplicities and finite places
    with `|·|_v = N(v)^{-ord_v}`) raised to `1/[ℚ(a):ℚ]` — the absolute multiplicative height,
    independent of the field containing `a`. `C, H₀` depend on `L, k, r₀` and are chosen before
    `K` and `A₀` (uniformity). Degree `≤ k` read as total degree. The source says `k ≥ 2` is fixed
    in the first paragraph; we keep `k ≥ 2` in the second as well.
12. **Left open by the source.** Whether "degree" in paragraph 2 means total degree (we assume yes);
    the base of `log` (`log₂`, stated); whether `H ≥ 1` (irrelevant for large `H`); the excerpt's
    second paragraph of `thm:padic-logarithms` and the formula in (ii) are truncated — completed
    from the brief and the surrounding prose (`∑_v log_p N_{F_v/ℚ_p}(u)`).
-/
