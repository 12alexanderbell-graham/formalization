import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of cotype, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/cotype/A/reading.lean

/-!
# Blind reading A of O81: the cotype–cotype conjecture under the approximation property

The approximation property, Rademacher cotype constants, the Rademacher projection and
`K`-convexity for real Banach spaces, and the main theorem (`thm:main`) of the introduction.
-/

namespace ReaderA

noncomputable section

/-- The approximation property: for every compact `M ⊆ X` and `δ > 0` there is a bounded
finite-rank linear map `S : X → X` with `sup_{x∈M} ‖Sx - x‖ < δ` (stated as: some `c < δ`
bounds `‖Sx - x‖` on `M`, avoiding a supremum). -/
def HasApproximationProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ M : Set X, IsCompact M → ∀ δ : ℝ, 0 < δ →
    ∃ S : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range (S : X →ₗ[ℝ] X)) ∧
      ∃ c < δ, ∀ x ∈ M, ‖S x - x‖ ≤ c

/-- The bounded approximation property (defined in the text; not used in the theorem). -/
def HasBoundedApproximationProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop :=
  ∃ lam : ℝ, ∀ M : Set X, IsCompact M → ∀ δ : ℝ, 0 < δ →
    ∃ S : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range (S : X →ₗ[ℝ] X)) ∧ ‖S‖ ≤ lam ∧
      ∃ c < δ, ∀ x ∈ M, ‖S x - x‖ ≤ c

/-- A uniform sign `ε_i ∈ {-1, 1}`, encoded by a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Expectation over `s` independent uniform signs: `𝔼_ε F(ε) = 2^{-s} ∑_{ε ∈ {±1}^s} F(ε)`. -/
def signExpect (s : ℕ) (F : (Fin s → Bool) → ℝ) : ℝ :=
  (∑ ε : Fin s → Bool, F ε) / 2 ^ s

/-- The constant `C` works in the cotype-`q` inequality for `Y`:
`(∑ ‖y_i‖^q)^{1/q} ≤ C (𝔼_ε ‖∑ ε_i y_i‖²)^{1/2}` for every finite family `y_1, …, y_s`. -/
def CotypeIneq (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q C : ℝ) : Prop :=
  ∀ (s : ℕ) (y : Fin s → Y),
    (∑ i, ‖y i‖ ^ q) ^ (1 / q) ≤
      C * Real.sqrt (signExpect s fun ε => ‖∑ i, sgn (ε i) • y i‖ ^ 2)

/-- `C_q(Y) < ∞`: some finite constant satisfies the cotype-`q` inequality (the least such
constant `C_q(Y)` is then finite). -/
def CotypeFinite (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : ℝ) : Prop :=
  ∃ C : ℝ, CotypeIneq Y q C

/-- The Rademacher projection on `X`-valued functions on the sign cube `{-1,1}^s`:
`(ℛ_s f)(ε) = ∑_i ε_i 𝔼_η[η_i f(η)]`. -/
def radProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℕ)
    (f : (Fin s → Bool) → X) : (Fin s → Bool) → X :=
  fun ε => ∑ i, sgn (ε i) • ((2 ^ s : ℝ)⁻¹ • ∑ η : Fin s → Bool, sgn (η i) • f η)

/-- The norm of `L_2({-1,1}^s; X)` for the uniform probability measure:
`‖f‖ = (𝔼_η ‖f(η)‖²)^{1/2}`. -/
def l2Norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℕ)
    (f : (Fin s → Bool) → X) : ℝ :=
  Real.sqrt (signExpect s fun η => ‖f η‖ ^ 2)

/-- `K`-convexity, `K(X) = sup_{s ≥ 1} ‖ℛ_s : L_2 → L_2‖ < ∞`: one finite constant bounds the
operator norms of all `ℛ_s`, `s ≥ 1`. -/
def KConvex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ K : ℝ, ∀ s : ℕ, 1 ≤ s → ∀ f : (Fin s → Bool) → X,
    l2Norm s (radProj s f) ≤ K * l2Norm s f

/-- Theorem 1.1 (`thm:main`). A nonzero real Banach space with the approximation property is
`K`-convex iff `C_q(X) < ∞` and `C_r(X*) < ∞` for some `q, r ∈ [2, ∞)`. -/
theorem reading_thm_main (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] (hAP : HasApproximationProperty X) :
    KConvex X ↔
      (∃ q : ℝ, 2 ≤ q ∧ CotypeFinite X q) ∧
      (∃ r : ℝ, 2 ≤ r ∧ CotypeFinite (StrongDual ℝ X) r) := sorry

/-- The forward implication of Theorem 1.1, for every real Banach space, without an
approximation hypothesis. -/
theorem reading_thm_main_forward (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hK : KConvex X) :
    (∃ q : ℝ, 2 ≤ q ∧ CotypeFinite X q) ∧
      (∃ r : ℝ, 2 ≤ r ∧ CotypeFinite (StrongDual ℝ X) r) := sorry

end

end ReaderA

/-
Ambiguities and choices.

* Spaces. Real normed spaces with `CompleteSpace` (Banach). "Nonzero" is `Nontrivial X`. The
  dual `X*` is `StrongDual ℝ X = X →L[ℝ] ℝ` with the operator norm (a Banach space).
* Approximation property. "Bounded finite-rank linear map" is a continuous linear map whose
  range is finite-dimensional. "`sup_{x∈M} ‖Sx - x‖ < δ`" is rendered as "there is `c < δ`
  with `‖Sx - x‖ ≤ c` on `M`", which is equivalent for every `M` (for nonempty compact `M` the
  sup is attained; for empty `M` both sides are trivially true) and avoids `sSup` of a possibly
  empty set. No uniform bound on `‖S‖` (that is the BAP, defined separately and unused).
* Cotype. `C_q(Y)` is "the least constant"; rather than defining it with `sInf` (junk on an
  empty set), `C_q(Y) < ∞` is stated as existence of a real constant for which the inequality
  holds for all finite families (`s : ℕ`, including `s = 0`, which is trivial). This is
  equivalent: the least constant is finite iff some finite constant works. `q` is real with
  `2 ≤ q`, `q < ∞` automatic. `(∑ ‖y_i‖^q)^{1/q}` is `Real.rpow` of a nonnegative base with
  `q ≥ 2 > 0`, so no junk; the square-root side is `Real.sqrt` of a nonnegative average.
  "Finite Rademacher cotype if `C_q < ∞` for some finite `q`" is the existential over `q ≥ 2`
  in the theorem (the text only defines `C_q` for `2 ≤ q < ∞`).
* Signs and averages. `{-1,1}^s` is encoded as `Fin s → Bool` with `sgn`; `𝔼` is the average
  over the `2^s` points (uniform probability measure), dividing by `2^s ≠ 0`.
* Rademacher projection. `ℛ_s` is defined on all functions `{-1,1}^s → X`; every such function
  is in `L_2` of the uniform probability measure on the finite cube, and the `L_2` norm is
  written explicitly as `(𝔼 ‖f‖²)^{1/2}` instead of via Mathlib's `Lp` (equivalent on a finite
  probability space with all points of positive mass).
* `K(X)`. `K(X) = sup_{s ≥ 1} ‖ℛ_s‖ < ∞` is stated as existence of one real `K` with
  `‖ℛ_s f‖ ≤ K ‖f‖` for all `s ≥ 1` and all `f`; this is equivalent (the operator norm is the
  least such constant for each `s`) and avoids `iSup` of a possibly unbounded family.
* Main theorem. Both directions under AP and `Nontrivial X`, with independent exponents `q`,
  `r` (they "may differ"). The sentence "the forward implication holds for every real Banach
  space, without an approximation hypothesis" is the separate theorem
  `reading_thm_main_forward`, with neither AP nor nontriviality assumed.
-/

-- ===== reader B: runs/2026-12-02T0428Z/O/cotype/B/reading.lean

namespace ReaderB

open scoped BigOperators

/-! Reading of "The cotype-cotype conjecture under the approximation property", Theorem 1.1. -/

/-- Approximation property: for every compact `M` and `δ > 0` there is a bounded finite-rank
linear `S : X → X` with `‖S x - x‖ < δ` on `M`. -/
def HasAP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ M : Set X, IsCompact M → ∀ δ : ℝ, 0 < δ →
    ∃ S : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range (S : X →ₗ[ℝ] X)) ∧ ∀ x ∈ M, ‖S x - x‖ < δ

/-- A sign `±1` for a `Bool`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Expectation over the uniform measure on the sign cube `{-1,1}^s`, as a finite average. -/
noncomputable def cubeE {s : ℕ} (g : (Fin s → Bool) → ℝ) : ℝ :=
  (Fintype.card (Fin s → Bool) : ℝ)⁻¹ * ∑ e : Fin s → Bool, g e

/-- `C` is a constant for Rademacher cotype `q` of `Y`: for every finite family
`(∑ ‖y i‖^q)^(1/q) ≤ C (E ‖∑ ε_i y_i‖²)^(1/2)`. -/
def IsCotypeConst (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q C : ℝ) : Prop :=
  ∀ (s : ℕ) (y : Fin s → Y),
    (∑ i, ‖y i‖ ^ q) ^ (1 / q) ≤ C * (cubeE (fun e => ‖∑ i, sgn (e i) • y i‖ ^ (2 : ℕ))) ^ (1 / (2 : ℝ))

/-- `C_q(Y) < ∞` for some finite `q ≥ 2`. -/
def HasFiniteCotype (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ q : ℝ, 2 ≤ q ∧ ∃ C : ℝ, IsCotypeConst Y q C

/-- Discrete `L₂` norm on the sign cube with uniform probability measure. -/
noncomputable def l2 {X : Type*} [NormedAddCommGroup X] {s : ℕ} (f : (Fin s → Bool) → X) : ℝ :=
  (cubeE (fun e => ‖f e‖ ^ (2 : ℕ))) ^ (1 / (2 : ℝ))

/-- Rademacher projection `(R_s f)(ε) = ∑ ε_i E_η[η_i f(η)]`. -/
noncomputable def radProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    (f : (Fin s → Bool) → X) : (Fin s → Bool) → X :=
  fun e => ∑ i : Fin s, sgn (e i) •
    ((Fintype.card (Fin s → Bool) : ℝ)⁻¹ • ∑ η : Fin s → Bool, sgn (η i) • f η)

/-- `K(X) < ∞`: the operator norms of all `R_s` on `L₂({-1,1}^s; X)` are bounded by one `K`. -/
def IsKConvex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ K : ℝ, ∀ (s : ℕ) (f : (Fin s → Bool) → X), l2 (radProj f) ≤ K * l2 f

/-- Theorem 1.1, both directions, under AP, for nonzero real Banach spaces. -/
theorem readingMain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Nontrivial X] (hAP : HasAP X) :
    IsKConvex X ↔ (HasFiniteCotype X ∧ HasFiniteCotype (StrongDual ℝ X)) := sorry

/-- The forward implication holds for every real Banach space, no approximation hypothesis. -/
theorem readingForward (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsKConvex X → (HasFiniteCotype X ∧ HasFiniteCotype (StrongDual ℝ X)) := sorry

/-
Ambiguities and choices.
* Real scalars only; `StrongDual ℝ X` is the continuous dual with the operator norm.
* "Nonzero" is `[Nontrivial X]`; `readingForward` has no such hypothesis (the zero space is
  K-convex and has all cotypes, so it is true there too).
* AP: `sup_{x in M} ‖Sx-x‖ < δ` is written `∀ x ∈ M, ‖Sx-x‖ < δ`; for compact `M` these agree
  (the sup is attained), and this avoids `sSup` of an empty set. Finite rank is
  `FiniteDimensional` of the range. Norms of the `S` are unrestricted.
* Sign cube: `Fin s → Bool` with `sgn true = 1`, `sgn false = -1`; expectation is the finite
  average `(2^s)⁻¹ ∑`, so no integrals or measures (no non-integrable junk). The
  inverse of the cardinality is of a positive number.
* `C_q(Y)` is a least constant, defined by `sInf`; to avoid `sInf` of an empty or unbounded set I
  state finiteness as existence of a constant `C` with the inequality (`IsCotypeConst`).
  `C_q(Y) < ∞` iff such a real `C` exists. All `s : ℕ` allowed (s = 0 is trivial: both sides 0).
  Real power `rpow` is applied only to nonnegative bases (norm powers, sums of them,
  a mean of squares), with `q ≥ 2` so `1/q` is defined; the 2nd moment uses the square `^2`
  (natural power) then `^(1/2)` on a nonnegative base.
* `q, r ∈ [2,∞)` are reals with `2 ≤ q`; the two exponents are independent (separate
  existentials in `HasFiniteCotype`, one per space).
* K-convexity: `K(X) = sup_s ‖R_s‖` is not formed (sup of an unbounded set). `IsKConvex` says
  some single real `K` bounds `‖R_s f‖₂ ≤ K ‖f‖₂` for all `s` and all `f`; this is equivalent to
  `K(X) < ∞` since the operator norm is the least such constant. `L₂({-1,1}^s;X)` is the space of
  all functions on the finite cube (all are measurable and square-integrable) with the uniform
  probability measure, so `l2` is the plain average. `s ≥ 1` in the paper; `s = 0` gives
  `R_0 f = 0`, harmless. `radProj` rescales by the cardinality inverse, uses `Bool` signs.
* No completeness is used in the statement beyond `[CompleteSpace X]` as "Banach".
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0428Z/O/cotype/C/reading.lean

/-!
Reader C, family cotype (O81). The ordinary approximation property, Rademacher cotype C_q,
the Rademacher projection on the sign cube, K-convexity, and Theorem 1.1 with the
no-approximation forward implication, as readings. All spaces are real.
-/

namespace ReaderC

/-- Ordinary approximation property: for every compact `M` and every `δ > 0` there is a bounded
finite-rank linear `S : X → X` with `sup_{x∈M} ‖Sx - x‖ < δ`. Finite rank is the finite-dimensionality
of the range; boundedness is continuity (`X →L[ℝ] X`). The sup is written as "for every `x ∈ M`,
`‖Sx - x‖ < δ`", which is equivalent because `M` is compact and `x ↦ ‖Sx - x‖` is continuous,
so the sup is attained. -/
def HasAP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ M : Set X, IsCompact M → ∀ δ : ℝ, 0 < δ →
    ∃ S : X →L[ℝ] X,
      Module.Finite ℝ (LinearMap.range (S : X →ₗ[ℝ] X)) ∧ ∀ x ∈ M, ‖S x - x‖ < δ

/-- The sign `±1` attached to a Boolean coordinate (`true ↦ 1`, `false ↦ -1`). -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform average over the sign cube `{±1}^s`, identified with `(Fin s → Bool)`, for a
vector-valued function: `E_ε F = 2^{-s} Σ_ε F(ε)`. -/
noncomputable def cubeAvg {s : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (F : (Fin s → Bool) → Y) : Y :=
  ((Fintype.card (Fin s → Bool) : ℝ))⁻¹ • ∑ b, F b

/-- The cotype inequality with constant `C` at exponent `q`: for every finite family `y_1..y_s`,
`(Σ ‖y_i‖^q)^{1/q} ≤ C (E ‖Σ ε_i y_i‖²)^{1/2}` with `ε` uniform signs. -/
noncomputable def CotypeIneq (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q C : ℝ) : Prop :=
  ∀ (s : ℕ) (y : Fin s → Y),
    (∑ i, ‖y i‖ ^ q) ^ (1 / q) ≤
      C * Real.sqrt (cubeAvg (s := s) (fun b => ‖∑ i, sgnB (b i) • y i‖ ^ 2))

/-- `C_q(Y) < ∞`: the Rademacher cotype `q` constant is finite. The least constant `C_q(Y)`
is not used (its `sInf` is junk when the set is empty); instead finiteness is stated directly as
existence of a constant in `CotypeIneq`, which is equivalent to `C_q(Y) < ∞`. -/
def HasFiniteCotype (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : ℝ) : Prop :=
  ∃ C : ℝ, CotypeIneq Y q C

/-- The Rademacher projection on `X`-valued functions on the sign cube:
`(Rad_s f)(ε) = Σ_i ε_i E_η[η_i f(η)]`. -/
noncomputable def radProj {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    (f : (Fin s → Bool) → X) : (Fin s → Bool) → X :=
  fun e => ∑ i, sgnB (e i) • cubeAvg (s := s) (fun η => sgnB (η i) • f η)

/-- The `L_2` norm on the sign cube with uniform probability measure:
`‖f‖_2 = (E ‖f‖²)^{1/2}`. -/
noncomputable def L2norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}
    (f : (Fin s → Bool) → X) : ℝ :=
  Real.sqrt (cubeAvg (s := s) (fun η => ‖f η‖ ^ 2))

/-- `K(X) < ∞` (K-convexity). `K(X) = sup_s ‖Rad_s‖_{L_2 → L_2}` is finite exactly when there is
one `K` bounding every `‖Rad_s f‖_2 ≤ K ‖f‖_2`, which is how finiteness is stated. -/
def KConvex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ K : ℝ, ∀ (s : ℕ) (f : (Fin s → Bool) → X), L2norm (radProj f) ≤ K * L2norm f

/-- Theorem 1.1 (O81). For a nonzero real Banach space with the ordinary approximation property:
`X` is K-convex iff `C_q(X) < ∞` and `C_r(X*) < ∞` for some `q, r ∈ [2, ∞)`, with `q` and `r`
possibly different. -/
theorem reading_O81_thm11 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] (hAP : HasAP X) :
    KConvex X ↔
      ∃ q r : ℝ, 2 ≤ q ∧ 2 ≤ r ∧
        HasFiniteCotype X q ∧ HasFiniteCotype (StrongDual ℝ X) r := sorry

/-- The sentence "the forward implication holds for every real Banach space, without an
approximation hypothesis": a K-convex real Banach space has finite Rademacher cotype `q`
and its dual has finite Rademacher cotype `r`, for some `q, r ∈ [2, ∞)`. No nonzero or AP
hypothesis is assumed. -/
theorem reading_O81_forward_no_AP (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    KConvex X →
      ∃ q r : ℝ, 2 ≤ q ∧ 2 ≤ r ∧
        HasFiniteCotype X q ∧ HasFiniteCotype (StrongDual ℝ X) r := sorry

/-!
Comments on ambiguities and choices (O81).

1. Approximation property: the text's AP is "for every compact M and δ > 0 there is a bounded
   finite-rank S with sup_{x∈M} ‖Sx - x‖ < δ" (no uniform bound on `‖S‖`). We take "bounded" as
   continuity (`X →L[ℝ] X`) and "finite rank" as `Module.Finite` on the range. The sup is
   stated pointwise ("for every x ∈ M"); this is equivalent since `M` is compact and the
   function is continuous, so the supremum is attained. The empty-`M` case is consistent.
   The bounded approximation property (common bound `λ`) is not formalized, since the brief asks
   only for AP.

2. Rademacher cotype: `C_q(Y)` is defined in the text as a least constant. We do not use
   `sInf` (junk for an empty set). Instead `HasFiniteCotype Y q` says some constant `C` works
   in `CotypeIneq`, which is exactly `C_q(Y) < ∞`. The value of `C_q` is not formalized.

3. Exponent range: "for some finite q" is read as `q ∈ [2, ∞)`, i.e. a real `q` with `2 ≤ q`.
   Real numbers are finite, so no separate `q < ∞` conjunct is stated. `q` and `r` are real.

4. Expectation over signs: the uniform average over `{±1}^s` is a finite sum divided by
   `2^s` (`Fintype.card`), identified with `Fin s → Bool` via `sgnB`. No measure theory is needed.
   The empty family (`s = 0`) gives `E = 1` for the single empty sign vector, which is consistent.

5. Powers and roots: `‖y_i‖^q` is a real power with real exponent `q ≥ 2`, and `(...)^{1/q}` is a
   real power of a nonnegative base (`Real.rpow` on nonnegative bases is not junk here).
   `Real.sqrt` is applied to a nonnegative average of squares.

6. Rademacher projection: `(Rad_s f)(ε) = Σ_i ε_i E_η[η_i f(η)]` is defined on all `X`-valued
   functions on the cube, which are automatically in `L_2` because the cube is finite.

7. K-convexity: `K(X) = sup_s ‖Rad_s‖` is the operator norm from `L_2` to `L_2` with the
   uniform probability. `K(X) < ∞` is stated as `∃ K, ∀ s, ∀ f, ‖Rad f‖_2 ≤ K‖f‖_2`. This is
   equivalent, since the operator norm is the least such `K` and `sup_s` of the norms is finite
   iff a uniform bound exists. The zero function gives `0 ≤ K * 0`, and `Nontrivial` is not
   needed for the definition.

8. Dual: `X*` is `StrongDual ℝ X`, the continuous dual, with its operator norm.

9. Nonzero hypothesis: the iff theorem assumes `Nontrivial X` as the text does. The forward
   statement is stated for every real Banach space (no `Nontrivial`, no AP), matching the text.

10. "Real Banach space": `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`.

11. No decimals or fractions appear in any module doc.
-/

end ReaderC
