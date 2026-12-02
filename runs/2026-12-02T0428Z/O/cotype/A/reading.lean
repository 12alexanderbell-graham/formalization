import Mathlib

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
