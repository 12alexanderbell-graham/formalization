import Mathlib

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
