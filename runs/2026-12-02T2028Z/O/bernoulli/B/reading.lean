import Mathlib

open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ReaderB

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `G` is a weak gradient of `v` on the open set `U`: `v` and (the norm of) `G` are square
integrable on `U` and `∫_U v ∇φ = - ∫_U φ G` for every smooth `φ` with compact support inside `U`.
(All integrands are integrable here, since `v, G ∈ L²(U)` with `U` bounded in our uses and `φ`
bounded, so Bochner integrals are not junk. Square integrability is stated on `U` itself.) -/
def HasWeakGrad {d : ℕ} (U : Set (E d)) (v : E d → ℝ) (G : E d → E d) : Prop :=
  MemLp v 2 (volume.restrict U) ∧ MemLp G 2 (volume.restrict U) ∧
  ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, v x • gradient φ x = - ∫ x in U, φ x • G x

/-- `v ∈ H¹(B)` with weak gradient `G` (on a ball, or any bounded open set). -/
def IsH1 {d : ℕ} (B : Set (E d)) (v : E d → ℝ) (G : E d → E d) : Prop :=
  IsOpen B ∧ HasWeakGrad B v G

/-- `w ∈ H¹₀(B)` with weak gradient `Gw`: `w ∈ H¹(B)` and `w` is the `H¹(B)`-limit of smooth
functions whose supports are compact subsets of `B` (closure of `C_c^∞(B)` in `H¹(B)`; this is the
zero-trace condition). Convergence is in `L²` for the function and for the gradient, written with
lower integrals in `ℝ≥0∞` (no junk). -/
def IsH10 {d : ℕ} (B : Set (E d)) (w : E d → ℝ) (Gw : E d → E d) : Prop :=
  IsH1 B w Gw ∧
  ∃ φ : ℕ → E d → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ B) ∧
    Tendsto (fun k => ∫⁻ x in B, (ENNReal.ofReal (‖φ k x - w x‖ ^ 2) +
        ENNReal.ofReal (‖gradient (φ k) x - Gw x‖ ^ 2))) atTop (𝓝 0)

/-- The Bernoulli energy `J(v;B) = ∫_B (|∇v|² + 1_{v>0})` as an element of `ℝ≥0∞` (lower
integral of an a.e.-measurable nonnegative function: no junk), given a gradient `G` of `v`. -/
noncomputable def J {d : ℕ} (v : E d → ℝ) (G : E d → E d) (B : Set (E d)) : ℝ≥0∞ :=
  ∫⁻ x in B, (ENNReal.ofReal (‖G x‖ ^ 2) + Set.indicator {y | 0 < v y} (fun _ => (1 : ℝ≥0∞)) x)

/-- `u` is a nonnegative local minimizer of the one-phase Bernoulli energy in the open set `D`
(with gradient `G`): `u ≥ 0` a.e.; `u ∈ H¹` on every ball compactly contained in `D`; and
`J(u;B) ≤ J(v;B)` for every such ball `B` and every a.e. nonnegative `v ∈ H¹(B)` with
`v - u ∈ H¹₀(B)`. -/
def IsLocalMin {d : ℕ} (D : Set (E d)) (u : E d → ℝ) (G : E d → E d) : Prop :=
  IsOpen D ∧ (∀ᵐ x ∂(volume.restrict D), 0 ≤ u x) ∧
  (∀ x r, 0 < r → closedBall x r ⊆ D → IsH1 (ball x r) u G) ∧
  ∀ x r, 0 < r → closedBall x r ⊆ D →
    ∀ (v : E d → ℝ) (Gv : E d → E d),
      (∀ᵐ y ∂(volume.restrict (ball x r)), 0 ≤ v y) → IsH1 (ball x r) v Gv →
      IsH10 (ball x r) (v - u) (Gv - G) →
      J u G (ball x r) ≤ J v Gv (ball x r)

/-- Global minimizer: the local-minimizer comparison on every ball of `ℝ^d` (every ball is
compactly contained in `D = univ`), with `u ∈ H¹_loc(ℝ^d)`. -/
def IsGlobalMin {d : ℕ} (u : E d → ℝ) (G : E d → E d) : Prop :=
  IsLocalMin Set.univ u G

/-- One-homogeneity: for every `r > 0`, `u (r x) = r u (x)` for almost every `x`. -/
def IsOneHomogeneous {d : ℕ} (u : E d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x : E d, u (r • x) = r * u x

/-- Nonzero: not almost everywhere zero. -/
def IsNonzero {d : ℕ} (u : E d → ℝ) : Prop := ¬ ∀ᵐ x : E d, u x = 0

/-- Flat: `u (x) = (x · e)₊` with `|e| = 1`, for almost every `x`. -/
def IsFlat {d : ℕ} (u : E d → ℝ) : Prop :=
  ∃ e : E d, ‖e‖ = 1 ∧ ∀ᵐ x : E d, u x = max (inner ℝ e x) 0

/-- Dimension `d` contains a nonzero, nonflat, one-homogeneous global minimizer. -/
def HasNonflatCone (d : ℕ) : Prop :=
  ∃ (u : E d → ℝ) (G : E d → E d), IsGlobalMin u G ∧ IsOneHomogeneous u ∧ IsNonzero u ∧ ¬ IsFlat u

/-- `n` is `d_*`: the least dimension `d ≥ 1` containing a nonzero nonflat one-homogeneous global
minimizer. -/
def IsDStar (n : ℕ) : Prop := IsLeast {d : ℕ | 1 ≤ d ∧ HasNonflatCone d} n

/-- Theorem 1.1, first sentence. -/
theorem readingFlat (d : ℕ) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (u : E d → ℝ) (G : E d → E d)
    (hmin : IsGlobalMin u G) (hhom : IsOneHomogeneous u) (hnz : IsNonzero u) : IsFlat u := by
  sorry

/-- Theorem 1.1, second sentence: a nonzero, nonflat, one-homogeneous global minimizer in `ℝ⁷`. -/
theorem readingNonflat7 :
    ∃ (u : E 7 → ℝ) (G : E 7 → E 7), IsGlobalMin u G ∧ IsOneHomogeneous u ∧ IsNonzero u ∧
      ¬ IsFlat u := by
  sorry

/-- Theorem 1.1, "consequently": `d_* = 7`. -/
theorem readingDStar : IsDStar 7 := by
  sorry

/-- Free boundary points of `u` in `D`: zeros of `u` in the closure of the positivity set. -/
def freeBoundary {n : ℕ} (D : Set (E n)) (u : E n → ℝ) : Set (E n) :=
  {x₀ | x₀ ∈ D ∧ u x₀ = 0 ∧ x₀ ∈ closure {y | 0 < u y}}

/-- `v` is a blowup of `u` at `x₀`: a locally uniform limit of `x ↦ u (x₀ + r_k x) / r_k` along
radii `r_k > 0` tending to `0`. -/
def IsBlowup {n : ℕ} (u : E n → ℝ) (x₀ : E n) (v : E n → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly (fun k x => u (x₀ + r k • x) / r k) v atTop

/-- `x₀` is a regular point: one blowup is a flat solution `x ↦ (x·e)₊`, `|e| = 1` (pointwise,
as blowups are continuous functions). -/
def IsRegular {n : ℕ} (D : Set (E n)) (u : E n → ℝ) (x₀ : E n) : Prop :=
  x₀ ∈ freeBoundary D u ∧
    ∃ v : E n → ℝ, IsBlowup u x₀ v ∧ ∃ e : E n, ‖e‖ = 1 ∧ ∀ x, v x = max (inner ℝ e x) 0

/-- The singular set: free boundary points that are not regular. -/
def Sing {n : ℕ} (D : Set (E n)) (u : E n → ℝ) : Set (E n) :=
  {x₀ | x₀ ∈ freeBoundary D u ∧ ¬ IsRegular D u x₀}

/-- The free boundary is smooth near `x₀`: inside a ball it is the zero set of a smooth function
with nowhere vanishing derivative. -/
def FBSmoothNear {n : ℕ} (D : Set (E n)) (u : E n → ℝ) (x₀ : E n) : Prop :=
  ∃ r > 0, ∃ ψ : E n → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y ∈ ball x₀ r, fderiv ℝ ψ y ≠ 0) ∧
    freeBoundary D u ∩ ball x₀ r = {y ∈ ball x₀ r | ψ y = 0}

/-- Corollary, smoothness: the free boundary is smooth near every free boundary point outside
`Sing(u)`. (`u` is taken continuous on `D`, the continuous representative.) -/
theorem readingSmoothOutsideSing (n : ℕ) (hn : 2 ≤ n) (D : Set (E n)) (u : E n → ℝ)
    (G : E n → E n) (hmin : IsLocalMin D u G) (hcont : ContinuousOn u D) :
    ∀ x₀ ∈ freeBoundary D u \ Sing D u, FBSmoothNear D u x₀ := by
  sorry

/-- Corollary, no singular points for `n ≤ 6`. -/
theorem readingNoSingular (n : ℕ) (hn : 2 ≤ n) (hn6 : n ≤ 6) (D : Set (E n)) (u : E n → ℝ)
    (G : E n → E n) (hmin : IsLocalMin D u G) (hcont : ContinuousOn u D) :
    Sing D u = ∅ := by
  sorry

/-- Corollary, `n = 7`: the singular set is locally finite (finite in every compact subset of
`D`). -/
theorem readingSing7 (D : Set (E 7)) (u : E 7 → ℝ) (G : E 7 → E 7)
    (hmin : IsLocalMin D u G) (hcont : ContinuousOn u D) :
    ∀ K : Set (E 7), IsCompact K → K ⊆ D → (Sing D u ∩ K).Finite := by
  sorry

/-- Corollary, `n ≥ 7`: `dim_H Sing(u) ≤ n - 7` (natural subtraction is honest as `7 ≤ n`). -/
theorem readingSingDim (n : ℕ) (hn : 7 ≤ n) (D : Set (E n)) (u : E n → ℝ) (G : E n → E n)
    (hmin : IsLocalMin D u G) (hcont : ContinuousOn u D) :
    dimH (Sing D u) ≤ ((n - 7 : ℕ) : ℝ≥0∞) := by
  sorry

/-- Corollary, sharpness: for each `n ≥ 7` some (continuous, nonnegative) global minimizer has
`dim_H Sing(u) = n - 7`. -/
theorem readingSingSharp (n : ℕ) (hn : 7 ≤ n) :
    ∃ (u : E n → ℝ) (G : E n → E n), IsGlobalMin u G ∧ Continuous u ∧
      dimH (Sing Set.univ u) = ((n - 7 : ℕ) : ℝ≥0∞) := by
  sorry

/-
AMBIGUITIES AND CHOICES

* Sobolev spaces: functions are honest functions `E d → ℝ` (not `Lp` classes); every statement
  about them is almost-everywhere (nonnegativity, homogeneity, flatness, "nonzero"), so the a.e.
  ambiguity is explicit rather than hidden. Weak gradient `G : E d → E d` is carried as data and
  defined by the integration-by-parts identity against smooth compactly supported test functions
  (with `gradient φ`, honest because `φ` is smooth). Bochner integrals there are of integrable
  functions: `v, G ∈ L²(U)`, `φ` bounded with compact support, hence integrable, no junk.
  `IsH1` requires `L²` integrability of `v` and `G` on the (bounded, open) ball.
* `H¹_loc(ℝ^d)`: `IsH1 (ball x r) u G` for all balls, with one global `G`; weak gradients are
  a.e. unique, so a single `G` for all balls is no loss. The same `G` is used in all competitor
  comparisons; `J` takes any representative of the gradient (value independent a.e.).
* `H¹₀(B)`: closure of `C_c^∞(B)` in `H¹(B)` (lower-integral convergence in `ℝ≥0∞`);
  "`v - u ∈ H¹₀(B)`" is `IsH10 B (v - u) (Gv - G)`.
* Energy `J` in `ℝ≥0∞` (so possibly `⊤` is fine, not junk: it only occurs for non-`H¹`
  functions, excluded by hypotheses). The comparison `J u ≤ J v` is `ℝ≥0∞`.
* Global minimizer = local minimizer in `D = univ` (ball compactly contained in `ℝ^d` = every ball).
  Local minimizer: "same comparison on every ball compactly contained in `D`", read as
  `closedBall x r ⊆ D`. Nonnegativity of competitors: a.e. on the ball (competitors are `H¹`).
* One-homogeneous: `∀ r > 0, ∀ᵐ x, u (r x) = r u x` (null set depends on `r`).
* Flat: a.e. equality with `(x·e)₊`, `|e| = 1`. Nonzero: not a.e. zero.
* "Nonflat" in the second sentence of Theorem 1.1: the literal reading (just not flat) would be
  trivially satisfied by `u = 0`, which is a global minimizer (energy `0`) and is not of the form
  `(x·e)₊`. I read it, as the definition of `d_*` says, as nonzero and nonflat. `d_* = 7` is
  `IsLeast {d | 1 ≤ d ∧ HasNonflatCone d} 7`, avoiding `sInf` of a possibly empty set; it
  includes the existence claim in `ℝ⁷` and the absence for `1 ≤ d ≤ 6`.
* Corollary: blowups need pointwise values, so `u` is assumed continuous on `D` (local minimizers
  have a locally Lipschitz representative; this is not stated in the excerpt). A blowup is a
  locally uniform limit along a sequence `r_k → 0+` (functions are defined on all `E n`, junk
  outside `D` is irrelevant for large `k` on compact sets when `x₀ ∈ D`, `D` open). Free boundary
  points: `x₀ ∈ D`, `u x₀ = 0`, `x₀` in the closure of `{u > 0}` (the text says "interior free
  boundary"; this is it). Regular: some blowup is flat (pointwise); singular: free boundary
  point not regular. "Smooth": locally a smooth level set `ψ = 0` with `dψ ≠ 0` (a smooth
  hypersurface). `n ≥ 2` as in the Corollary. "Locally finite": finite intersection with every
  compact subset of `D`. Dimension bound `n - 7` as a natural number cast into `ℝ≥0∞`
  (`7 ≤ n`, so honest); `dimH ∅ = 0`. Sharpness: existence of a continuous global minimizer with
  equality; (the text says "a global minimizer attains this bound").
* No `deriv/fderiv` of non-differentiable maps: `fderiv ψ`, `gradient φ` only of smooth maps.
-/

end ReaderB
