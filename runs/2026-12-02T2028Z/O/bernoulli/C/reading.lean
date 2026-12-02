import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

/-!
Reading of the one-phase Bernoulli critical-dimension paper (one excerpt). Definitions are written
from the text; each claim is a theorem whose proof is `sorry`.
-/

/-- Euclidean space `ℝ^n`, with its Lebesgue measure `volume`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `B` is a ball: an open ball `Metric.ball c r` with `r > 0`. -/
def IsBall {n : ℕ} (B : Set (Rn n)) : Prop :=
  ∃ (c : Rn n) (r : ℝ), 0 < r ∧ B = Metric.ball c r

/-- `G` is a weak gradient of `u` on the open set `B`: `G` is square integrable on `B` and
`∫_B u ∂_e φ = - ∫_B ⟪G, e⟫ φ` for every smooth compactly supported `φ` with support in `B` and
every direction `e`. Integrals are Bochner integrals over `B`; they are well-defined here because
`u` and `G` are in `L²(B)` and `B` has finite measure (a ball). `G` is a representative: any
two weak gradients agree almost everywhere. -/
def IsWeakGradientOn {n : ℕ} (B : Set (Rn n)) (u : Rn n → ℝ) (G : Rn n → Rn n) : Prop :=
  MemLp G 2 (volume.restrict B) ∧
  ∀ φ : Rn n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ e : Rn n, ∫ x in B, u x * fderiv ℝ φ x e = -∫ x in B, inner ℝ (G x) e * φ x

/-- `u ∈ H¹(B)`: `u ∈ L²(B)` and `u` has a weak gradient in `L²(B)`. -/
def IsH1 {n : ℕ} (B : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict B) ∧ ∃ G : Rn n → Rn n, IsWeakGradientOn B u G

/-- `w ∈ H¹₀(B)`: `w ∈ H¹(B)` and `w` is an `H¹(B)`-limit of smooth compactly supported functions
with support in `B` (the closure of `C_c^∞(B)` in `H¹(B)`, with the squared norm
`∫_B (|φ - w|² + |∇φ - G|²)` for a weak gradient `G` of `w`). -/
def IsH10 {n : ℕ} (B : Set (Rn n)) (w : Rn n → ℝ) : Prop :=
  IsH1 B w ∧
  ∃ φ : ℕ → Rn n → ℝ,
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k) ∧ tsupport (φ k) ⊆ B) ∧
    ∃ G : Rn n → Rn n, IsWeakGradientOn B w G ∧
      Tendsto (fun k => ∫⁻ x in B,
        (ENNReal.ofReal ((φ k x - w x) ^ 2) + ENNReal.ofReal (‖gradient (φ k) x - G x‖ ^ 2)))
        atTop (𝓝 0)

/-- The one-phase Bernoulli energy `J(v; B) = ∫_B (|∇v|² + 1_{v > 0})`, with the gradient `G`
supplied as a weak gradient of `v`. Lower Lebesgue integral in `ℝ≥0∞`: no junk values. -/
noncomputable def bernEnergy {n : ℕ} (v : Rn n → ℝ) (G : Rn n → Rn n) (B : Set (Rn n)) : ℝ≥0∞ :=
  ∫⁻ x in B, (ENNReal.ofReal (‖G x‖ ^ 2) + {x | 0 < v x}.indicator (fun _ => (1 : ℝ≥0∞)) x)

/-- Local minimizer in the open set `D`: `u ≥ 0` pointwise, `u ∈ H¹_loc(D)` (tested on balls
whose closure lies in `D`), and for every ball `B = Metric.ball c r` with `closedBall c r ⊆ D`
and every pointwise nonnegative `v` with `v - u ∈ H¹₀(B)`, `J(u; B) ≤ J(v; B)`. The energies use
every weak gradient of `u` and of `v` (gradients are a.e. unique, so this is the energy). -/
def IsLocalMinimizer {n : ℕ} (D : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
  (∀ (c : Rn n) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ D → IsH1 (Metric.ball c r) u) ∧
  ∀ (c : Rn n) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ D →
    ∀ v : Rn n → ℝ, (∀ x, 0 ≤ v x) → IsH10 (Metric.ball c r) (fun x => v x - u x) →
      ∀ Gu Gv : Rn n → Rn n,
        IsWeakGradientOn (Metric.ball c r) u Gu → IsWeakGradientOn (Metric.ball c r) v Gv →
          bernEnergy u Gu (Metric.ball c r) ≤ bernEnergy v Gv (Metric.ball c r)

/-- Global minimizer: a local minimizer in `ℝ^n` (every ball is compactly contained in `ℝⁿ`). -/
def IsGlobalMinimizer {n : ℕ} (u : Rn n → ℝ) : Prop :=
  IsLocalMinimizer (Set.univ : Set (Rn n)) u

/-- One-homogeneous: `u (r x) = r u (x)` for almost every `x`, for each `r > 0`. -/
def IsOneHomogeneous {n : ℕ} (u : Rn n → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x ∂(volume : Measure (Rn n)), u (r • x) = r * u x

/-- Flat: `u (x) = (x · e)_+` with `|e| = 1`, up to almost-everywhere equality. -/
def IsFlat {n : ℕ} (u : Rn n → ℝ) : Prop :=
  ∃ e : Rn n, ‖e‖ = 1 ∧ ∀ᵐ x ∂(volume : Measure (Rn n)), u x = max (inner ℝ x e) 0

/-- Nonzero: not almost everywhere zero. -/
def IsNonzero {n : ℕ} (u : Rn n → ℝ) : Prop :=
  ¬ ∀ᵐ x ∂(volume : Measure (Rn n)), u x = 0

/-- A nonzero, nonflat, one-homogeneous global minimizer in `ℝ^n` ("nonflat" read as
"not flat and nonzero", see the comments below). -/
def HasNonflatGlobalMinimizer (n : ℕ) : Prop :=
  ∃ u : Rn n → ℝ, IsGlobalMinimizer u ∧ IsOneHomogeneous u ∧ IsNonzero u ∧ ¬ IsFlat u

/-- `d_*` is the least dimension `d ≥ 1` containing a nonzero, nonflat, one-homogeneous global
minimizer. Stated as `IsLeast` (no `sInf` junk value at the empty set). -/
def IsDStar (d : ℕ) : Prop :=
  IsLeast {n : ℕ | 1 ≤ n ∧ HasNonflatGlobalMinimizer n} d

/-- Theorem 1.1, first sentence: every nonzero one-homogeneous global minimizer in `ℝ^d`,
`1 ≤ d ≤ 6`, is flat. -/
theorem reading_bern_thm11_first_sentence :
    ∀ d : ℕ, 1 ≤ d → d ≤ 6 → ∀ u : Rn d → ℝ,
      IsGlobalMinimizer u → IsOneHomogeneous u → IsNonzero u → IsFlat u := by
  sorry

/-- Theorem 1.1, second sentence: a nonflat (and nonzero) one-homogeneous global minimizer exists
in `ℝ⁷`. -/
theorem reading_bern_thm11_second_sentence :
    ∃ u : Rn 7 → ℝ, IsGlobalMinimizer u ∧ IsOneHomogeneous u ∧ IsNonzero u ∧ ¬ IsFlat u := by
  sorry

/-- Theorem 1.1, the conclusion `d_* = 7`. -/
theorem reading_bern_dstar_eq_seven : IsDStar 7 := by
  sorry

/-! ### Corollary: regular and singular points -/

/-- A blowup of `u` at `x₀`: a locally uniform limit of `u (x₀ + r x) / r` along a sequence of
radii `r_k > 0` tending to zero. -/
def IsBlowup {n : ℕ} (u : Rn n → ℝ) (x₀ : Rn n) (w : Rn n → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly (fun k x => u (x₀ + r k • x) / r k) w atTop

/-- Interior free-boundary point of `u` in `D`: `x₀ ∈ D` lies in the boundary of `{u > 0}`,
that is, in the closure of `{u > 0}` and of its complement. -/
def IsFreeBoundary {n : ℕ} (D : Set (Rn n)) (u : Rn n → ℝ) (x₀ : Rn n) : Prop :=
  x₀ ∈ D ∧ x₀ ∈ closure {x | 0 < u x} ∧ x₀ ∈ closure {x | ¬ 0 < u x}

/-- `x₀` is regular: some blowup of `u` at `x₀` is a flat solution. -/
def IsRegularPoint {n : ℕ} (u : Rn n → ℝ) (x₀ : Rn n) : Prop :=
  ∃ w : Rn n → ℝ, IsBlowup u x₀ w ∧ IsFlat w

/-- `Sing(u)`: free-boundary points of `u` in `D` that are not regular (singular). -/
def singularSet {n : ℕ} (D : Set (Rn n)) (u : Rn n → ℝ) : Set (Rn n) :=
  {x₀ | IsFreeBoundary D u x₀ ∧ ¬ IsRegularPoint u x₀}

/-- Corollary, dimension `2 ≤ n ≤ 6`: for a local minimizer in an open set `D`, the singular set is
empty. -/
theorem reading_bern_cor_empty_low_dim (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (D : Set (Rn n)) (hD : IsOpen D) (u : Rn n → ℝ) (hu : IsLocalMinimizer D u) :
    singularSet D u = ∅ := by
  sorry

/-- Corollary, dimension `n = 7`: the singular set of a local minimizer in an open set is locally
finite. -/
theorem reading_bern_cor_locally_finite_seven
    (D : Set (Rn 7)) (hD : IsOpen D) (u : Rn 7 → ℝ) (hu : IsLocalMinimizer D u) :
    ∀ x₀ ∈ D, ∃ U ∈ 𝓝 x₀, (singularSet D u ∩ U).Finite := by
  sorry

/-- Corollary, dimension `n ≥ 7`: `dim_H Sing(u) ≤ n - 7`. -/
theorem reading_bern_cor_dimension_bound (n : ℕ) (hn7 : 7 ≤ n)
    (D : Set (Rn n)) (hD : IsOpen D) (u : Rn n → ℝ) (hu : IsLocalMinimizer D u) :
    dimH (singularSet D u) ≤ ENNReal.ofReal ((n : ℝ) - 7) := by
  sorry

/-- Corollary, sharpness: for each `n ≥ 7` some global minimizer has `dim_H Sing(u) = n - 7`. -/
theorem reading_bern_cor_sharp (n : ℕ) (hn7 : 7 ≤ n) :
    ∃ u : Rn n → ℝ, IsGlobalMinimizer u ∧
      dimH (singularSet (Set.univ : Set (Rn n)) u) = ENNReal.ofReal ((n : ℝ) - 7) := by
  sorry

/-
Ambiguities and choices (comment only):

* Spaces: `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure `volume`. Balls are open
  balls `Metric.ball c r`, `r > 0`. Competitors are compared on every such ball.
* Sobolev spaces are written by hand (Mathlib has none): `H¹(B)` is `MemLp u 2` on `B` plus a weak
  gradient `G` in `L²(B)` (`IsWeakGradientOn` tests with smooth compactly supported functions with
  support in `B`, and the integration by parts identity is written with the directional
  derivative `fderiv ℝ φ x e` and the inner product). Mathlib's `gradient` is used only inside
  the `H¹₀` approximation.
* `H¹₀(B)`: the closure of `C_c^∞(B)` in `H¹(B)`, written as "there is a sequence of smooth
  compactly supported functions with support in `B` whose `H¹(B)` distance squared,
  `∫_B (|φ_k - w|² + |∇φ_k - G|²)`, tends to zero, for a weak gradient `G` of `w`".
  The statement `v - u ∈ H¹₀(B)` is `IsH10 B (fun x => v x - u x)`.
* Representatives: the Lebesgue classes are handled by a choice of representative with the
  statements holding pointwise where the text says "nonnegative", while "one-homogeneous" and
  "flat" hold almost everywhere (text: "almost everywhere in x"; flat `u = (x·e)_+` up to a.e.
  equality). Competitors `v` are required pointwise nonnegative; a.e.-nonnegative competitors
  give the same minimum since the energy is unchanged by modifications on null sets.
  Gradients are a.e. unique so `bernEnergy` is well-defined for any weak gradient choice.
  `IsGlobalMinimizer` quantifies over all weak gradients of `u` and `v`, equivalently a.e.
* Energy: `J(v; B) = ∫_B (|∇v|² + 1_{v>0})` is the lower Lebesgue integral in `ℝ≥0∞`
  (no Bochner-junk when the gradient term is not integrable: the value is `⊤`).
* Global minimizer: nonnegative `u ∈ H¹_loc(ℝ^d)` with `J(u;B) ≤ J(v;B)` for every ball `B` and
  every nonnegative `v` with `v - u ∈ H¹₀(B)`. Ball = open ball (closed-ball variant not used).
* `H¹_loc`: `H¹(B)` for every ball `B` (equivalent to local `H¹` on bounded sets).
* Flat: `u (x) = max (⟪x, e⟫) 0 = (x·e)_+` with `‖e‖ = 1`, up to a.e. equality.
* Nonflat in the second sentence and in `d_*`: a zero function is one-homogeneous and not flat,
  so the literal reading "nonflat" would make the first sentence and `d_*` false (`d_* = 1`
  if the zero function were a global minimizer). We read "nonflat" as "nonzero and not flat",
  so the statements are about nonzero, nonflat, one-homogeneous global minimizers. Nonzero is
  written as `¬ ∀ᵐ x, u x = 0`.
* `d_*`: the least `d ≥ 1` such that a nonzero nonflat one-homogeneous global minimizer exists
  in `ℝ^d`. Written as `IsLeast` on a set of natural numbers (so the value is not `sInf` of
  an empty set, which would be `0`). `IsDStar 7` is `d_* = 7`.
* Blowup: a locally uniform limit (`TendstoLocallyUniformly`) of the rescalings
  `u(x₀ + r_k x)/r_k` along a sequence `r_k > 0`, `r_k → 0`. Pointwise representative of `u`
  is used (the rescaled functions are evaluated at every point).
* Regular: some blowup is a flat solution (a.e. flat). Singular: free-boundary and not regular.
  If a free-boundary point had no blowups at all it would be singular under this reading (the
  text does not address this; blowups exist for minimizers in the paper's argument).
* Interior free boundary: `x₀ ∈ D` in the boundary of `{u > 0}` (the closure of `{u > 0}`
  intersected with the closure of its complement `{¬ (0 < u)}`).
* "Smooth outside Sing(u)": not stated. It needs a definition of smoothness of the free
  boundary (a smooth hypersurface), which the text does not specify; omitted, as the instructions
  say "as much as you can state".
* Corollary dimension bound: `dimH` (Mathlib's Hausdorff dimension, `ℝ≥0∞`-valued) with the
  bound `ENNReal.ofReal (n - 7)`. For `n ≥ 7` the real `n - 7` is nonnegative, so `ofReal` is exact.
* Sharpness: "a global minimizer attains this dimension bound" is read as equality
  `dimH (Sing u) = n - 7` for some global minimizer in `ℝ^n` with `D = ℝ^n`.
* Locally finite: every point of `D` has a neighborhood `U` with `Sing(u) ∩ U` finite.
* Junk avoided: no `ℕ` subtraction (`(n : ℝ) - 7`), no `x / 0` in the rescalings (`r_k > 0`),
  no `sInf` on possibly empty sets (`IsLeast`), no `Nat.card`/`ncard` (`dimH` is ℝ≥0∞ and
  `Set.Finite` is used), no Bochner integrals of possibly non-integrable functions in the energy
  (lower lintegral), and no `deriv`/`fderiv` of non-differentiable maps in the definition of
  weak gradient (the test functions are `ContDiff`). The Bochner integrals in `IsWeakGradientOn`
  and the identities are over `B` where the integrands are integrable (`L²` on a ball).
-/

end ReaderC
