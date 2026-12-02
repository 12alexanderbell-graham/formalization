import Mathlib

/-!
# Blind reading A of O118: the critical dimension for the one-phase Bernoulli problem

Definitions written from `bernoulli.tex`: weak gradients against smooth compactly supported
test functions, the spaces `H^1` on a ball, `H^1_loc` on an open set and `H^1_0` of a ball (as
the `H^1`-closure of smooth compactly supported functions), the one-phase energy, nonnegative
global and local minimizers, one-homogeneity, flatness, blowups, regular and singular points.
The claims are stated as `sorry` theorems.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Filter Set

namespace ReaderA

/-- `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- Smooth compactly supported test functions with support inside `U`. -/
def IsTestFn (U : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- `G` is a weak gradient of `v` on `U`: for every test function `φ` supported in `U` and every
direction `e`, `∫_U v ∂_e φ = - ∫_U ⟪G, e⟫ φ`, both integrands being integrable on `U`
(so that no Bochner-integral junk value can occur). -/
def HasWeakGradientOn (U : Set (E d)) (v : E d → ℝ) (G : E d → E d) : Prop :=
  ∀ φ : E d → ℝ, IsTestFn U φ → ∀ e : E d,
    Integrable (fun x => v x * fderiv ℝ φ x e) (volume.restrict U) ∧
    Integrable (fun x => inner ℝ (G x) e * φ x) (volume.restrict U) ∧
    ∫ x in U, v x * fderiv ℝ φ x e = - ∫ x in U, inner ℝ (G x) e * φ x

/-- `v ∈ H^1(B)` with weak gradient `G`: `v` and `G` square integrable on `B`. -/
def MemH1On (B : Set (E d)) (v : E d → ℝ) (G : E d → E d) : Prop :=
  MemLp v 2 (volume.restrict B) ∧ MemLp G 2 (volume.restrict B) ∧ HasWeakGradientOn B v G

/-- `v ∈ H^1_loc(D)` with weak gradient `G`: `v` and `G` square integrable on every compact
subset of `D`, and `G` is a weak gradient of `v` on `D`. -/
def MemH1Loc (D : Set (E d)) (v : E d → ℝ) (G : E d → E d) : Prop :=
  (∀ K : Set (E d), IsCompact K → K ⊆ D →
      MemLp v 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)) ∧
    HasWeakGradientOn D v G

/-- `w ∈ H^1_0(B)` (with weak gradient `G`): `w ∈ H^1(B)` and `w` is the `H^1(B)`-limit of
smooth functions compactly supported in `B`, i.e.
`∫_B (|φ_k - w|^2 + |∇φ_k - G|^2) → 0`. -/
def MemH10 (B : Set (E d)) (w : E d → ℝ) (G : E d → E d) : Prop :=
  MemH1On B w G ∧
    ∃ φ : ℕ → E d → ℝ, (∀ k, IsTestFn B (φ k)) ∧
      Tendsto (fun k => ∫⁻ x in B,
          (ENNReal.ofReal ((φ k x - w x) ^ 2) + ENNReal.ofReal (‖gradient (φ k) x - G x‖ ^ 2)))
        atTop (𝓝 0)

/-- The one-phase Bernoulli energy `J(v;B) = ∫_B (|∇v|^2 + 1_{v>0})`, with `∇v` given by the
weak gradient `G`; a lower Lebesgue integral in `ℝ≥0∞`. -/
noncomputable def energy (B : Set (E d)) (v : E d → ℝ) (G : E d → E d) : ℝ≥0∞ :=
  ∫⁻ x in B, ENNReal.ofReal (‖G x‖ ^ 2 + Set.indicator {y | 0 < v y} (fun _ => (1 : ℝ)) x)

/-- The comparison on one ball `B`: for every nonnegative `v ∈ H^1(B)` (weak gradient `Gv`)
with `v - u ∈ H^1_0(B)`, `J(u;B) ≤ J(v;B)`. -/
def MinimizesOnBall (B : Set (E d)) (u : E d → ℝ) (Gu : E d → E d) : Prop :=
  ∀ (v : E d → ℝ) (Gv : E d → E d),
    (∀ᵐ x ∂(volume.restrict B), 0 ≤ v x) → MemH1On B v Gv → MemH10 B (v - u) (Gv - Gu) →
      energy B u Gu ≤ energy B v Gv

/-- Nonnegative global minimizer: `u ≥ 0`, `u ∈ H^1_loc(ℝ^d)`, and the comparison holds on
every (open, positive radius) ball. -/
def IsGlobalMinimizer (u : E d → ℝ) : Prop :=
  (∀ᵐ x ∂(volume : Measure (E d)), 0 ≤ u x) ∧
    ∃ Gu : E d → E d, MemH1Loc Set.univ u Gu ∧
      ∀ (c : E d) (r : ℝ), 0 < r → MinimizesOnBall (Metric.ball c r) u Gu

/-- Nonnegative local minimizer in an open set `D`: `u ≥ 0` on `D`, `u ∈ H^1_loc(D)`, and the
comparison holds on every ball compactly contained in `D` (its closure lies in `D`). -/
def IsLocalMinimizer (D : Set (E d)) (u : E d → ℝ) : Prop :=
  (∀ᵐ x ∂(volume.restrict D), 0 ≤ u x) ∧
    ∃ Gu : E d → E d, MemH1Loc D u Gu ∧
      ∀ (c : E d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ D →
        MinimizesOnBall (Metric.ball c r) u Gu

/-- One-homogeneous: for every `r > 0`, `u (r x) = r u(x)` for almost every `x`. -/
def OneHomogeneous (u : E d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᵐ x ∂(volume : Measure (E d)), u (r • x) = r * u x

/-- The flat solution `x ↦ (x · e)_+`. -/
noncomputable def flatSol (e : E d) : E d → ℝ := fun x => max (inner ℝ x e) 0

/-- Flat: almost everywhere equal to `(x · e)_+` for some unit vector `e`. -/
def IsFlat (u : E d → ℝ) : Prop :=
  ∃ e : E d, ‖e‖ = 1 ∧ u =ᵐ[volume] flatSol e

/-- Nonzero: not almost everywhere zero. -/
def IsNonzero (u : E d → ℝ) : Prop :=
  ¬ (u =ᵐ[volume] (0 : E d → ℝ))

/-- Theorem 1.1, first sentence. -/
theorem reading_thm_1_1_flat (d : ℕ) (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (u : E d → ℝ)
    (hu : IsGlobalMinimizer u) (hhom : OneHomogeneous u) (hne : IsNonzero u) :
    IsFlat u := by
  sorry

/-- Theorem 1.1, second sentence: a nonflat (and nonzero) one-homogeneous global minimizer in
`ℝ^7`. -/
theorem reading_thm_1_1_nonflat_seven :
    ∃ u : E 7 → ℝ, IsGlobalMinimizer u ∧ OneHomogeneous u ∧ IsNonzero u ∧ ¬ IsFlat u := by
  sorry

/-- Dimension `d` contains a nonzero, nonflat, one-homogeneous global minimizer. -/
def HasNonflatCone (d : ℕ) : Prop :=
  ∃ u : E d → ℝ, IsGlobalMinimizer u ∧ OneHomogeneous u ∧ IsNonzero u ∧ ¬ IsFlat u

/-- `d_*`, the least dimension (`d ≥ 1`) containing a nonzero nonflat one-homogeneous global
minimizer (`sInf` on `ℕ`; the empty-set value `0` cannot be confused with `7`). -/
noncomputable def dStar : ℕ := sInf {d : ℕ | 1 ≤ d ∧ HasNonflatCone d}

/-- Theorem 1.1, `d_* = 7`, as a least-element statement. -/
theorem reading_dstar_isLeast : IsLeast {d : ℕ | 1 ≤ d ∧ HasNonflatCone d} 7 := by
  sorry

/-- Theorem 1.1, `d_* = 7`. -/
theorem reading_dstar_eq : dStar = 7 := by
  sorry

/-- The interior free boundary `D ∩ ∂{u > 0}`. -/
def freeBoundary (D : Set (E d)) (u : E d → ℝ) : Set (E d) :=
  D ∩ frontier {x | 0 < u x}

/-- `w` is a blowup of `u` at `x₀`: a locally uniform limit of `u(x₀ + r x)/r` along a sequence
of radii `r_k > 0` tending to zero. -/
def IsBlowup (u : E d → ℝ) (x₀ : E d) (w : E d → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly (fun k x => u (x₀ + r k • x) / r k) w atTop

/-- Regular point: one blowup is a flat solution. -/
def IsRegularPoint (u : E d → ℝ) (x₀ : E d) : Prop :=
  ∃ w : E d → ℝ, IsBlowup u x₀ w ∧ ∃ e : E d, ‖e‖ = 1 ∧ w = flatSol e

/-- `Sing(u)`: interior free-boundary points in `D` that are not regular. -/
def Sing (D : Set (E d)) (u : E d → ℝ) : Set (E d) :=
  {x₀ | x₀ ∈ freeBoundary D u ∧ ¬ IsRegularPoint u x₀}

/-- Corollary: the interior free boundary is smooth outside `Sing(u)`: near every such point it
is the zero set of a smooth function with nonvanishing derivative. -/
theorem reading_cor_smooth (n : ℕ) (hn : 2 ≤ n) (D : Set (E n)) (hD : IsOpen D)
    (u : E n → ℝ) (hu : IsLocalMinimizer D u) (hcont : ContinuousOn u D) :
    ∀ x₀ ∈ freeBoundary D u \ Sing D u, ∃ V : Set (E n), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ D ∧
      ∃ F : E n → ℝ, ContDiff ℝ ∞ F ∧ (∀ x ∈ V, fderiv ℝ F x ≠ 0) ∧
        frontier {x | 0 < u x} ∩ V = {x | F x = 0} ∩ V := by
  sorry

/-- Corollary: `Sing(u)` is empty when `n ≤ 6`. -/
theorem reading_cor_empty (n : ℕ) (hn : 2 ≤ n) (hn6 : n ≤ 6) (D : Set (E n)) (hD : IsOpen D)
    (u : E n → ℝ) (hu : IsLocalMinimizer D u) (hcont : ContinuousOn u D) :
    Sing D u = ∅ := by
  sorry

/-- Corollary: `Sing(u)` is locally finite in `D` when `n = 7`. -/
theorem reading_cor_locally_finite (D : Set (E 7)) (hD : IsOpen D)
    (u : E 7 → ℝ) (hu : IsLocalMinimizer D u) (hcont : ContinuousOn u D) :
    ∀ x ∈ D, ∃ V ∈ 𝓝 x, (V ∩ Sing D u).Finite := by
  sorry

/-- Corollary: `dim_H Sing(u) ≤ n - 7` for `n ≥ 7`. -/
theorem reading_cor_dim (n : ℕ) (hn : 7 ≤ n) (D : Set (E n)) (hD : IsOpen D)
    (u : E n → ℝ) (hu : IsLocalMinimizer D u) (hcont : ContinuousOn u D) :
    dimH (Sing D u) ≤ ENNReal.ofReal ((n : ℝ) - 7) := by
  sorry

/-- Corollary: for every `n ≥ 7` a global minimizer attains the bound (with nonempty singular
set, so that the case `n = 7` is not satisfied by an empty set). -/
theorem reading_cor_sharp (n : ℕ) (hn : 7 ≤ n) :
    ∃ u : E n → ℝ, Continuous u ∧ IsGlobalMinimizer u ∧ (Sing Set.univ u).Nonempty ∧
      dimH (Sing Set.univ u) = ENNReal.ofReal ((n : ℝ) - 7) := by
  sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Sobolev spaces. Mathlib has none, so: `G` is a weak gradient of `v` on an open `U` if for
   every smooth (`ContDiff ℝ ∞`) compactly supported `φ` with `tsupport φ ⊆ U` and every vector
   `e`, `∫_U v ∂_e φ = -∫_U ⟪G,e⟫ φ`, where `∂_e φ = fderiv ℝ φ x e` (no `fderiv` junk: `φ` is
   smooth). Integrability of both integrands is part of the definition, so the Bochner integral
   never takes its junk value `0`. `H^1(B)`: `v, G ∈ L^2(B)` (`MemLp _ 2`). `H^1_loc(D)`:
   `v, G ∈ L^2(K)` for every compact `K ⊆ D`. Functions are plain functions, never `Lp`
   classes; all identities that are only meaningful a.e. are written with `∀ᵐ` or `=ᵐ`.
   The gradient is carried as an explicit witness `G`; weak gradients are unique a.e., so the
   energy does not depend on the witness.

2. `H^1_0(B)` and "v − u ∈ H^1_0(B)": closure in `H^1(B)` of smooth functions compactly
   supported in `B` (the brief's suggestion): a sequence of test functions `φ_k` with
   `∫_B (|φ_k − w|^2 + |∇φ_k − G_w|^2) → 0`, computed as a lower integral in `ℝ≥0∞`.
   For `w = v − u` the gradient is `Gv − Gu`, with `Gu` the global (resp. local) weak
   gradient of `u`, which restricts to a weak gradient on the ball.

3. Energy `J(v;B) = ∫⁻_B (|G|^2 + 1_{v>0})` in `ℝ≥0∞` (no integrability junk). For `v ∈ H^1(B)`
   on a ball it is finite.

4. Balls: open Euclidean balls `Metric.ball c r` with `r > 0`. (Open versus closed ball changes
   neither `H^1` nor the energy: the sphere is Lebesgue-null.) "Compactly contained in `D`" is
   `closedBall c r ⊆ D` (the closure of the ball, compact in finite dimension).

5. Nonnegativity of `u` and of competitors is almost everywhere (they are Sobolev functions);
   for a local minimizer, a.e. on `D`.

6. One-homogeneity: for every `r > 0`, for a.e. `x`, `u(r x) = r u(x)` (quantifier order as in
   the text: `r` first, then almost every `x`).

7. Flatness is up to almost-everywhere equality: `u =ᵐ (x·e)_+` with `‖e‖ = 1`. "Nonzero" is
   "not a.e. zero". The zero function is not flat (because `|e| = 1`) and is a global minimizer,
   so a literal "nonflat one-homogeneous global minimizer exists in R^7" would be trivially
   witnessed by `0`. Since `d_*` is defined with "nonzero, nonflat" and the abstract and theorem
   are about the critical dimension for nonzero cones, I read "nonflat" in the second sentence
   as "nonzero and nonflat".

8. `d_*`: stated both as `IsLeast {d ≥ 1 | ...} 7` and as `dStar = 7` with
   `dStar = sInf {d ≥ 1 | ...}` on `ℕ`. `sInf ∅ = 0` cannot equal `7`, so the equality is not
   satisfied by a junk value. I restrict to `d ≥ 1` ("dimension"); in `d = 0` no nonzero
   one-homogeneous function exists anyway.

9. Corollary. Free boundary, blowups and the regular/singular dichotomy use pointwise values
   and locally uniform limits, so I assume `ContinuousOn u D` (the paper evidently uses the
   continuous representative; local minimizers have one). Interior free boundary:
   `D ∩ frontier {u > 0}`. Blowup at `x₀`: locally uniform (on all of `ℝ^n`) limit of
   `u(x₀ + r_k x)/r_k` along some sequence `r_k > 0`, `r_k → 0`; values of `u` outside `D` do
   not matter since `D` is open and each compact set is eventually mapped into `D`. Regular:
   some blowup equals `(x·e)_+` with `|e| = 1` exactly (uniform limits are continuous, so no
   a.e. issue). Singular: free-boundary point that is not regular.
   "Smooth outside Sing": near each regular free-boundary point the free boundary is the zero
   set of a smooth function with nonzero derivative (a smooth hypersurface).
   "Locally finite when n = 7": every point of `D` has a neighbourhood meeting `Sing` in a
   finite set. Dimension bound: `dimH Sing ≤ ofReal (n − 7)` (real subtraction, `n ≥ 7`).
   Sharpness: for every `n ≥ 7` there is a continuous global minimizer in `ℝ^n` (so `D = ℝ^n`)
   whose singular set has Hausdorff dimension exactly `n − 7`; I add nonemptiness of the
   singular set, since for `n = 7` dimension `0` would otherwise be attained by the empty set.
   The hypothesis `n ≥ 2` is kept as in the text.
-/
