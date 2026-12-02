import Mathlib
/-! Readings of family bernoulli (readers A, B, C, run 2026-12-02T2028Z), concatenated verbatim without their import lines. -/

-- ===== reader A: runs/2026-12-02T2028Z/O/bernoulli/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T2028Z/O/bernoulli/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T2028Z/O/bernoulli/C/reading.lean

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
