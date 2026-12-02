import Mathlib

open scoped FourierTransform ENNReal Topology
open MeasureTheory Metric Filter

namespace ReaderB

/-- The plane, with Euclidean norm and inner product. -/
abbrev Pl : Type := EuclideanSpace ℝ (Fin 2)

/-- `b = √3/2`. -/
noncomputable def bb : ℝ := Real.sqrt 3 / 2

/-- The triangular lattice of covolume one, as the atomic paper writes it:
`A = b^{-1/2} {m (1,0) + n (1/2, b) : m, n ∈ ℤ}`. -/
noncomputable def triA : Set Pl :=
  {x | ∃ m n : ℤ, x = (bb ^ (-(1/2 : ℝ))) • ((m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[(1 : ℝ) / 2, bb])}

/-- The dual lattice of a set: `{ξ | ξ·a ∈ ℤ for all a ∈ S}`. -/
def dualSet (S : Set Pl) : Set Pl :=
  {ξ | ∀ a ∈ S, ∃ z : ℤ, inner ℝ ξ a = (z : ℝ)}

/-- Closed disk `B_R` centered at the origin. -/
def BR (R : ℝ) : Set Pl := closedBall 0 R

/-- Locally finite: every closed centered disk meets the set in a finite set. -/
def LocFin (C : Set Pl) : Prop := ∀ R : ℝ, (C ∩ BR R).Finite

/-- `N_R`, as an element of `ℕ∞` (`Set.encard`, so no junk value; it is finite for locally finite C). -/
noncomputable def NR (C : Set Pl) (R : ℝ) : ℕ∞ := (C ∩ BR R).encard

/-- Centered disk density one: locally finite, and `N_R/(π R²) → 1`.
`N_R` is the natural number `ncard`, which is the true cardinality because the set is finite
by the first conjunct; `π R² > 0` for large `R` so the division is the real one. -/
def DensityOne (C : Set Pl) : Prop :=
  LocFin C ∧ Tendsto (fun R : ℝ => ((C ∩ BR R).ncard : ℝ) / (Real.pi * R ^ 2)) atTop (𝓝 1)

/-- Completely monotone on `(0,∞)`: smooth there, and `(-1)^j g^{(j)}(t) ≥ 0` for all `j`, `t > 0`.
The `j`-th derivative on the open set `(0,∞)` is `iteratedDerivWithin j g (Ioi 0)`; it is the true
derivative since `g` is smooth on the open set `Ioi 0`. -/
def CompletelyMonotone (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ g (Set.Ioi 0) ∧
    ∀ (j : ℕ) (t : ℝ), 0 < t → 0 ≤ (-1 : ℝ) ^ j * iteratedDerivWithin j g (Set.Ioi 0) t

/-- Ordered pairs of distinct points of `C ∩ B_R`. -/
def pairsIn (C : Set Pl) (R : ℝ) : Set (Pl × Pl) :=
  {p | p.1 ∈ C ∩ BR R ∧ p.2 ∈ C ∩ BR R ∧ p.1 ≠ p.2}

/-- The finite-disk sum, in `ℝ≥0∞` (a `tsum` over a nonnegative extended-real family: always meaningful,
equal to the finite sum when the index set is finite). -/
noncomputable def diskSum (g : ℝ → ℝ) (C : Set Pl) (R : ℝ) : ℝ≥0∞ :=
  ∑' p : pairsIn C R, ENNReal.ofReal (g (‖p.1.1 - p.1.2‖ ^ 2))

/-- Lower energy per particle, `liminf_{R→∞} N_R⁻¹ · (sum over ordered pairs)`, in `ℝ≥0∞`.
For `R` with `N_R = 0` the factor is `0⁻¹ = ⊤` (junk) but density one makes these `R` bounded, and
`liminf` along `atTop` ignores them. -/
noncomputable def lowerEnergy (g : ℝ → ℝ) (C : Set Pl) : ℝ≥0∞ :=
  liminf (fun R : ℝ => ((NR C R : ℕ∞) : ℝ≥0∞)⁻¹ * diskSum g C R) atTop

/-- The lattice energy `∑_{a ∈ A∖{0}} g(|a|²)` in `ℝ≥0∞`. -/
noncomputable def latticeEnergy (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' a : {a : Pl // a ∈ triA ∧ a ≠ 0}, ENNReal.ofReal (g (‖a.1‖ ^ 2))

/-- Gaussian `k_α(x) = e^{-π α |x|²}`. -/
noncomputable def kGauss (α : ℝ) (x : Pl) : ℝ := Real.exp (-(Real.pi * α * ‖x‖ ^ 2))

/-- Real and radial, for a complex-valued function. -/
def RealRadial (f : Pl → ℂ) : Prop :=
  (∀ x, (f x).im = 0) ∧ ∀ x y, ‖x‖ = ‖y‖ → f x = f y

/-- `z` is a nonnegative real number. -/
def NonnegC (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- Locally finiteness and density one of `A`. -/
theorem readingTriAdensityOne : DensityOne triA := sorry

/-- Theorem (Universal energy minimum), inequality. -/
theorem readingUniversalInequality (g : ℝ → ℝ) (hg : CompletelyMonotone g)
    (C : Set Pl) (hC : DensityOne C) : latticeEnergy g ≤ lowerEnergy g C := sorry

/-- Theorem (Universal energy minimum), equality `= E_g(A)`: the lattice series equals the lower
energy per particle of the lattice A itself. -/
theorem readingUniversalEquality (g : ℝ → ℝ) (hg : CompletelyMonotone g) :
    latticeEnergy g = lowerEnergy g triA := sorry

/-- Theorem (Sharp Gaussian minorants). -/
theorem readingSharpGaussian (α : ℝ) (hα : 0 < α) :
    ∃ f : SchwartzMap Pl ℂ, RealRadial f ∧ (∀ x, (f x).re ≤ kGauss α x) ∧
      (∀ ξ, NonnegC (𝓕 (f : Pl → ℂ) ξ)) ∧
      (∀ a ∈ triA, a ≠ 0 → (f a).re = kGauss α a) ∧
      (∀ w ∈ dualSet triA, w ≠ 0 → 𝓕 (f : Pl → ℂ) w = 0) := sorry

/-- Abstract, first sentence: A is admissible and minimizes the lower energy per particle among all
admissible C, for every completely monotone g. -/
theorem readingAbstract :
    DensityOne triA ∧ ∀ g : ℝ → ℝ, CompletelyMonotone g → ∀ C : Set Pl, DensityOne C →
      lowerEnergy g triA ≤ lowerEnergy g C := sorry

/-- Packing paper, Theorem (Sharp Fourier certificate). -/
theorem readingSharpCertificate :
    ∃ f : SchwartzMap Pl ℂ, RealRadial f ∧ 𝓕 (f : Pl → ℂ) 0 = 1 ∧
      (f 0).re = 2 / Real.sqrt 3 ∧ (∀ ξ, NonnegC (𝓕 (f : Pl → ℂ) ξ)) ∧
      (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) := sorry

/-- Packing abstract, first sentence (what can be said): some admissible real radial Schwartz `f`
(positive transform at 0, `f ≤ 0` outside the unit disk, `f̂ ≥ 0`) has Cohn-Elkies bound
`vol B(0,1/2) f(0)/f̂(0) = π/(2√3)`. The optimality of the density is not stated. -/
theorem readingPackingAbstract :
    ∃ f : SchwartzMap Pl ℂ, RealRadial f ∧ (∀ ξ, NonnegC (𝓕 (f : Pl → ℂ) ξ)) ∧
      0 < (𝓕 (f : Pl → ℂ) 0).re ∧ (∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) ∧
      (volume (closedBall (0 : Pl) (1 / 2))).toReal * (f 0).re / (𝓕 (f : Pl → ℂ) 0).re
        = Real.pi / (2 * Real.sqrt 3) := sorry

/-- The rescaled witness `g(x) = (√3/2) f((√3/2)^{1/2} x)` is the planar witness with
`g(0) = ĝ(0) = 1`, `ĝ ≥ 0`, `g ≤ 0` for `|x| ≥ (2/√3)^{1/2}`. -/
theorem readingRescaledWitness (f : SchwartzMap Pl ℂ) (hr : RealRadial f)
    (h0 : 𝓕 (f : Pl → ℂ) 0 = 1) (hf0 : (f 0).re = 2 / Real.sqrt 3)
    (hpos : ∀ ξ, NonnegC (𝓕 (f : Pl → ℂ) ξ)) (hneg : ∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) :
    let g : Pl → ℂ := fun x => ((Real.sqrt 3 / 2 : ℝ) : ℂ) * f ((Real.sqrt (Real.sqrt 3 / 2)) • x)
    g 0 = 1 ∧ 𝓕 g 0 = 1 ∧ (∀ ξ, NonnegC (𝓕 g ξ)) ∧
      (∀ x, Real.sqrt (2 / Real.sqrt 3) ≤ ‖x‖ → (g x).re ≤ 0) := sorry

/-- Existence of such a Schwartz witness. -/
theorem readingWitnessExists :
    ∃ g : SchwartzMap Pl ℂ, RealRadial g ∧ g 0 = 1 ∧ 𝓕 (g : Pl → ℂ) 0 = 1 ∧
      (∀ ξ, NonnegC (𝓕 (g : Pl → ℂ) ξ)) ∧
      (∀ x, Real.sqrt (2 / Real.sqrt 3) ≤ ‖x‖ → (g x).re ≤ 0) := sorry

/-!
Ambiguities and choices.
* Plane is `EuclideanSpace ℝ (Fin 2)`; A is the set, with the factor b to the power minus one half as `rpow` of the positive `b`.
* Fourier transform: Mathlib `𝓕` on a real inner product space, `𝓕 f w = ∫ 𝐞(-⟪v,w⟫) f v` with
  `𝐞 t = exp(2 π i t)`, which is the paper's convention. Schwartz functions are `SchwartzMap Pl ℂ`
  because 𝓕 is complex valued; "real" is `im = 0`, inequalities are on `re`, and `f̂ ≥ 0` means
  `im = 0 ∧ 0 ≤ re` (no ordering on ℂ is used). Radial: value depends only on the norm.
* N_R counted by `Set.encard` in `lowerEnergy` (never junk) and `ncard` in `DensityOne` (finite by
  the first conjunct). The ENNReal coercion of `N_R` is `ℕ∞ → ℝ≥0∞`.
* Energies: `tsum` in `ℝ≥0∞` of `ofReal (g ·)`, so no divergence junk; `liminf` along `atTop` in a
  complete lattice, so unbounded sequences give `⊤` legitimately. `g` is `ℝ → ℝ` but only used at
  positive arguments (distinct points); `ofReal` is faithful since `g ≥ 0` there (j = 0).
* `E_g(A) = latticeEnergy` read as a statement about the lattice itself (`readingUniversalEquality`),
  using that `A` is of density one (`readingTriAdensityOne`), my addition.
* CM smoothness `ContDiffOn ℝ ⊤` (`⊤ : ℕ∞` smooth, not analytic) on `Ioi 0`.
* Packing abstract: only the Cohn-Elkies value (pi over two root three) is stated, not optimality of the density.
-/

end ReaderB
