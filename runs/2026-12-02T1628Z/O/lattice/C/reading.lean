import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

noncomputable section

/-! Definitions and reading statements for the triangular-lattice family (O111).
Points of the plane are pairs (x.1, x.2) in ℝ × ℝ. Notes on choices are at the end. -/

/-- Squared Euclidean norm |x|² of x = (x.1, x.2). -/
def normSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- Euclidean norm |x| = sqrt(|x|²). -/
def normR (x : ℝ × ℝ) : ℝ := Real.sqrt (normSq x)

/-- The constant b = sqrt 3 / 2. -/
def bConst : ℝ := Real.sqrt 3 / 2

/-- The factor b^{-1/2}, written with rpow; the base b is positive so no junk occurs. -/
def scaleA : ℝ := bConst ^ (-(1 / 2 : ℝ))

/-- The triangular lattice A = b^{-1/2} {m (1,0) + n (1/2, b) : m, n ∈ ℤ}. -/
def latticeA : Set (ℝ × ℝ) :=
  {p | ∃ m n : ℤ,
    p = (scaleA * ((m : ℝ) * 1 + (n : ℝ) * (1 / 2)),
         scaleA * ((m : ℝ) * 0 + (n : ℝ) * bConst))}

/-- The dual lattice A* = {ξ ∈ ℝ² : ξ · a ∈ ℤ for every a ∈ A}. -/
def dualLatticeA : Set (ℝ × ℝ) :=
  {ξ | ∀ a ∈ latticeA, ∃ k : ℤ, ξ.1 * a.1 + ξ.2 * a.2 = (k : ℝ)}

/-- The closed disk B_R of radius R centred at the origin. -/
def closedDisk (R : ℝ) : Set (ℝ × ℝ) := {x | normR x ≤ R}

/-- Locally finite: every disk meets C in a finite set. -/
def LocFin (C : Set (ℝ × ℝ)) : Prop := ∀ R : ℝ, (C ∩ closedDisk R).Finite

/-- N_R = #(C ∩ B_R). Set.ncard is the honest count exactly when C is locally finite. -/
def countN (C : Set (ℝ × ℝ)) (R : ℝ) : ℕ := (C ∩ closedDisk R).ncard

/-- Centered disk density one: N_R / (π R²) → 1 as R → ∞. -/
def DensityOne (C : Set (ℝ × ℝ)) : Prop :=
  Filter.Tendsto (fun R : ℝ => (countN C R : ℝ) / (Real.pi * R ^ 2)) Filter.atTop (𝓝 1)

/-- Sum over ordered pairs (x, y) of distinct points of C ∩ B_R of g(|x - y|²), written as a
finsum over the set of such pairs (finite by local finiteness). -/
def pairSum (g : ℝ → ℝ) (C : Set (ℝ × ℝ)) (R : ℝ) : ℝ :=
  ∑ᶠ q ∈ {q : (ℝ × ℝ) × (ℝ × ℝ) |
      q.1 ∈ C ∩ closedDisk R ∧ q.2 ∈ C ∩ closedDisk R ∧ q.1 ≠ q.2},
    g (normSq (q.1 - q.2))

/-- Lower energy per particle E_g(C) in [0, ∞]: liminf over R → ∞ of the pair sum divided by N_R.
When N_R = 0 the term is set to ⊤ (no division by zero); density one makes N_R > 0 eventually,
so this choice does not affect the liminf. -/
def energy (g : ℝ → ℝ) (C : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  Filter.liminf (fun R : ℝ =>
    if countN C R = 0 then ⊤
    else ENNReal.ofReal (pairSum g C R / (countN C R : ℝ))) Filter.atTop

/-- The lattice series Σ_{a ∈ A \ {0}} g(|a|²) in [0, ∞]; tsum in ℝ≥0∞ never misbehaves. -/
def latticeSum (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' p : ↥(latticeA \ {(0, 0)}), ENNReal.ofReal (g (normSq p.1))

/-- g is completely monotone on (0, ∞): smooth there, nonnegative there, and
(-1)^j g^{(j)}(t) ≥ 0 for all j and t > 0. -/
def IsCM (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0) ∧
  (∀ t : ℝ, 0 < t → 0 ≤ g t) ∧
  (∀ j : ℕ, ∀ t : ℝ, 0 < t → 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j g t)

/-- Fourier transform with the paper's convention f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx, written out
explicitly on ℝ × ℝ with product Lebesgue measure (`volume`). Junk: Bochner integrals of
non-integrable functions are 0; the functions used are Schwartz, so this does not occur. -/
def fourierT (f : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) : ℂ :=
  ∫ x : ℝ × ℝ, (f x : ℂ) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ))

/-- Radial: the value depends only on |x|. -/
def IsRadialFn (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ × ℝ, normSq x = normSq y → f x = f y

/-- The Gaussian k_α(x) = e^{-π α |x|²}. -/
def kGauss (α : ℝ) (x : ℝ × ℝ) : ℝ := Real.exp (-(Real.pi * α * normSq x))

/-- Atomic paper, Theorem (Universal energy minimum), as written: the inequality
E_g(C) ≥ Σ_{a ∈ A \ {0}} g(|a|²) for every locally finite C of centred disk density one. -/
theorem reading_universal_minimum :
    ∀ g : ℝ → ℝ, IsCM g → ∀ C : Set (ℝ × ℝ), LocFin C → DensityOne C →
      latticeSum g ≤ energy g C := sorry

/-- Atomic paper, Theorem (Universal energy minimum), the equality part "= E_g(A)" read as a
statement about the lattice itself: the liminf energy of A equals the lattice series. -/
theorem reading_universal_lattice_energy :
    ∀ g : ℝ → ℝ, IsCM g → energy g latticeA = latticeSum g := sorry

/-- The lattice A is locally finite and has centred disk density one. -/
theorem reading_lattice_density_one :
    LocFin latticeA ∧ DensityOne latticeA := sorry

/-- Atomic paper, first sentence of the abstract. -/
theorem reading_atomic_abstract :
    LocFin latticeA ∧ DensityOne latticeA ∧
    ∀ g : ℝ → ℝ, IsCM g → ∀ C : Set (ℝ × ℝ), LocFin C → DensityOne C →
      energy g latticeA ≤ energy g C := sorry

/-- Atomic paper, Theorem (Sharp Gaussian minorants): for every α > 0 a real radial Schwartz f
with f ≤ k_α, f̂ ≥ 0 (as a real nonnegative value with zero imaginary part), f = k_α on
A \ {0} and f̂ = 0 on A* \ {0}. -/
theorem reading_sharp_gaussian_minorants :
    ∀ α : ℝ, 0 < α → ∃ f : SchwartzMap (ℝ × ℝ) ℝ,
      IsRadialFn f ∧
      (∀ x : ℝ × ℝ, f x ≤ kGauss α x) ∧
      (∀ ξ : ℝ × ℝ, 0 ≤ (fourierT f ξ).re ∧ (fourierT f ξ).im = 0) ∧
      (∀ a ∈ latticeA, a ≠ (0, 0) → f a = kGauss α a) ∧
      (∀ w ∈ dualLatticeA, w ≠ (0, 0) → fourierT f w = 0) := sorry

/-- Packing paper, a sharp Fourier certificate: the four conditions of the paper
(f̂(0) = 1, f(0) = 2/√3, f̂ ≥ 0, f ≤ 0 on |x| ≥ 1), with f real radial Schwartz. -/
def IsSharpCertificate (f : SchwartzMap (ℝ × ℝ) ℝ) : Prop :=
  IsRadialFn f ∧ fourierT f (0, 0) = (1 : ℂ) ∧ f (0, 0) = 2 / Real.sqrt 3 ∧
  (∀ ξ : ℝ × ℝ, 0 ≤ (fourierT f ξ).re ∧ (fourierT f ξ).im = 0) ∧
  (∀ x : ℝ × ℝ, 1 ≤ normR x → f x ≤ 0)

/-- Packing paper, Theorem (Sharp Fourier certificate). -/
theorem reading_sharp_fourier_certificate :
    ∃ f : SchwartzMap (ℝ × ℝ) ℝ, IsSharpCertificate f := sorry

/-- Admissible function for the two-point Cohn–Elkies bound: real radial Schwartz,
f̂ ≥ 0 (real, nonnegative), f ≤ 0 on |x| ≥ 1, and f̂(0) > 0. -/
def IsAdmissibleCE (f : SchwartzMap (ℝ × ℝ) ℝ) : Prop :=
  IsRadialFn f ∧ (∀ ξ : ℝ × ℝ, 0 ≤ (fourierT f ξ).re ∧ (fourierT f ξ).im = 0) ∧
  0 < (fourierT f (0, 0)).re ∧ (∀ x : ℝ × ℝ, 1 ≤ normR x → f x ≤ 0)

/-- The two-point bound vol B(0, 1/2) · f(0) / f̂(0). The volume is Lebesgue measure on ℝ²,
taken as a real number via toReal. -/
def ceBound (f : ℝ × ℝ → ℝ) : ℝ :=
  (volume (closedDisk (1 / 2))).toReal * f (0, 0) / (fourierT f (0, 0)).re

/-- Packing paper, abstract first sentence: the two-point Fourier bound attains π/(2√3). -/
theorem reading_two_point_bound_attains :
    ∃ f : SchwartzMap (ℝ × ℝ) ℝ, IsAdmissibleCE f ∧
      ceBound f = Real.pi / (2 * Real.sqrt 3) := sorry

/-- The rescaled witness g(x) = (√3/2) f((√3/2)^{1/2} x). -/
def rescaledWitness (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun x => (Real.sqrt 3 / 2) *
    f (Real.sqrt (Real.sqrt 3 / 2) * x.1, Real.sqrt (Real.sqrt 3 / 2) * x.2)

/-- Packing paper, the rescaled witness: some sharp certificate f gives g with g(0) = 1,
ĝ(0) = 1, ĝ ≥ 0, and g ≤ 0 for |x| ≥ (2/√3)^{1/2}. -/
theorem reading_rescaled_witness :
    ∃ f : SchwartzMap (ℝ × ℝ) ℝ, IsSharpCertificate f ∧
      rescaledWitness f (0, 0) = 1 ∧
      fourierT (rescaledWitness f) (0, 0) = (1 : ℂ) ∧
      (∀ ξ : ℝ × ℝ, 0 ≤ (fourierT (rescaledWitness f) ξ).re ∧
        (fourierT (rescaledWitness f) ξ).im = 0) ∧
      (∀ x : ℝ × ℝ, Real.sqrt (2 / Real.sqrt 3) ≤ normR x → rescaledWitness f x ≤ 0) := sorry

/-
Choices and ambiguities (lattice family, O111)

1. Points: ℝ² is ℝ × ℝ with coordinates x.1, x.2. The Euclidean norm is written by hand
   (normSq, normR) because the sup norm on ℝ × ℝ is the Mathlib default and would be wrong.
2. Lattice A: literal from the text, b = √3/2 and factor b^{-1/2} = (√3/2)^{-1/2} as rpow with a
   positive base. The generator m(1,0)+n(1/2,b) is written coordinatewise.
3. Dual lattice A*: {ξ : ξ·a ∈ ℤ for all a ∈ A}, written with an explicit integer k.
4. Closed disk B_R: {x : |x| ≤ R}, via Real.sqrt of normSq. For R < 0 it is empty; only R → ∞
   matters.
5. Locally finite: every intersection C ∩ B_R is finite. N_R = Set.ncard (C ∩ B_R); the ncard is
   the true count under LocFin, and it is 0 for infinite sets, which LocFin rules out.
6. Density one: N_R / (π R²) → 1 along atTop in ℝ. Division by π R² is safe for large R.
   Finiteness of N_R is guaranteed by LocFin, which is an explicit hypothesis in the theorems.
7. Completely monotone: ContDiffOn on (0, ∞) of class C^∞ (the (⊤ : ℕ∞) smoothness), g ≥ 0 on
   (0, ∞), and (-1)^j iteratedDeriv j g t ≥ 0 at every t > 0. iteratedDeriv is the honest j-th
   derivative at t because (0, ∞) is an open neighbourhood of t on which g is smooth. Values of g
   at t ≤ 0 are irrelevant and are unconstrained.
8. Pair sum: a finsum over ordered pairs (x, y) with x ≠ y in C ∩ B_R, of g(|x - y|²). The set of
   pairs is finite by LocFin, so the finsum is the honest finite sum (finsum would give 0 for
   infinite support, which does not happen here).
9. Lower energy: liminf over R → ∞ (atTop on ℝ) in ℝ≥0∞. The term is ENNReal.ofReal of the
   real quotient; g ≥ 0 on (0, ∞) makes the pair sum nonnegative. When N_R = 0 the term is ⊤, so
   there is no x/0 junk. Infinite values are allowed.
10. Lattice series: ∑' over the subtype A \ {(0, 0)} in ℝ≥0∞. tsum in ℝ≥0∞ is a supremum of
    finite partial sums, so divergence gives ⊤ with no junk. The point (0, 0) is removed as a set.
11. Equality E_g(A) = lattice series: read as the liminf energy of the lattice set itself (energy
    g latticeA) equal to the series. The text uses E_g(A) for the series, so both readings are
    stated: the series is latticeSum, the liminf is energy.
12. Fourier transform: written out as the integral ∫ f(x) exp(-2πi x·ξ) dx on ℝ × ℝ with volume
    (product Lebesgue measure). Mathlib's Real.fourierIntegral and 𝓕 are not used: they need an
    inner product space structure, and ℝ × ℝ carries only the sup norm. The convention matches
    the paper's Fourier convention exactly. The integral is junk (0) when not absolutely
    convergent; the functions used are Schwartz, so the junk does not arise.
13. Schwartz: SchwartzMap (ℝ × ℝ) ℝ with coercion to a function. Radial: f(x) = f(y) whenever
    |x| = |y|.
14. f̂ ≥ 0: fourierT is complex-valued, so "f̂ ≥ 0" is stated as real part nonnegative with
    imaginary part zero, i.e. a nonnegative real value.
15. Gaussian: k_α(x) = e^{-π α |x|²}; f ≤ k_α on all of ℝ²; equalities f = k_α on A \ {0} and
    f̂ = 0 on A* \ {0} are as in the text.
16. Packing paper: the upper covered-area density and the 20-by-20 blocks are not formalized.
    Radius conditions |x| ≥ 1 are written as 1 ≤ normR x. The text's "f(0) = 2/√3" is written
    as f (0, 0) = 2 / Real.sqrt 3.
17. Two-point bound: the text writes vol B(0, 1/2) · f(0)/f̂(0). The volume is the Lebesgue measure
    of the closed disk of radius 1/2, taken as a real via toReal, and the division uses the real
    part of f̂(0). Admissibility includes the strict positivity 0 < f̂(0) so the division is not
    by zero. The text's conditions are taken to include the four certificate conditions, so
    the bound is realised by an admissible function.
18. Rescaled witness: g(x) = (√3/2) f((√3/2)^{1/2} x) is written with Real.sqrt, since the base
    √3/2 is positive. The existence form "some certificate f gives g" matches the text, which
    sets g from the f of its Theorem; it is not a universal statement over all f.
    The condition |x| ≥ (2/√3)^{1/2} is written as Real.sqrt (2/√3) ≤ |x|.
19. Abstract sentence of the atomic paper: stated as the conjunction of the lattice's local
    finiteness and density one with the universal minimality over all locally finite
    density-one sets. "Density-one triangular lattice" is read as the lattice A with
    DensityOne A.
-/

end

end ReaderC
