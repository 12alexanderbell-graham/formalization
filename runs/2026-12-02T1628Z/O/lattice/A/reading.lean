import Mathlib

/-!
# Reader A: triangular-lattice universal optimality and the planar Cohn–Elkies certificate (O111)

Blind reading of two excerpts: the abstract and introduction of "An atomic certificate for
triangular-lattice universal optimality", and the abstract and introduction of
"A sharp Fourier certificate for planar circle packing". Statements only; theorems are `sorry`.
-/

namespace ReaderA

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform ContDiff Topology SchwartzMap

noncomputable section

/-- The plane `ℝ²` (Euclidean). -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- `b = √3 / 2`. -/
def b : ℝ := Real.sqrt 3 / 2

/-- `A = b^{-1/2} {m(1,0) + n(1/2, b) : m, n ∈ ℤ}`, the triangular lattice of covolume one. -/
def latticeA : Set E2 :=
  {x | ∃ m n : ℤ, x = b ^ (-(1 / 2 : ℝ)) • ((m : ℝ) • !₂[1, 0] + (n : ℝ) • !₂[1 / 2, b])}

/-- `B_R`, the closed disk of radius `R` centered at the origin. -/
def diskB (R : ℝ) : Set E2 := Metric.closedBall 0 R

/-- A locally finite subset of `ℝ²`: it meets every compact set in a finite set. -/
def IsLocallyFiniteSet (C : Set E2) : Prop :=
  ∀ K : Set E2, IsCompact K → (C ∩ K).Finite

/-- `N_R = #(C ∩ B_R)`; meaningful (not the junk value `0` of `ncard`) when `C` is locally
finite, since then `C ∩ B_R` is finite. -/
def countN (C : Set E2) (R : ℝ) : ℕ := (C ∩ diskB R).ncard

/-- Centered disk density one: `N_R / (π R²) → 1` as `R → ∞`. -/
def HasCenteredDiskDensityOne (C : Set E2) : Prop :=
  Tendsto (fun R : ℝ => (countN C R : ℝ) / (Real.pi * R ^ 2)) atTop (𝓝 1)

/-- Completely monotone on `(0, ∞)`: `g` is `C^∞` on the open set `(0, ∞)`, nonnegative there,
and `(-1)^j g^{(j)}(t) ≥ 0` for all `j` and `t > 0`, where `g^{(j)}` is
`iteratedDerivWithin j g (Ioi 0)` (the genuine derivative, as `g` is smooth on this open set). -/
def IsCompletelyMonotone (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g (Ioi 0) ∧ (∀ t : ℝ, 0 < t → 0 ≤ g t) ∧
    ∀ (j : ℕ) (t : ℝ), 0 < t → 0 ≤ (-1 : ℝ) ^ j * iteratedDerivWithin j g (Ioi 0) t

/-- The finite-disk sum over ordered pairs of distinct points of `C ∩ B_R` of `g(|x - y|²)`,
in `ℝ≥0∞` (a `tsum` of nonnegative terms; finite sum when `C ∩ B_R` is finite). -/
def pairSum (g : ℝ → ℝ) (C : Set E2) (R : ℝ) : ℝ≥0∞ :=
  ∑' p : {p : E2 × E2 // p.1 ∈ C ∩ diskB R ∧ p.2 ∈ C ∩ diskB R ∧ p.1 ≠ p.2},
    ENNReal.ofReal (g (‖p.1.1 - p.1.2‖ ^ 2))

/-- Lower energy per particle `E_g(C) = liminf_{R → ∞} (1/N_R) ∑_{x ≠ y} g(|x-y|²)`, in `ℝ≥0∞`. -/
def lowerEnergy (g : ℝ → ℝ) (C : Set E2) : ℝ≥0∞ :=
  liminf (fun R : ℝ => pairSum g C R / (countN C R : ℝ≥0∞)) atTop

/-- The lattice series `∑_{a ∈ A \ {0}} g(|a|²)` in `ℝ≥0∞`. -/
def latticeEnergy (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∑' a : ↥(latticeA \ {0}), ENNReal.ofReal (g (‖(a : E2)‖ ^ 2))

/-- The Gaussian `k_α(x) = exp(-π α |x|²)`. -/
def gaussK (α : ℝ) (x : E2) : ℝ := Real.exp (-(Real.pi * α * ‖x‖ ^ 2))

/-- The dual lattice `A* = {ξ : ξ · a ∈ ℤ for every a ∈ A}`. -/
def dualLattice : Set E2 :=
  {ξ | ∀ a ∈ latticeA, ∃ z : ℤ, inner ℝ ξ a = (z : ℝ)}

/-- Radial: the value depends only on `|x|`. -/
def IsRadial (f : E2 → ℝ) : Prop :=
  ∀ x y : E2, ‖x‖ = ‖y‖ → f x = f y

/-- `f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx` for a real-valued `f`, via Mathlib's `𝓕` on `E2 → ℂ`. -/
def hat (f : E2 → ℝ) : E2 → ℂ := 𝓕 (fun x => (f x : ℂ))

/-- A complex number that is real and nonnegative. -/
def IsNonnegReal (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- Cohn–Elkies admissibility (in the Schwartz class) for disks of radius `1/2`:
`f̂ ≥ 0`, `f̂(0) > 0`, `f(x) ≤ 0` for `|x| ≥ 1`. -/
def IsCEAdmissible (f : 𝓢(E2, ℝ)) : Prop :=
  (∀ ξ, IsNonnegReal (hat f ξ)) ∧ 0 < (hat f 0).re ∧ ∀ x : E2, 1 ≤ ‖x‖ → f x ≤ 0

/-- The Cohn–Elkies bound `vol B(0,1/2) · f(0) / f̂(0)` (denominator positive for admissible `f`). -/
def ceBound (f : 𝓢(E2, ℝ)) : ℝ :=
  (volume (Metric.ball (0 : E2) (1 / 2))).toReal * f 0 / (hat f 0).re

/-! ## Atomic paper -/

/-- Theorem (Universal energy minimum): the inequality and the equality `= E_g(A)`. -/
theorem reading_universal_energy_minimum (g : ℝ → ℝ) (hg : IsCompletelyMonotone g)
    (C : Set E2) (hC : IsLocallyFiniteSet C) (hd : HasCenteredDiskDensityOne C) :
    latticeEnergy g ≤ lowerEnergy g C ∧ latticeEnergy g = lowerEnergy g latticeA := sorry

/-- The equality `∑_{a ∈ A \ {0}} g(|a|²) = E_g(A)` read as a statement about the lattice itself,
together with the fact that `A` is an admissible competitor. -/
theorem reading_lattice_energy (g : ℝ → ℝ) (hg : IsCompletelyMonotone g) :
    IsLocallyFiniteSet latticeA ∧ HasCenteredDiskDensityOne latticeA ∧
      lowerEnergy g latticeA = latticeEnergy g := sorry

/-- Theorem (Sharp Gaussian minorants). -/
theorem reading_sharp_gaussian_minorants (α : ℝ) (hα : 0 < α) :
    ∃ f : 𝓢(E2, ℝ), IsRadial f ∧
      (∀ x : E2, f x ≤ gaussK α x) ∧ (∀ ξ : E2, IsNonnegReal (hat f ξ)) ∧
      (∀ a ∈ latticeA \ {0}, f a = gaussK α a) ∧
      (∀ w ∈ dualLattice \ {0}, hat f w = 0) := sorry

/-- The atomic abstract's first sentence: the density-one triangular lattice (itself a locally
finite configuration of centered disk density one) minimizes the lower energy per particle for
every nonnegative completely monotone function of squared distance. -/
theorem reading_atomic_abstract :
    IsLocallyFiniteSet latticeA ∧ HasCenteredDiskDensityOne latticeA ∧
      ∀ g : ℝ → ℝ, IsCompletelyMonotone g →
        ∀ C : Set E2, IsLocallyFiniteSet C → HasCenteredDiskDensityOne C →
          lowerEnergy g latticeA ≤ lowerEnergy g C := sorry

/-! ## Packing paper -/

/-- Theorem (Sharp Fourier certificate). -/
theorem reading_sharp_fourier_certificate :
    ∃ f : 𝓢(E2, ℝ), IsRadial f ∧
      hat f 0 = 1 ∧ f 0 = 2 / Real.sqrt 3 ∧
      (∀ ξ : E2, IsNonnegReal (hat f ξ)) ∧ (∀ x : E2, 1 ≤ ‖x‖ → f x ≤ 0) := sorry

/-- Packing abstract, first sentence: the two-point (Cohn–Elkies) bound of some admissible
real radial Schwartz function equals `π/(2√3)`. -/
theorem reading_packing_abstract :
    ∃ f : 𝓢(E2, ℝ), IsRadial f ∧ IsCEAdmissible f ∧
      ceBound f = Real.pi / (2 * Real.sqrt 3) := sorry

/-- Stronger reading of "attains the optimal density": `π/(2√3)` is the least value of the
Cohn–Elkies bound over admissible Schwartz functions (the lower bound being the classical
consequence of the Cohn–Elkies theorem and the triangular lattice packing). -/
theorem reading_packing_abstract_isLeast :
    IsLeast {B : ℝ | ∃ f : 𝓢(E2, ℝ), IsCEAdmissible f ∧ ceBound f = B}
      (Real.pi / (2 * Real.sqrt 3)) := sorry

/-- The rescaled equal-origin witness: `g(0) = ĝ(0) = 1`, `ĝ ≥ 0`, `g(x) ≤ 0` for
`|x| ≥ (2/√3)^{1/2}`. -/
theorem reading_rescaled_witness :
    ∃ g : 𝓢(E2, ℝ), IsRadial g ∧
      g 0 = 1 ∧ hat g 0 = 1 ∧ (∀ ξ : E2, IsNonnegReal (hat g ξ)) ∧
      ∀ x : E2, (2 / Real.sqrt 3) ^ (1 / 2 : ℝ) ≤ ‖x‖ → g x ≤ 0 := sorry

/-- The same witness, explicitly as `g(x) = (√3/2) f((√3/2)^{1/2} x)` for a certificate `f`
of the Sharp Fourier certificate theorem. -/
theorem reading_rescaled_witness_from_f :
    ∃ f : 𝓢(E2, ℝ), IsRadial f ∧
      hat f 0 = 1 ∧ f 0 = 2 / Real.sqrt 3 ∧
      (∀ ξ : E2, IsNonnegReal (hat f ξ)) ∧ (∀ x : E2, 1 ≤ ‖x‖ → f x ≤ 0) ∧
      let g : E2 → ℝ := fun x => Real.sqrt 3 / 2 * f ((Real.sqrt 3 / 2) ^ (1 / 2 : ℝ) • x)
      (∃ G : 𝓢(E2, ℝ), ⇑G = g) ∧
      g 0 = 1 ∧ hat g 0 = 1 ∧ (∀ ξ : E2, IsNonnegReal (hat g ξ)) ∧
      ∀ x : E2, (2 / Real.sqrt 3) ^ (1 / 2 : ℝ) ≤ ‖x‖ → g x ≤ 0 := sorry

end

end ReaderA

/-
Ambiguities and choices.

* Plane: `EuclideanSpace ℝ (Fin 2)`, so `‖x‖` is the Euclidean norm `|x|` and `inner ℝ ξ a` is
  `ξ · a`.
* Lattice `A`: literally `b^{-1/2} · (m (1,0) + n (1/2, b))` with `b = √3/2`, written with
  `Real.rpow` at the positive base `b` (no negative-base junk) and the `!₂[·,·]` notation.
* `B_R` = `Metric.closedBall 0 R` (closed disk).
* Locally finite: finite intersection with every compact set (in `ℝ²` this is the same as
  finitely many points in every bounded set / every point has a neighborhood with finitely
  many points).
* `N_R` = `ncard (C ∩ B_R)`. `ncard` is `0` on infinite sets, but every theorem assumes `C`
  locally finite, so `C ∩ B_R` (compact `B_R`) is finite and `N_R` is the true count.
* Density one: `N_R / (π R²) → 1` along `atTop` on `ℝ`. Division by `π R²` is only junk at
  `R = 0`, irrelevant for a limit at infinity. Density is a separate predicate; theorems
  assume local finiteness and density one together, as the text's definition is for locally
  finite sets.
* Completely monotone: `g : ℝ → ℝ`, only its values on `(0, ∞)` matter; smooth means
  `ContDiffOn ℝ ∞ g (Ioi 0)` (`C^∞`, `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`); the `j`-th derivative is
  `iteratedDerivWithin j g (Ioi 0)`, which is the genuine iterated derivative on the open
  set `(0, ∞)` because `g` is smooth there (no junk zero derivative). Nonnegativity (the
  codomain `[0, ∞)`) is stated explicitly though it is also the `j = 0` case.
* Lower energy: the ordered-pair sum is a `tsum` in `ℝ≥0∞` over pairs `(x, y)` of points of
  `C ∩ B_R` with `x ≠ y` (so `|x - y|² > 0` and only values of `g` on `(0, ∞)` are used);
  `ENNReal.ofReal` is faithful since `g ≥ 0` there. The quotient by `N_R` is in `ℝ≥0∞`, where
  `x / 0` is `⊤` or `0` (junk); but density one forces `N_R > 0` for all large `R`, and
  `liminf ... atTop` only sees eventual values, so this junk never affects `E_g`. The
  `liminf` is taken in the complete lattice `ℝ≥0∞`, so it always exists and may be `⊤`
  (no boundedness side conditions).
* Lattice energy: a `tsum` over `A \ {0}` in `ℝ≥0∞`, i.e. the supremum of finite partial sums,
  which is `⊤` exactly when the real series diverges (no junk `0` of a divergent real `tsum`).
* Universal energy minimum: stated with both conjuncts; "= E_g(A)" is also stated separately
  as a statement about the lattice, together with `A` being locally finite of density one
  (so that `E_g(A)` is the lower energy of a legitimate competitor).
* Fourier transform: Mathlib's `𝓕` (`Real.fourier_eq`: `𝓕 f w = ∫ v, 𝐞 (-⟪v, w⟫) • f v` with
  `𝐞 t = exp(2πit)`), applied to the complexification `x ↦ (f x : ℂ)`. This is exactly the
  paper's `∫ f(x) e^{-2πi x·ξ} dx` with Lebesgue measure (`volume` on `EuclideanSpace`).
  For Schwartz `f` the integral converges, so no junk value from non-integrability.
* "`f̂ ≥ 0`" on a complex-valued transform: written as `IsNonnegReal` (imaginary part zero and
  real part nonnegative). `f̂ = 0` and `f̂(0) = 1` are complex equalities.
* Real radial Schwartz function: `f : 𝓢(E2, ℝ)` (`SchwartzMap`, real-valued) with
  `IsRadial f` (`|x| = |y| → f x = f y`).
* Dual lattice: `{ξ | ∀ a ∈ A, ∃ z : ℤ, ξ · a = z}`, literally.
* `k_α(x) = exp(-π α |x|²)`.
* The remark on the `α ≥ 1` construction (two `20 × 20` interpolation blocks) is not formalized.
* Atomic abstract's first sentence: `A` is a locally finite configuration of density one and
  its lower energy is at most that of every such configuration, for every completely monotone
  `g` ("nonnegative" is part of `IsCompletelyMonotone`). "The comparison includes infinite
  energies" is built in via `ℝ≥0∞`.
* Packing paper: the upper covered-area density is not formalized. The Cohn–Elkies bound for
  disks of radius `1/2` is `vol B(0, 1/2) · f(0) / f̂(0)`, with `vol` = `volume` of the open ball
  (finite, so `toReal` is honest) and the denominator the real part of `f̂(0)`, which is real and
  positive under `IsCEAdmissible` (no division by zero). Admissibility in `IsCEAdmissible`
  does not require radiality; the attainment theorem additionally asks `f` radial, as the
  paper's certificate is.
* "Attains the optimal density `π/(2√3)`": stated as existence of an admissible `f` whose bound
  equals `π/(2√3)`, and separately (stronger) as `IsLeast` of the set of bounds, since
  "optimal" suggests no admissible function can do better.
* Rescaled witness: existence of a real radial Schwartz `g` with the four properties, and
  separately with `g` given explicitly by the paper's rescaling of a certificate `f`
  (stated on plain functions, with a witness that `g` is a Schwartz map). The threshold
  `(2/√3)^{1/2}` and the factor `(√3/2)^{1/2}` use `rpow` at positive bases.
-/
