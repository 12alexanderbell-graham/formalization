import Mathlib

/-! Target O, run 2026-12-02T1628Z: readers A, B, C of lattice, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/lattice/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T1628Z/O/lattice/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1628Z/O/lattice/C/reading.lean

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
