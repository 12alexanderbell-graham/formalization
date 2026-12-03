import Mathlib

/-!
# Reader A: radial continuum phase transitions (O147)

Two papers, kept in separate namespaces:
* `ReaderA.Singularity` reads `singularity.tex` (divergent core, free cube centred at the origin);
* `ReaderA.Algebraic` reads `algebraic.tex` (bounded continuous potential, cube with a corner at
  the origin, algebraic tail bound).

Positions live in `EuclideanSpace ℝ (Fin 3)`, whose `volume` is Lebesgue measure; configurations of
`N` particles are maps `Fin N → EuclideanSpace ℝ (Fin 3)` with the product (Lebesgue) measure.
Partition functions are taken in `ℝ≥0∞` with `lintegral`.
-/

open MeasureTheory Filter Topology Set Asymptotics

open scoped ENNReal

namespace ReaderA

/-- Physical space `ℝ³` with the Euclidean norm. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Paper 1: `singularity.tex` -/

namespace Singularity

/-- `Λ_L = [-L/2, L/2]³`. -/
def cube (L : ℝ) : Set E3 := {x | ∀ k : Fin 3, x k ∈ Icc (-L / 2) (L / 2)}

/-- `U_N^Φ(x_1,…,x_N) = Σ_{i<j} φ(|x_i - x_j|)`, as a real number. It is the true energy only on
configurations without coincident points; on those with a coincidence the true energy is `+∞`,
which is handled in `boltzmann` (the junk value `φ 0` is never used). -/
noncomputable def energy (φ : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then φ ‖x i - x j‖ else 0

open Classical in
/-- Boltzmann factor `e^{-β U_N^Φ}` with `Φ(0) = +∞` and `e^{-β∞} = 0`: it is `0` exactly on
configurations with two coincident points (where some `Φ(x_i - x_j) = +∞`, hence `U = +∞` since
all other terms are finite), and `exp(-β U)` otherwise. -/
noncomputable def boltzmann (φ : ℝ → ℝ) (β : ℝ) {N : ℕ} (x : Fin N → E3) : ℝ≥0∞ :=
  if Function.Injective x then ENNReal.ofReal (Real.exp (-β * energy φ x)) else 0

/-- `Z_{Λ_L,N}^Φ(β) = (1/N!) ∫_{Λ_L^N} e^{-β U_N^Φ} dx_1⋯dx_N`, with `Z_{Λ,0} = 1`, in `ℝ≥0∞`. -/
noncomputable def Z (φ : ℝ → ℝ) (L β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  if N = 0 then 1 else
    ((N.factorial : ℝ≥0∞))⁻¹ *
      ∫⁻ x in Set.pi Set.univ (fun _ : Fin N => cube L), boltzmann φ β x

/-- Admissibility of `Φ(x) = φ(|x|)`. The real function `φ` represents `Φ` off the origin;
`Φ(0) = +∞` is built into `boltzmann`. -/
structure Admissible (φ : ℝ → ℝ) : Prop where
  /-- `Φ` is Borel measurable (changing `Φ` at the single point `0` does not affect this). -/
  measurable : Measurable (fun x : E3 => φ ‖x‖)
  /-- `φ` is locally bounded on `(0,∞)` (bounded on every `[a,b]` with `a > 0`). -/
  locallyBounded : ∀ a b : ℝ, 0 < a → ∃ K : ℝ, ∀ r ∈ Icc a b, |φ r| ≤ K
  /-- (i) `φ(r) → +∞` as `r ↓ 0`. -/
  core : Tendsto φ (𝓝[>] 0) atTop
  /-- (ii) an attractive interval. -/
  attractive : ∃ r₁ r₂ a : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < a ∧ ∀ r ∈ Icc r₁ r₂, φ r ≤ -a
  /-- (iii) `∫_R^∞ r² |φ(r)| dr < ∞` for some finite `R`. -/
  tail : ∃ R : ℝ, ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ 2 * |φ r|) < ∞
  /-- (iv) stability `U_N^Φ ≥ -BN` for every `N` and every configuration in `ℝ³`
  (configurations with a coincidence have `U = +∞` and satisfy it trivially). -/
  stable : ∃ B : ℝ, ∀ (N : ℕ) (x : Fin N → E3), Function.Injective x → -B * N ≤ energy φ x

/-- "`L^{-3} log Z_{Λ_L,⌊ρL³⌋}^Φ(β) → v` as `L → ∞`" with `v` real (so the limit exists and is
finite). Eventually `Z` is neither `0` nor `∞`, so `Real.log` and `ENNReal.toReal` are faithful. -/
def FreeEnergyLimit (φ : ℝ → ℝ) (β ρ v : ℝ) : Prop :=
  (∀ᶠ L in atTop, Z φ L β ⌊ρ * L ^ 3⌋₊ ≠ 0 ∧ Z φ L β ⌊ρ * L ^ 3⌋₊ ≠ ∞) ∧
    Tendsto (fun L : ℝ => (L ^ 3)⁻¹ * Real.log (Z φ L β ⌊ρ * L ^ 3⌋₊).toReal) atTop (𝓝 v)

/-- Theorem `thm:main` of `singularity.tex`. `f β ρ` is `f_Φ(β,ρ) = -(1/β)·lim`, i.e. the limit
equals `-β f β ρ`; it is determined by the limit for `β, ρ > 0`. -/
theorem reading_singularity_main :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ (φ =o[atTop] fun r : ℝ => (r ^ 3)⁻¹) ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      ∃ βc ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      ∃ f : ℝ → ℝ → ℝ,
        (∀ β : ℝ, 0 < β → ∀ ρ : ℝ, 0 < ρ → FreeEnergyLimit φ β ρ (-β * f β ρ)) ∧
        ∀ ρ ∈ Ioo a b, ∃ dMinus dPlus : ℝ,
          HasDerivWithinAt (fun β => f β ρ) dMinus (Iic βc) βc ∧
          HasDerivWithinAt (fun β => f β ρ) dPlus (Ici βc) βc ∧
          dPlus < dMinus := sorry

end Singularity

/-! ## Paper 2: `algebraic.tex` -/

namespace Algebraic

/-- `Λ_L = [0, L]³`. -/
def cube (L : ℝ) : Set E3 := {x | ∀ k : Fin 3, x k ∈ Icc 0 L}

/-- `U^φ(x_1,…,x_N) = Σ_{i<j} φ(|x_i - x_j|)`; here `φ` is finite at `0`, so every
configuration (coincident points included) has a real energy. -/
noncomputable def energy (φ : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then φ ‖x i - x j‖ else 0

/-- `Z^φ_{L,N}(β) = (1/N!) ∫_{Λ_L^N} exp(-β U^φ)`, with `Z^φ_{L,0} = 1`, in `ℝ≥0∞`. -/
noncomputable def Z (φ : ℝ → ℝ) (L β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  if N = 0 then 1 else
    ((N.factorial : ℝ≥0∞))⁻¹ *
      ∫⁻ x in Set.pi Set.univ (fun _ : Fin N => cube L),
        ENNReal.ofReal (Real.exp (-β * energy φ x))

/-- Cardinalities of subsets of `[0,L]³` whose distinct points are at mutual distance `≥ 1`.
Such a subset of a compact set is finite, so finsets are all of them. -/
def packingCards (L : ℝ) : Set ℕ :=
  {n | ∃ X : Finset E3, (X : Set E3) ⊆ cube L ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) ∧ X.card = n}

/-- `p` is the packing constant: there is `M : ℝ → ℕ` with `M L` the maximum of
`packingCards L` (as `IsGreatest`, no `sSup`) and `M L / L³ → p`. Since `IsGreatest` pins `M L`
and limits are unique, at most one `p` satisfies this; `reading_packing` gives one. -/
def IsPackingConstant (p : ℝ) : Prop :=
  ∃ M : ℝ → ℕ, (∀ L : ℝ, IsGreatest (packingCards L) (M L)) ∧
    Tendsto (fun L : ℝ => (M L : ℝ) / L ^ 3) atTop (𝓝 p)

/-- Lemma `f:packing`: `M_L` exists (the maximum is attained), and `p = lim M_L / L³` exists and
lies in `(0, ∞)`. -/
theorem reading_packing :
    (∀ L : ℝ, ∃ M : ℕ, IsGreatest (packingCards L) M) ∧
      ∃ p : ℝ, IsPackingConstant p ∧ 0 < p := sorry

/-- "`(1/(βL³)) log Z^φ_{L,⌊ρL³⌋}(β) → v` as `L → ∞`" with `v` real;
eventually `Z` is neither `0` nor `∞`, so `Real.log` and `ENNReal.toReal` are faithful.
Then `f(β,ρ) = -v`. -/
def FreeEnergyLimit (φ : ℝ → ℝ) (β ρ v : ℝ) : Prop :=
  (∀ᶠ L in atTop, Z φ L β ⌊ρ * L ^ 3⌋₊ ≠ 0 ∧ Z φ L β ⌊ρ * L ^ 3⌋₊ ≠ ∞) ∧
    Tendsto (fun L : ℝ => (β * L ^ 3)⁻¹ * Real.log (Z φ L β ⌊ρ * L ^ 3⌋₊).toReal) atTop
      (𝓝 v)

/-- The potential part of `thm:main`: `φ : [0,∞) → ℝ` bounded and continuous (modelled as a real
function on `ℝ`, continuous and bounded on `Ici 0`; only its values on `[0,∞)` are ever used),
stability with constant `B > 0` for every `N` and every configuration in `ℝ³`, and the tail bound
`|φ(r)| ≤ C r^{-3-1/32}` for `r ≥ 1` (real power of a positive base). -/
def GoodPotential (φ : ℝ → ℝ) (B C : ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ (∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → |φ r| ≤ K) ∧ 0 < B ∧ 0 < C ∧
    (∀ (N : ℕ) (x : Fin N → E3), -B * N ≤ energy φ x) ∧
    (∀ r : ℝ, 1 ≤ r → |φ r| ≤ C * r ^ (-3 - 1 / 32 : ℝ))

/-- Theorem `thm:main` of `algebraic.tex`. The interval is `I = (5p/3 - δ, 5p/3 + δ) ⊆ (0,∞)`;
for each `ρ ∈ I`, `f` is `β ↦ f(β,ρ)`. -/
theorem reading_algebraic_main :
    ∃ φ : ℝ → ℝ, ∃ B C : ℝ, GoodPotential φ B C ∧
      ∀ p : ℝ, IsPackingConstant p →
      ∃ δ : ℝ, 0 < δ ∧ Ioo (5 * p / 3 - δ) (5 * p / 3 + δ) ⊆ Ioi 0 ∧
      ∃ βc ∈ Icc (7 / 8 : ℝ) (9 / 8),
      ∀ ρ ∈ Ioo (5 * p / 3 - δ) (5 * p / 3 + δ),
        ∃ f : ℝ → ℝ,
          (∀ β : ℝ, 0 < β → FreeEnergyLimit φ β ρ (-f β)) ∧
          ∃ dMinus dPlus : ℝ,
            HasDerivWithinAt f dMinus (Iic βc) βc ∧
            HasDerivWithinAt f dPlus (Ici βc) βc ∧
            dPlus < dMinus := sorry

/-- Last sentence of `thm:main`: `f(·,ρ)` is not differentiable at `β_c` (for any `f` agreeing
with the free energy on `β > 0`, which is a neighbourhood of `β_c`). -/
theorem reading_algebraic_not_differentiable :
    ∃ φ : ℝ → ℝ, ∃ B C : ℝ, GoodPotential φ B C ∧
      ∀ p : ℝ, IsPackingConstant p →
      ∃ δ : ℝ, 0 < δ ∧ Ioo (5 * p / 3 - δ) (5 * p / 3 + δ) ⊆ Ioi 0 ∧
      ∃ βc ∈ Icc (7 / 8 : ℝ) (9 / 8),
      ∀ ρ ∈ Ioo (5 * p / 3 - δ) (5 * p / 3 + δ),
        (∃ f : ℝ → ℝ, ∀ β : ℝ, 0 < β → FreeEnergyLimit φ β ρ (-f β)) ∧
        ∀ f : ℝ → ℝ, (∀ β : ℝ, 0 < β → FreeEnergyLimit φ β ρ (-f β)) →
          ¬ DifferentiableAt ℝ f βc := sorry

/-- The fixed-density case `ρ = 5p/3`. -/
theorem reading_algebraic_fixed_density :
    ∃ φ : ℝ → ℝ, ∃ B C : ℝ, GoodPotential φ B C ∧
      ∀ p : ℝ, IsPackingConstant p →
      ∃ βc ∈ Icc (7 / 8 : ℝ) (9 / 8),
        ∃ f : ℝ → ℝ,
          (∀ β : ℝ, 0 < β → FreeEnergyLimit φ β (5 * p / 3) (-f β)) ∧
          ∃ dMinus dPlus : ℝ,
            HasDerivWithinAt f dMinus (Iic βc) βc ∧
            HasDerivWithinAt f dPlus (Ici βc) βc ∧
            dPlus < dMinus := sorry

end Algebraic

end ReaderA

/-
Ambiguities and choices (reader A).

Common.
* Space and measure: `EuclideanSpace ℝ (Fin 3)` (Euclidean norm `|x|`), whose `volume` is Lebesgue
  measure; `(ℝ³)^N` is `Fin N → EuclideanSpace ℝ (Fin 3)` with the product measure `volume`, and
  `Λ^N` is `Set.pi univ (fun _ => cube L)`. `Z` is a `lintegral` in `ℝ≥0∞`, with `Z_{Λ,0} = 1`
  set explicitly by an `if N = 0` (the integral would give `1` anyway).
* Free energy "when the limit exists": never through `lim`. The predicate `FreeEnergyLimit φ β ρ v`
  says that eventually `Z ≠ 0` and `Z ≠ ∞` (so `ENNReal.toReal` and `Real.log` are not junk) and
  that the real quantity tends to the real number `v` (existence and finiteness). `L → ∞` through
  the reals (`atTop` on `ℝ`), `⌊ρL³⌋` is `Nat.floor`. `f` is then existentially quantified as a
  function whose values for `β > 0` are pinned by the limit (limits in `ℝ` are unique).
* One-sided derivatives in `β` at fixed `ρ`: `HasDerivWithinAt … (Iic βc) βc` (left) and
  `… (Ici βc) βc` (right) with explicit real values, so both exist and are finite; the
  strict jump is `D^+ < D^-`. Values of `f` at `β ≤ 0` are irrelevant (derivatives are local
  and `βc > 0`).
* The interval `I`: "nonempty open interval `I ⊂ (0,∞)`" is `Ioo a b` with `0 ≤ a < b`
  (an unbounded open interval contains a bounded one, so nothing is lost).

singularity.tex.
* `+∞` at the origin: `φ : ℝ → ℝ` is real; the value `φ 0` is never used. `Φ(0) = +∞` and
  `e^{-β∞} = 0` are encoded by a Boltzmann factor equal to `0` on configurations with two
  coincident points (`¬ Function.Injective x`), and `exp(-β Σ_{i<j} φ(|x_i - x_j|))` otherwise.
  For `β > 0` this is exactly `e^{-βU}` with `U = +∞` at a coincidence.
* Borel measurability of `Φ`: `Measurable (fun x => φ ‖x‖)` on `ℝ³` (modifying at the single
  point `0` does not change measurability). "finite and locally bounded on `(0,∞)`": finite is
  automatic (real values); locally bounded is boundedness on each `[a,b]`, `a > 0`.
* (iii): `∫⁻_{Ioi R} ofReal (r²|φ r|) < ∞` for some real `R` (non-negative integrand, so the
  lower Lebesgue integral is the printed integral).
* (iv): `U_N^Φ ≥ -BN` for every `N` and every injective configuration in `ℝ³` (non-injective
  ones have `U = +∞`); `B` real (finite). Not restricted to the cube.
* `φ(r) = o(r^{-3})`: `φ =o[atTop] (fun r => (r ^ 3)⁻¹)`.
* `β_c ∈ (1/2, 3/2)` open, one `β_c` and one potential for all `ρ ∈ I`; the limit is asserted
  for every `β > 0` and every `ρ > 0`, not just `ρ ∈ I`.

algebraic.tex.
* `φ : [0,∞) → ℝ` bounded continuous: a function `ℝ → ℝ` that is `ContinuousOn (Ici 0)` and
  bounded on `Ici 0`; energies only evaluate `φ` at norms, so values at negative arguments never
  matter. Coincident points are allowed (they contribute `φ 0`).
* Stability "as printed": `Σ_{i<j} φ(|x_i - x_j|) ≥ -BN` for every `N` and every configuration
  in `ℝ³` (not only in the cube); `B, C` real and positive.
* Tail: `|φ r| ≤ C * r ^ (-3 - 1/32 : ℝ)` for `r ≥ 1` with `Real.rpow` at the positive base `r`.
* `Λ_L = [0,L]³`. `f(β,ρ) = -lim (1/(βL³)) log Z`, so `FreeEnergyLimit φ β ρ (-f β)`.
* `M_L` is a maximum: stated as `IsGreatest (packingCards L) (M L)` (no `sSup`), with `X` ranging
  over finsets (a 1-separated subset of a compact set is finite, so no subset is lost). The set
  is nonempty (empty `X`) for every real `L`, and for `L < 0` the cube is empty and `M_L = 0`.
* `p` via the predicate `IsPackingConstant p` (`M L / L³ → p` through the reals, division at
  `L = 0` irrelevant for `atTop`). Not vacuous: `reading_packing` (Lemma `f:packing`) asserts
  existence of the maxima and of a `p ∈ (0,∞)` satisfying the predicate, and the predicate has
  at most one solution (`M` is pinned by `IsGreatest`, limits are unique). `thm:main` is stated
  for every `p` satisfying the predicate.
* "open interval `I ⊂ (0,∞)` centered at `5p/3`": `Ioo (5p/3 - δ) (5p/3 + δ)` with `δ > 0` and
  contained in `Ioi 0`. `β_c ∈ [7/8, 9/8]` closed, common to all `ρ ∈ I`. For each `ρ ∈ I` the
  limit exists and is finite for every `β > 0` (not asserted for `ρ ∉ I`).
* "In particular, `f(·,ρ)` is not differentiable at `β_c`": separate theorem, for every `f`
  matching the limit on `β > 0` (an open neighbourhood of `β_c`), `¬ DifferentiableAt ℝ f βc`;
  existence of such an `f` is also asserted so the universal statement is not vacuous.
* Fixed density `ρ = 5p/3`: separate theorem with the same potential bounds, one
  `β_c ∈ [7/8, 9/8]`, limit for every `β > 0` and the strict jump.
-/
