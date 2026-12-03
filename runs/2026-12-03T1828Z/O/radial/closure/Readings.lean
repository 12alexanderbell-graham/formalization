import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReaderB

/-! Radial continuum phase transitions, two papers read separately. -/

/-- Configuration space point: R^3 with the Euclidean norm. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Generic free-energy statement. `Z L N β` is a partition function with values in `ℝ≥0∞`.
`FreeEnergyLim Z ρ β v` says: eventually the partition function at `N = ⌊ρ L^3⌋` is strictly
positive and finite (so the real logarithm is never applied to 0 and `toReal` never to `⊤`),
and `-(1/(β L^3)) * log Z` tends to the real number `v` as `L → ∞` through the reals. -/
def FreeEnergyLim (Z : ℝ → ℕ → ℝ → ℝ≥0∞) (ρ β v : ℝ) : Prop :=
  (∀ᶠ L : ℝ in atTop, 0 < Z L ⌊ρ * L ^ 3⌋₊ β ∧ Z L ⌊ρ * L ^ 3⌋₊ β < ⊤) ∧
  Tendsto (fun L : ℝ => -(1 / (β * L ^ 3)) * Real.log (Z L ⌊ρ * L ^ 3⌋₊ β).toReal)
    atTop (𝓝 v)

/-- `f` is the free energy at density `ρ`: for every `β > 0` the limit exists and equals `f β`. -/
def IsFreeEnergy (Z : ℝ → ℕ → ℝ → ℝ≥0∞) (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → FreeEnergyLim Z ρ β (f β)

/-- Finite one-sided derivatives at `βc` with `D⁻ > D⁺`. -/
def StrictJump (f : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∃ a b : ℝ, HasDerivWithinAt f a (Iic βc) βc ∧ HasDerivWithinAt f b (Ici βc) βc ∧ b < a

/-! ### Paper 1: divergent core -/
namespace P1

/-- The cube `[-L/2, L/2]^3`. -/
def cube (L : ℝ) : Set E3 := {x | ∀ k, x k ∈ Icc (-L / 2) (L / 2)}

/-- `Φ(x) = ph(|x|)` with `Φ(0) = +∞`, valued in `EReal`. -/
noncomputable def Phi (ph : ℝ → ℝ) (x : E3) : EReal :=
  if x = 0 then ⊤ else ((ph ‖x‖ : ℝ) : EReal)

/-- `U_N^Φ(x_1,…,x_N) = Σ_{i<j} Φ(x_i - x_j)` in `EReal`; it is `⊤` iff two points coincide
(no `⊥` occurs, so the sum is unambiguous). -/
noncomputable def U (ph : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) : EReal :=
  ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), Phi ph (x p.1 - x p.2)

/-- Boltzmann factor `e^{-β U}` with `e^{-β ∞} = 0` (`EReal.exp ⊥ = 0`). -/
noncomputable def boltz (ph : ℝ → ℝ) (β : ℝ) {N : ℕ} (x : Fin N → E3) : ℝ≥0∞ :=
  EReal.exp ((-(β : EReal)) * U ph x)

/-- `Z_{Λ_L,N}^Φ(β)` in `ℝ≥0∞`; `Z_{Λ,0} = 1`. -/
noncomputable def Z (ph : ℝ → ℝ) (L : ℝ) (N : ℕ) (β : ℝ) : ℝ≥0∞ :=
  if N = 0 then 1 else
    ((N.factorial : ℕ) : ℝ≥0∞)⁻¹ *
      ∫⁻ x in Set.pi univ (fun _ : Fin N => cube L), boltz ph β x

/-- Admissibility, conditions (i)-(iv) plus Borel measurability of `Φ`, finiteness and local
boundedness of `ph` on `(0,∞)`. `ph` is a real function on all of `ℝ` of which only values on
`(0,∞)` matter. -/
structure Admissible (ph : ℝ → ℝ) : Prop where
  meas : Measurable (Phi ph)
  locBdd : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, ∀ r ∈ Icc a b, |ph r| ≤ C
  core : Tendsto ph (𝓝[>] 0) atTop
  attract : ∃ r₁ r₂ a : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < a ∧ ∀ r ∈ Icc r₁ r₂, ph r ≤ -a
  tail : ∃ R : ℝ, 0 < R ∧ IntegrableOn (fun r : ℝ => r ^ 2 * |ph r|) (Ioi R)
  stable : ∃ B : ℝ, ∀ (N : ℕ) (x : Fin N → E3), ((-(B * N) : ℝ) : EReal) ≤ U ph x

/-- Free energy for paper 1. -/
def IsFE (ph : ℝ → ℝ) (ρ : ℝ) (f : ℝ → ℝ) : Prop := IsFreeEnergy (fun L N β => Z ph L N β) ρ f

theorem readingMain :
    ∃ ph : ℝ → ℝ, Admissible ph ∧
      Asymptotics.IsLittleO atTop ph (fun r : ℝ => (r ^ 3)⁻¹) ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∃ βc : ℝ, βc ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ f : ℝ → ℝ, IsFE ph ρ f) ∧
        ∀ ρ ∈ Ioo a b, ∀ f : ℝ → ℝ, IsFE ph ρ f → StrictJump f βc := sorry

end P1

/-! ### Paper 2: algebraic decay -/
namespace P2

/-- The cube `[0,L]^3`. -/
def cube (L : ℝ) : Set E3 := {x | ∀ k, x k ∈ Icc 0 L}

/-- `U^ph(x_1..x_N) = Σ_{i<j} ph(|x_i - x_j|)`. -/
noncomputable def U (ph : ℝ → ℝ) {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), ph ‖x p.1 - x p.2‖

/-- `Z^ph_{L,N}(β)` in `ℝ≥0∞`, `Z_{L,0} = 1`. -/
noncomputable def Z (ph : ℝ → ℝ) (L : ℝ) (N : ℕ) (β : ℝ) : ℝ≥0∞ :=
  if N = 0 then 1 else
    ((N.factorial : ℕ) : ℝ≥0∞)⁻¹ *
      ∫⁻ x in Set.pi univ (fun _ : Fin N => cube L),
        ENNReal.ofReal (Real.exp (-β * U ph x))

/-- Stability: `U^ph ≥ -B N` for every `N` and every configuration in `ℝ^3`. -/
def Stable (ph : ℝ → ℝ) (B : ℝ) : Prop := ∀ (N : ℕ) (x : Fin N → E3), -(B * N) ≤ U ph x

/-- Packing: `m` is the maximum cardinality of a subset of `[0,L]^3` with mutual distances at
least one. `IsGreatest` records that the maximum exists. -/
def IsMaxPacking (L : ℝ) (m : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ X : Finset E3, (↑X : Set E3) ⊆ cube L ∧ X.card = k ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y} m

/-- `p` is the packing constant: `M_L` is a maximum for every `L ≥ 0` and `M_L / L^3 → p`. -/
def PackingLimit (p : ℝ) : Prop :=
  ∃ M : ℝ → ℕ, (∀ L : ℝ, 0 ≤ L → IsMaxPacking L (M L)) ∧
    Tendsto (fun L : ℝ => (M L : ℝ) / L ^ 3) atTop (𝓝 p)

/-- Lemma f:packing. The existence of a maximum for each `L` is part of `PackingLimit`, so
`∀ p, PackingLimit p → …` in the main theorem is not vacuous. -/
theorem readingPacking : ∃ p : ℝ, 0 < p ∧ PackingLimit p := sorry

/-- The potential of the theorem: bounded and continuous on `[0,∞)`, stable with constant `B`,
and `|ph r| ≤ C r^{-3-1/32}` for `r ≥ 1`. `ph : ℝ → ℝ`, only values on `[0,∞)` matter. -/
structure Good (ph : ℝ → ℝ) (B C : ℝ) : Prop where
  cont : ContinuousOn ph (Ici 0)
  bdd : ∃ M : ℝ, ∀ r, 0 ≤ r → |ph r| ≤ M
  Bpos : 0 < B
  Cpos : 0 < C
  stable : Stable ph B
  decay : ∀ r : ℝ, 1 ≤ r → |ph r| ≤ C * r ^ (-(3 + 1 / 32) : ℝ)

def IsFE (ph : ℝ → ℝ) (ρ : ℝ) (f : ℝ → ℝ) : Prop := IsFreeEnergy (fun L N β => Z ph L N β) ρ f

/-- Theorem thm:main (everything but the last sentence). -/
theorem readingMain :
    ∀ p : ℝ, PackingLimit p →
      ∃ (ph : ℝ → ℝ) (B C : ℝ), Good ph B C ∧
        ∃ ε : ℝ, 0 < ε ∧ Ioo (5 * p / 3 - ε) (5 * p / 3 + ε) ⊆ Ioi 0 ∧
          ∃ βc : ℝ, βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
            ∀ ρ ∈ Ioo (5 * p / 3 - ε) (5 * p / 3 + ε),
              (∃ f : ℝ → ℝ, IsFE ph ρ f) ∧ ∀ f : ℝ → ℝ, IsFE ph ρ f → StrictJump f βc := sorry

/-- Last sentence: `f(·,ρ)` is not differentiable at `βc`. -/
theorem readingNotDifferentiable :
    ∀ p : ℝ, PackingLimit p →
      ∃ (ph : ℝ → ℝ) (B C : ℝ), Good ph B C ∧
        ∃ ε : ℝ, 0 < ε ∧ Ioo (5 * p / 3 - ε) (5 * p / 3 + ε) ⊆ Ioi 0 ∧
          ∃ βc : ℝ, βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
            ∀ ρ ∈ Ioo (5 * p / 3 - ε) (5 * p / 3 + ε),
              (∃ f : ℝ → ℝ, IsFE ph ρ f) ∧
              ∀ f : ℝ → ℝ, IsFE ph ρ f → ¬ DifferentiableAt ℝ f βc := sorry

/-- Fixed-density case `ρ = 5p/3`. -/
theorem readingFixedDensity :
    ∀ p : ℝ, PackingLimit p →
      ∃ (ph : ℝ → ℝ) (B C : ℝ), Good ph B C ∧
        ∃ βc : ℝ, βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
          (∃ f : ℝ → ℝ, IsFE ph (5 * p / 3) f) ∧
          ∀ f : ℝ → ℝ, IsFE ph (5 * p / 3) f → StrictJump f βc := sorry

end P2

/-
Ambiguities and choices.
* Points of R^3: EuclideanSpace ℝ (Fin 3); Lebesgue measure on (R^3)^N is `volume` on
  `Fin N → E3`; integral over Λ^N is `lintegral` over `Set.pi univ`.
* +infinity at the origin: `Phi` is `EReal`-valued, `U` is an `EReal` sum (never ⊥, so no
  ⊤+⊥); Boltzmann factor `EReal.exp (-β * U)` which is 0 when U = ⊤ (coincident points). Stability
  (iv) is `-(B N) ≤ U` in EReal for every N and every configuration in R^3 (coincident points
  satisfy it trivially).
* ph is a total function ℝ → ℝ, finite and locally bounded on (0,∞) (local bound on every
  compact [a,b] with a>0). Measurability is stated for Φ on E3 (Borel).
* (iii): I take R > 0 (the printed "some finite R"; also the potential is named `ph` because φ is Nat.totient notation); integrability on (R,∞) of r^2|ph|.
  Reading with R ≤ 0 would force integrability near the divergent core; R>0 is the weaker,
  more natural reading.
* Z in ℝ≥0∞ with lintegral; the free energy is stated via `FreeEnergyLim`, which carries
  eventual positivity and finiteness of Z, so `Real.log` is never at 0 and `toReal` never at ⊤.
  Limit L → ∞ over reals, ⌊ρ L^3⌋ is `Nat.floor`, convergence to a real v (never lim/limUnder).
  For ρ L^3 < 1 the index is 0 and Z = 1; irrelevant for the limit.
* Z_{Λ,0} = 1 is an explicit `if N = 0`. The 1/N! is `((N !:ℕ):ℝ≥0∞)⁻¹`.
* The free energy is a function f : ℝ → ℝ with `IsFreeEnergy`: for all β>0 the limit equals
  f β. f is determined on (0,∞); values elsewhere are arbitrary and irrelevant since βc>0 and
  the derivative sets are within neighbourhoods of βc. Derivatives are `HasDerivWithinAt` on
  `Iic βc` and `Ici βc` with real values a (left) and b (right), and b < a.
* Theorem 1: "ph(r) = o(r^{-3})" as `IsLittleO atTop ph (fun r => (r^3)⁻¹)`. I interval I is
  `Ioo a b` with 0<a<b (nonempty, open, in (0,∞)). Existence of f for every ρ>0, β>0
  (not only ρ∈I) is a separate conjunct; the jump is for every ρ in I and every f that
  is the free energy at ρ.
* Quantifier order: potential, I, βc are chosen first and are common to all ρ in I.
* Paper 2: cube [0,L]^3, stability as printed (all N, all configurations in R^3), ph : ℝ → ℝ
  with continuity on `Ici 0` and boundedness on `r ≥ 0`. `Real.rpow` exponent -(3+1/32) at base
  r ≥ 1 > 0. B, C > 0 real (finite).
* Packing constant: `PackingLimit p` says ∃ M with each M L the IsGreatest element for all
  L ≥ 0 and M L / L^3 → p. Lemma f:packing (`readingPacking`) proves the predicate is satisfiable
  with p > 0, so main theorem's hypothesis is not vacuous. M L is unique by IsGreatest.
* I centered at 5p/3: `Ioo (5p/3 - ε) (5p/3 + ε)`, ε>0, and stated ⊆ (0,∞).
* The strict jump: `f'_- > f'_+` is `b < a` where a = left derivative, b = right derivative.
* Last sentence is a separate theorem with the same objects and `¬ DifferentiableAt`.
* Both papers differentiate in β at fixed density ρ.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


/-!
# Reader C, family `radial` (target O147)

Two papers, kept apart in two namespaces:

* `ReaderC.Singularity`: the divergent-core radial potential with a strict
  downward jump of the free energy derivative in inverse temperature
  (`singularity.tex`).
* `ReaderC.Algebraic`: the bounded continuous radial potential with power-law
  tail, packing constant, and the fixed-density case (`algebraic.tex`).

The statements are written from the excerpts only. Choices and ambiguities are
recorded in the comment block at the end of this file.
-/

open MeasureTheory Filter Topology Set

namespace ReaderC

/-- Finite one-sided derivatives of g at c with the left one (on Iic c) strictly
larger than the right one (on Ici c). Here a = D^-, b = D^+. Shared by both papers. -/
def StrictDownJump (g : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ a b : ℝ, b < a ∧ HasDerivWithinAt g a (Iic c) c ∧ HasDerivWithinAt g b (Ici c) c

/-! ## Paper 1: the divergent-core potential (`singularity.tex`) -/

namespace Singularity

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radial potential Φ(x) = φ(‖x‖), with Φ(0) = +∞. Values are in `EReal`
so that the value +∞ at the origin is represented as `⊤`. -/
noncomputable def Phi (φ : ℝ → ℝ) (x : E3) : EReal :=
  if x = 0 then ⊤ else ((φ ‖x‖ : ℝ) : EReal)

/-- U_N^Φ(x_1, …, x_N) = Σ_{i<j} Φ(x_i - x_j), as an `EReal` sum. -/
noncomputable def pairEnergy (φ : ℝ → ℝ) (N : ℕ) (x : Fin N → E3) : EReal :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then Phi φ (x i - x j) else 0

/-- The Boltzmann factor e^{-β u} with e^{-β ∞} = 0. -/
noncomputable def boltz (β : ℝ) (u : EReal) : ℝ :=
  if u = ⊤ then 0 else Real.exp (-β * u.toReal)

/-- The cube Λ_L = [-L/2, L/2]^3. -/
def cube (L : ℝ) : Set E3 := {x | ∀ i, x i ∈ Icc (-(L / 2)) (L / 2)}

/-- Z_{Λ,N}^Φ(β) = (1/N!) ∫_{Λ^N} e^{-β U_N^Φ} dx, valued in `ENNReal` with the
Lebesgue measure on (ℝ^3)^N. The case N = 0 is the stipulated value 1. -/
noncomputable def Z (φ : ℝ → ℝ) (L : ℝ) (N : ℕ) (β : ℝ) : ENNReal :=
  if N = 0 then 1 else
    (N.factorial : ENNReal)⁻¹ *
      ∫⁻ x in Set.pi univ (fun _ : Fin N => cube L),
        ENNReal.ofReal (boltz β (pairEnergy φ N x))

/-- Admissibility of φ, conditions (i) to (iv), together with Borel measurability
of Φ. Only the values of φ on (0, ∞) matter. -/
def Admissible (φ : ℝ → ℝ) : Prop :=
  Measurable (Phi φ) ∧
  -- finite and locally bounded on (0, ∞)
  (∀ x ∈ Ioi (0 : ℝ), ∃ t ∈ 𝓝 x, ∃ M : ℝ, ∀ r ∈ t ∩ Ioi (0 : ℝ), |φ r| ≤ M) ∧
  -- (i) φ(r) → +∞ as r ↓ 0
  Tendsto φ (𝓝[>] (0 : ℝ)) atTop ∧
  -- (ii) φ ≤ -a on a nondegenerate compact interval
  (∃ r₁ r₂ a : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ 0 < a ∧ ∀ r ∈ Icc r₁ r₂, φ r ≤ -a) ∧
  -- (iii) ∫_R^∞ r² |φ(r)| dr < ∞ for some finite R
  (∃ R : ℝ, IntegrableOn (fun r : ℝ => r ^ 2 * |φ r|) (Ioi R)) ∧
  -- (iv) stability: U_N^Φ ≥ -BN for every N and every configuration in ℝ^3
  (∃ B : ℝ, ∀ (N : ℕ) (x : Fin N → E3), ((-(B * (N : ℝ)) : ℝ) : EReal) ≤ pairEnergy φ N x)

/-- The canonical free-energy limit at (β, ρ) equals `v`: for large L the partition
function lies in (0, ∞) (so its logarithm is meaningful), and
-(1/β) L^{-3} log Z_{Λ_L, ⌊ρ L^3⌋}(β) → v as L → ∞ through the reals. -/
def FreeEnergyHas (φ : ℝ → ℝ) (β ρ v : ℝ) : Prop :=
  (∀ᶠ L in atTop, 0 < Z φ L ⌊ρ * L ^ 3⌋₊ β ∧ Z φ L ⌊ρ * L ^ 3⌋₊ β < ⊤) ∧
  Tendsto (fun L : ℝ => -(1 / β) * ((L ^ 3)⁻¹ * Real.log (Z φ L ⌊ρ * L ^ 3⌋₊ β).toReal))
    atTop (𝓝 v)

/-- The data of Theorem thm:main: an admissible potential with φ(r) = o(r^{-3}),
an open interval I ⊆ (0, ∞) (written as Ioo a b with 0 ≤ a), a critical inverse
temperature βc in (1/2, 3/2) shared by all ρ ∈ I, a function f giving the free
energy for every β > 0 and ρ > 0, and a strict one-sided derivative jump at βc
for every ρ ∈ I. -/
def MainWitness (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Admissible φ ∧
  Asymptotics.IsLittleO atTop (fun r : ℝ => φ r) (fun r : ℝ => (r ^ 3)⁻¹) ∧
  (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ I = Ioo a b) ∧
  βc ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧
  (∀ β > 0, ∀ ρ > 0, FreeEnergyHas φ β ρ (f β ρ)) ∧
  ∀ ρ ∈ I, StrictDownJump (fun β => f β ρ) βc

/-- Theorem thm:main. -/
theorem thm_main :
    ∃ (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ), MainWitness φ I βc f := by
  sorry

/-- The sentence after thm:main: f(·, ρ) is not differentiable at βc for ρ ∈ I. -/
theorem nondiff_at_beta_c :
    ∃ (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ),
      MainWitness φ I βc f ∧ ∀ ρ ∈ I, ¬ DifferentiableAt ℝ (fun β => f β ρ) βc := by
  sorry

end Singularity

/-! ## Paper 2: bounded continuous potential with algebraic decay (`algebraic.tex`) -/

namespace Algebraic

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- U^φ(x_1, …, x_N) = Σ_{i<j} φ(‖x_i - x_j‖), real-valued (coincident points
contribute φ(0)). -/
noncomputable def pairEnergy (φ : ℝ → ℝ) (N : ℕ) (x : Fin N → E3) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then φ ‖x i - x j‖ else 0

/-- The cube Λ_L = [0, L]^3. -/
def cube (L : ℝ) : Set E3 := {x | ∀ i, x i ∈ Icc 0 L}

/-- Z^φ_{L,N}(β) = (1/N!) ∫_{Λ_L^N} exp(-β U^φ) dx, in `ENNReal`, with the
stipulated value 1 at N = 0. -/
noncomputable def Z (φ : ℝ → ℝ) (L : ℝ) (N : ℕ) (β : ℝ) : ENNReal :=
  if N = 0 then 1 else
    (N.factorial : ENNReal)⁻¹ *
      ∫⁻ x in Set.pi univ (fun _ : Fin N => cube L),
        ENNReal.ofReal (Real.exp (-β * pairEnergy φ N x))

/-- The free-energy limit f(β, ρ) = v, with Z_{L,⌊ρ L^3⌋}(β) eventually in (0, ∞)
and -(1/(β L^3)) log Z → v as L → ∞ through the reals. -/
def FreeEnergyHas (φ : ℝ → ℝ) (β ρ v : ℝ) : Prop :=
  (∀ᶠ L in atTop, 0 < Z φ L ⌊ρ * L ^ 3⌋₊ β ∧ Z φ L ⌊ρ * L ^ 3⌋₊ β < ⊤) ∧
  Tendsto (fun L : ℝ => -(1 / β) * ((L ^ 3)⁻¹ * Real.log (Z φ L ⌊ρ * L ^ 3⌋₊ β).toReal))
    atTop (𝓝 v)

/-- The packing set at scale L: the cardinalities of finite subsets of [0, L]^3
whose distinct points are at mutual distance at least one. -/
def packSet (L : ℝ) : Set ℕ :=
  {n | ∃ X : Finset E3, (∀ x ∈ X, x ∈ cube L) ∧ X.card = n ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y}

/-- p is the packing constant: there is a function M of L (for L > 0 the value
M L is the greatest element of packSet L, see `IsGreatest`) with M_L / L^3 → p. -/
def IsPackingLimit (p : ℝ) : Prop :=
  ∃ M : ℝ → ℕ, (∀ L : ℝ, 0 < L → IsGreatest (packSet L) (M L)) ∧
    Tendsto (fun L : ℝ => (M L : ℝ) / L ^ 3) atTop (𝓝 p)

/-- φ : [0, ∞) → ℝ is bounded and continuous (modelled as a function on ℝ whose
restriction to Ici 0 is continuous and bounded). -/
def BddContPot (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ ∃ M : ℝ, ∀ r ∈ Ici (0 : ℝ), |φ r| ≤ M

/-- Stability with finite constant B > 0 for every N and every configuration in ℝ^3,
and the tail bound |φ(r)| ≤ C r^{-3-1/32} for r ≥ 1 with a positive base. -/
def PrintedBounds (φ : ℝ → ℝ) : Prop :=
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    (∀ (N : ℕ) (x : Fin N → E3), -(B * (N : ℝ)) ≤ pairEnergy φ N x) ∧
    ∀ r : ℝ, 1 ≤ r → |φ r| ≤ C * r ^ (-(3 + 1 / 32 : ℝ))

/-- Lemma f:packing: the packing limit exists and is positive. -/
theorem lemma_packing : ∃ p : ℝ, 0 < p ∧ IsPackingLimit p := by
  sorry

/-- The data of Theorem thm:main: a bounded continuous potential with the printed
bounds, an open interval I (written Ioo a b, with 0 ≤ a so that I ⊆ (0, ∞)), a
common inverse temperature βc in [7/8, 9/8], a function f giving the free energy
for every ρ ∈ I and every β > 0, and a strict one-sided derivative jump at βc for
every ρ ∈ I. -/
def MainWitness (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  BddContPot φ ∧ PrintedBounds φ ∧
  (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ I = Ioo a b) ∧
  βc ∈ Icc (7 / 8 : ℝ) (9 / 8) ∧
  (∀ ρ ∈ I, ∀ β > 0, FreeEnergyHas φ β ρ (f β ρ)) ∧
  ∀ ρ ∈ I, StrictDownJump (fun β => f β ρ) βc

/-- Theorem thm:main, with I centered at 5p/3 for the packing constant p. -/
theorem thm_main :
    ∃ p : ℝ, IsPackingLimit p ∧
      ∃ (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ),
        MainWitness φ I βc f ∧ ∃ a b : ℝ, I = Ioo a b ∧ (a + b) / 2 = 5 * p / 3 := by
  sorry

/-- The sentence after thm:main: f(·, ρ) is not differentiable at βc. -/
theorem nondiff_at_beta_c :
    ∃ (φ : ℝ → ℝ) (I : Set ℝ) (βc : ℝ) (f : ℝ → ℝ → ℝ),
      MainWitness φ I βc f ∧ ∀ ρ ∈ I, ¬ DifferentiableAt ℝ (fun β => f β ρ) βc := by
  sorry

/-- The fixed-density case ρ = 5p/3, with one potential satisfying the printed
bounds, one βc in [7/8, 9/8], and a strict one-sided derivative jump at that
density. -/
theorem fixed_density :
    ∃ p : ℝ, IsPackingLimit p ∧
      ∃ φ : ℝ → ℝ, BddContPot φ ∧ PrintedBounds φ ∧
        ∃ βc ∈ Icc (7 / 8 : ℝ) (9 / 8), ∃ f : ℝ → ℝ → ℝ,
          (∀ β > 0, FreeEnergyHas φ β (5 * p / 3) (f β (5 * p / 3))) ∧
          StrictDownJump (fun β => f β (5 * p / 3)) βc := by
  sorry

end Algebraic

end ReaderC

/-
Ambiguities and choices (radial family, reader C).

Singularity (singularity.tex)
* Values of Φ. Φ takes values in EReal. Φ(x) = φ(‖x‖) for x ≠ 0 with φ real;
  Φ(0) = ⊤. A pair energy is a finite sum of such values, so it is never ⊥. The
  Boltzmann factor `boltz` sends ⊤ to 0 (e^{-β∞} = 0). It reads `toReal` only on
  values different from ⊤; ⊥ never arises, so the junk value of `toReal ⊥` is unused.
* φ on (0, ∞) only. φ : ℝ → ℝ is a real function; only its values on (0, ∞) enter
  Φ(x) for x ≠ 0, so the values at r ≤ 0 are not constrained.
* Local boundedness. Stated as: each x > 0 has a neighbourhood t with φ bounded
  on t ∩ (0, ∞).
* (iii). `∃ R : ℝ` as printed. Because the integrand is only considered on Ioi R,
  any real R is allowed; the existential is equivalent to asking for some R > 0.
* (iv). Stability is `((-(B N) : ℝ) : EReal) ≤ pairEnergy`, with N cast to ℝ.
* Measurability. `Measurable (Phi φ)` uses the Borel σ-algebra of EReal and of E3.
* Z. Lebesgue measure on Fin N → E3 (product of the Euclidean volumes). Z is
  an ENNReal lintegral times (N!)⁻¹, so no Bochner integral and no junk. The case
  N = 0 is set to 1 by `if`, as printed (the integral would give 1 anyway).
* Free energy. Instead of `Real.log` of a possibly zero or infinite Z, the
  predicate `FreeEnergyHas` requires Z ∈ (0, ∞) eventually in L (the paper's
  claim that the limit exists presupposes this for the logarithm to be defined),
  then asks for the limit of -(1/β) L^{-3} log Z as a real Tendsto. Floor is
  Nat.floor (⌊·⌋₊) of ρ L^3 ≥ 0 for L ≥ 0. The limit is through the reals L → ∞.
  f is an extra existential function f : ℝ → ℝ → ℝ that agrees with the limit for
  β > 0, ρ > 0; it is unique there because limits are unique. Its values at
  β ≤ 0 are not constrained and do not matter for the derivatives at βc ∈ (1/2, 3/2).
* Derivatives. `StrictDownJump g c` asserts real a (left, via HasDerivWithinAt on
  Iic c) and b (right, on Ici c) with b < a. Thus the one-sided derivatives are
  finite, and a = D^-, b = D^+. The statement never uses derivWithin alone.
* I. Written as Ioo a b with 0 ≤ a < b, so I is a nonempty open interval
  contained in (0, ∞).
* Common βc. One βc for the whole family ρ ∈ I (it is outside the ∀ ρ ∈ I
  binder in MainWitness).
* Finite limit "for every β > 0 and every ρ > 0" is the ∀ β > 0, ∀ ρ > 0 clause.
* o(r^{-3}). Asymptotics.IsLittleO atTop with (r^3)⁻¹ at r → ∞ (no Real.rpow).
* Non-differentiability. Stated for DifferentiableAt ℝ (two-sided). It follows
  from the strict jump, since two different one-sided derivatives cannot
  coincide.

Algebraic (algebraic.tex)
* Domain. φ : ℝ → ℝ, with continuity and boundedness only asked on Ici 0. Values
  at negative reals are never used because U^φ depends on distances.
* Potential energy. U^φ is real-valued, with φ(0) for coincident points, so no
  EReal is needed. The integrand exp(-β U) is positive and bounded; Z is an
  ENNReal lintegral. Both are finite and the integrand is nonnegative.
* Cube. Λ_L = [0, L]^3, as printed for this paper (different from Singularity).
* Packing. M_L is characterized by IsGreatest over the set packSet L (a set of
  naturals of cardinalities of admissible finite subsets of [0, L]^3). This avoids
  sSup on an unknown bounded set: the greatest element is asserted to exist.
  p is `IsPackingLimit p`, a predicate that asserts the existence of a function M
  with the IsGreatest property and M_L/L^3 → p. It is not vacuous: lemma_packing
  asserts that some p > 0 satisfies it, and any M with IsGreatest is unique for
  L > 0, so p is determined.
* Tail. |φ(r)| ≤ C r^{-(3 + 1/32)} for r ≥ 1, with `Real.rpow` on the positive
  base r ≥ 1. Stability is the same as printed with B > 0 (finite).
* Continuity. ContinuousOn φ (Ici 0) plus the uniform bound on Ici 0.
* Fixed density. ρ = 5p/3 is positive because p > 0 (from lemma_packing). The
  separate theorem fixed_density states existence of p (through IsPackingLimit),
  an admissible potential, βc, f, and the strict jump.
* I centered at 5p/3. Written as Ioo a b with (a + b)/2 = 5p/3 and 0 ≤ a.
* Common βc in [7/8, 9/8] for all ρ ∈ I, as printed; every ρ ∈ I has a strict
  one-sided jump at that same βc.
* Free energy. Same treatment as Singularity: FreeEnergyHas with eventual
  Z ∈ (0, ∞) and the real limit of -(1/(β L^3)) log Z. Finiteness for every
  β > 0 and ρ ∈ I is stated; the claim for every ρ > 0 is not asked here.
* Derivatives. StrictDownJump as in Singularity (f'_- > f'_+).
-/

end WrapC
