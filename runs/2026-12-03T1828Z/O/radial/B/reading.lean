import Mathlib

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
