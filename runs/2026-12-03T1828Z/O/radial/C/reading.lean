import Mathlib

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
