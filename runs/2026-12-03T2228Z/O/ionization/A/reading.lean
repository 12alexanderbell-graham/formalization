import Mathlib

/-!
# Blind reading A of O150: generalized ionization conjecture (energies; outer-electron radii)

Two papers, kept separate. `ionization.tex`: the `N`-electron atomic Hamiltonians, the ground
state energies `E_Z(N)` (with `E_Z(0) = 0`), the generalized ionization energies `I_m(Z)`, the
Thomas-Fermi functional and its ionization energies, the constant `a_TF`, and Theorem
`thm:main` (joint limit and the two iterated limits). `radii.tex`: the neutral Hamiltonian
`H_Z`, normalized ground states, the spin-summed density, the radii `R_m`, and Theorem
`intro:main` (two iterated limits with constant `b_TF`).
-/

namespace ReaderA

open MeasureTheory Filter Topology Real
open scoped ContDiff ENNReal

/-- Physical space `ℝ³` with its Euclidean norm and Lebesgue measure. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `N`-electron wave functions: position configurations `Fin N → ℝ³`, spin configurations
`Fin N → Fin 2` (the two spin states `{1,2}` as `Fin 2`), values in `ℂ`. -/
abbrev WaveFn (N : ℕ) := (Fin N → E3) → (Fin N → Fin 2) → ℂ

/-- Antisymmetry under every permutation of the position-spin pairs, with the sign. -/
def IsAntisymm {N : ℕ} (ψ : WaveFn N) : Prop :=
  ∀ (τ : Equiv.Perm (Fin N)) (x : Fin N → E3) (σ : Fin N → Fin 2),
    ψ (x ∘ τ) (σ ∘ τ) = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * ψ x σ

/-- The squared `L²` norm, spins summed: `∑_σ ∫ |ψ(x,σ)|² dx`. -/
noncomputable def normSq {N : ℕ} (ψ : WaveFn N) : ℝ := ∑ σ, ∫ x, ‖ψ x σ‖ ^ 2

/-- The partial derivative `∂ f / ∂ (x_i)_a` of a function of the configuration, as the
Fréchet derivative in the direction of the `a`-th unit vector of the `i`-th electron. -/
noncomputable def partialDeriv {N : ℕ} (i : Fin N) (a : Fin 3) (f : (Fin N → E3) → ℂ)
    (x : Fin N → E3) : ℂ :=
  fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))

/-- `|∇_i ψ(·,σ)|²` at `x`. -/
noncomputable def gradSq {N : ℕ} (ψ : WaveFn N) (σ : Fin N → Fin 2) (i : Fin N)
    (x : Fin N → E3) : ℝ :=
  ∑ a, ‖partialDeriv i a (fun y => ψ y σ) x‖ ^ 2

/-- Pairs `i < l`. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)

/-- Smooth compactly supported functions of the configuration, for each spin configuration. -/
def IsTestFn {N : ℕ} (φ : WaveFn N) : Prop :=
  ∀ σ, ContDiff ℝ ∞ (fun x => φ x σ) ∧ HasCompactSupport (fun x => φ x σ)

namespace Ionization

/-- Trial states of `ionization.tex`: normalized antisymmetric smooth compactly supported
`N`-electron functions (a form core of `H_{Z,N}` on the antisymmetric space). The integrability
clauses are automatic for such functions (see the comments) and only make every Bochner
integral below the integral of an integrable function. -/
structure IsTrialState {N : ℕ} (ψ : WaveFn N) : Prop where
  test : IsTestFn ψ
  antisymm : IsAntisymm ψ
  normalized : normSq ψ = 1
  int_kin : ∀ σ i, Integrable (fun x => gradSq ψ σ i x)
  int_nuc : ∀ σ i, Integrable (fun x : Fin N → E3 => ‖x i‖⁻¹ * ‖ψ x σ‖ ^ 2)
  int_rep : ∀ σ i l, Integrable (fun x : Fin N → E3 => ‖x i - x l‖⁻¹ * ‖ψ x σ‖ ^ 2)

/-- The quadratic form of `H_{Z,N}` (`eq:hamiltonian`):
`½ ∑_i ∫|∇_iψ|² - ∑_i ∫ Z|x_i|⁻¹|ψ|² + ∑_{i<l} ∫|x_i - x_l|⁻¹|ψ|²`, spins summed. -/
noncomputable def energy (Z : ℕ) {N : ℕ} (ψ : WaveFn N) : ℝ :=
  (1 / 2) * ∑ σ, ∑ i, ∫ x, gradSq ψ σ i x
    - ∑ σ, ∑ i, ∫ x, (Z : ℝ) * ‖x i‖⁻¹ * ‖ψ x σ‖ ^ 2
    + ∑ σ, ∑ p ∈ pairs N, ∫ x, ‖x p.1 - x p.2‖⁻¹ * ‖ψ x σ‖ ^ 2

/-- `E_Z(N) = inf σ(H_{Z,N})` for `N ≥ 1` (infimum of the form over normalized trial states),
and `E_Z(0) = 0` as printed. -/
noncomputable def groundEnergy (Z N : ℕ) : ℝ :=
  if N = 0 then 0 else sInf {e : ℝ | ∃ ψ : WaveFn N, IsTrialState ψ ∧ energy Z ψ = e}

/-- `I_m(Z) = E_Z(Z - m) - E_Z(Z)`, only for integers `Z > m ≥ 1` (so `Z - m` is exact). -/
noncomputable def ionEnergy (m Z : ℕ) (_h1 : 1 ≤ m) (_h2 : m < Z) : ℝ :=
  groundEnergy Z (Z - m) - groundEnergy Z Z

/-- The sequence `Z ↦ I_m(Z)`, used only along `Z → ∞` (the value `0` off `Z > m ≥ 1` is never
seen by the `atTop` filter for fixed `m ≥ 1`). -/
noncomputable def ionSeq (m Z : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m < Z then ionEnergy m Z h.1 h.2 else 0

/-- The Thomas-Fermi kinetic constant `T`. -/
noncomputable def Tcoef : ℝ := (3 / 10) * (3 * π ^ 2) ^ ((2 : ℝ) / 3)

/-- The Thomas-Fermi functional `𝒯_Z(ρ)` (real charge `Z`). -/
noncomputable def TF (Z : ℝ) (ρ : E3 → ℝ) : ℝ :=
  Tcoef * ∫ x, ρ x ^ ((5 : ℝ) / 3)
    - Z * ∫ x, ρ x / ‖x‖
    + (1 / 2) * ∫ p : E3 × E3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖

/-- Admissible densities: nonnegative, in `L¹ ∩ L^{5/3}` (the class `𝒳`), with finite displayed
terms (integrable integrands). -/
structure IsTFAdmissible (ρ : E3 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  memL1 : MemLp ρ 1
  memL53 : MemLp ρ (5 / 3)
  int_kin : Integrable (fun x => ρ x ^ ((5 : ℝ) / 3))
  int_nuc : Integrable (fun x => ρ x / ‖x‖)
  int_rep : Integrable (fun p : E3 × E3 => ρ p.1 * ρ p.2 / ‖p.1 - p.2‖)

/-- `E^TF_Z(N)`: the infimum of `𝒯_Z` over admissible densities of mass `N` (real `Z`, `N`). -/
noncomputable def TFEnergy (Z N : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ρ : E3 → ℝ, IsTFAdmissible ρ ∧ ∫ x, ρ x = N ∧ TF Z ρ = e}

/-- `I^TF_m(Z) = E^TF_Z(Z - m) - E^TF_Z(Z)` (real `m`, `Z`). -/
noncomputable def TFIon (m Z : ℝ) : ℝ := TFEnergy Z (Z - m) - TFEnergy Z Z

/-- `a` is the Thomas-Fermi constant: `a > 0` and `eq:tf-constant` holds for every real
`m > 0`, with `Z → ∞` through the reals. -/
def IsTFConstant (a : ℝ) : Prop :=
  0 < a ∧ ∀ m : ℝ, 0 < m → Tendsto (fun Z : ℝ => TFIon m Z) atTop (𝓝 (a * m ^ ((7 : ℝ) / 3)))

/-- Theorem `thm:main`, `eq:joint-limit`: `I_m(Z)/m^{7/3} → a_TF > 0` as `m → ∞` and
`Z/m → ∞` jointly, over integers `Z > m ≥ 1`. -/
theorem reading_joint_limit :
    ∃ a : ℝ, IsTFConstant a ∧
      ∀ ε : ℝ, 0 < ε → ∃ M K : ℝ, ∀ m Z : ℕ, ∀ (h1 : 1 ≤ m) (h2 : m < Z),
        M ≤ (m : ℝ) → K ≤ (Z : ℝ) / (m : ℝ) →
          |ionEnergy m Z h1 h2 / (m : ℝ) ^ ((7 : ℝ) / 3) - a| < ε := sorry

/-- Theorem `thm:main`, `eq:iterated-upper`. -/
theorem reading_iterated_upper :
    ∃ a : ℝ, IsTFConstant a ∧
      Tendsto (fun m : ℕ =>
          limsup (fun Z : ℕ => ((ionSeq m Z : ℝ) : EReal)) atTop *
            (((((m : ℝ) ^ ((7 : ℝ) / 3))⁻¹ : ℝ)) : EReal))
        atTop (𝓝 (a : EReal)) := sorry

/-- Theorem `thm:main`, `eq:iterated-lower`. -/
theorem reading_iterated_lower :
    ∃ a : ℝ, IsTFConstant a ∧
      Tendsto (fun m : ℕ =>
          liminf (fun Z : ℕ => ((ionSeq m Z : ℝ) : EReal)) atTop *
            (((((m : ℝ) ^ ((7 : ℝ) / 3))⁻¹ : ℝ)) : EReal))
        atTop (𝓝 (a : EReal)) := sorry

end Ionization

namespace Radii

/-- The Coulomb potential of the neutral atom `H_Z` (`Z` electrons, charge `Z`):
`-∑_i Z/|x_i| + ∑_{i<j} 1/|x_i - x_j|`. -/
noncomputable def potential (Z : ℕ) (x : Fin Z → E3) : ℝ :=
  -(∑ i, (Z : ℝ) * ‖x i‖⁻¹) + ∑ p ∈ pairs Z, ‖x p.1 - x p.2‖⁻¹

/-- The Laplacian in all `3Z` coordinates. -/
noncomputable def laplacian {Z : ℕ} (f : (Fin Z → E3) → ℂ) (x : Fin Z → E3) : ℂ :=
  ∑ i, ∑ a, partialDeriv i a (partialDeriv i a f) x

/-- `H_Z φ` for a smooth compactly supported `φ` (`intro:hamiltonian`). -/
noncomputable def H (Z : ℕ) (φ : WaveFn Z) : WaveFn Z :=
  fun x σ => -(1 / 2 : ℂ) * laplacian (fun y => φ y σ) x + (potential Z x : ℂ) * φ x σ

/-- The `L²` inner product, spins summed, antilinear in the first slot. -/
noncomputable def inner {Z : ℕ} (ψ φ : WaveFn Z) : ℂ :=
  ∑ σ, ∫ x, (starRingEnd ℂ) (ψ x σ) * φ x σ

/-- A normalized (neutral) ground state of `H_Z` on the antisymmetric space: a normalized
antisymmetric `L²` function which is an eigenvector of `H_Z` (tested against all smooth
compactly supported functions, i.e. in the domain of the self-adjoint `H_Z` with `H_Z Ψ = E Ψ`)
for an eigenvalue `E` which is a lower bound of the quadratic form on the antisymmetric form
core (so `E = inf σ(H_Z)` on `⋀^Z L²(ℝ³;ℂ²)`). -/
structure IsGroundState (Z : ℕ) (Ψ : WaveFn Z) : Prop where
  memL2 : ∀ σ, MemLp (fun x => Ψ x σ) 2
  antisymm : IsAntisymm Ψ
  normalized : normSq Ψ = 1
  eigen : ∃ E : ℝ,
    (∀ φ : WaveFn Z, IsTestFn φ → IsAntisymm φ → E * normSq φ ≤ (inner φ (H Z φ)).re) ∧
    (∀ φ : WaveFn Z, IsTestFn φ → inner Ψ (H Z φ) = (E : ℂ) * inner Ψ φ)

/-- The configuration with electron `1` (index `0`) at `x` and the others at `y`. -/
def cfg {Z : ℕ} (x : E3) (y : {i : Fin Z // i.val ≠ 0} → E3) : Fin Z → E3 :=
  fun i => if h : i.val = 0 then x else y ⟨i, h⟩

/-- The spin-summed one-electron density `ρ_Ψ` of `intro:density` (in `ℝ≥0∞`, via `lintegral`):
`Z ∑_σ ∫ |Ψ(x,σ_1; x_2,σ_2; …)|² dx_2⋯dx_Z`. For `Z = 1` the index set of `y` is empty, the
product measure is the Dirac mass at the empty configuration, and the integral is absent. -/
noncomputable def density (Z : ℕ) (Ψ : WaveFn Z) (x : E3) : ℝ≥0∞ :=
  (Z : ℝ≥0∞) * ∑ σ, ∫⁻ y : {i : Fin Z // i.val ≠ 0} → E3, ‖Ψ (cfg x y) σ‖ₑ ^ 2

/-- `R_m(Ψ_Z) = inf {r ≥ 0 : ∫_{|x|>r} ρ_Ψ ≤ m}` for integers `1 ≤ m < Z`. -/
noncomputable def radius (m Z : ℕ) (_h1 : 1 ≤ m) (_h2 : m < Z) (Ψ : WaveFn Z) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∫⁻ x in {x : E3 | r < ‖x‖}, density Z Ψ x ≤ (m : ℝ≥0∞)}

/-- `Z ↦ R_m(Ψ_Z)`, used only along `Z → ∞` (the value `0` off `Z > m ≥ 1` is never seen). -/
noncomputable def radiusSeq (Ψ : (Z : ℕ) → WaveFn Z) (m Z : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m < Z then radius m Z h.1 h.2 (Ψ Z) else 0

/-- `b_TF = (81π²/2)^{1/3}`. -/
noncomputable def bTF : ℝ := (81 * π ^ 2 / 2) ^ ((1 : ℝ) / 3)

/-- Theorem `intro:main`, `intro:limsup`. -/
theorem reading_radii_limsup (Ψ : (Z : ℕ) → WaveFn Z)
    (hΨ : ∀ Z : ℕ, 1 ≤ Z → IsGroundState Z (Ψ Z)) :
    Tendsto (fun m : ℕ =>
        ((((m : ℝ) ^ ((1 : ℝ) / 3) : ℝ)) : EReal) *
          limsup (fun Z : ℕ => ((radiusSeq Ψ m Z : ℝ) : EReal)) atTop)
      atTop (𝓝 (bTF : EReal)) := sorry

/-- Theorem `intro:main`, `intro:liminf`. -/
theorem reading_radii_liminf (Ψ : (Z : ℕ) → WaveFn Z)
    (hΨ : ∀ Z : ℕ, 1 ≤ Z → IsGroundState Z (Ψ Z)) :
    Tendsto (fun m : ℕ =>
        ((((m : ℝ) ^ ((1 : ℝ) / 3) : ℝ)) : EReal) *
          liminf (fun Z : ℕ => ((radiusSeq Ψ m Z : ℝ) : EReal)) atTop)
      atTop (𝓝 (bTF : EReal)) := sorry

end Radii

end ReaderA

/-
Ambiguities and choices (reader A).

Common encoding (both papers).
* State space `⋀^N L²(ℝ³;ℂ²)`: functions `ψ(x, σ)` of positions `x : Fin N → ℝ³`
  (`EuclideanSpace ℝ (Fin 3)`, Euclidean norm, Lebesgue measure; the configuration space
  carries the product Lebesgue measure `volume` on `Fin N → ℝ³`) and spins `σ : Fin N → Fin 2`
  (the spin states `{1,2}` as `Fin 2`, with counting measure, i.e. a finite sum `∑_σ`).
  Antisymmetry: `ψ(x∘τ, σ∘τ) = sgn(τ) ψ(x, σ)` for every permutation `τ` of the electron
  labels (permuting position-spin pairs together). Square integrability with spins summed is
  `normSq ψ = ∑_σ ∫ |ψ(x,σ)|² dx`.
* Gradient: `∂_{(x_i)_a} f(x)` is `fderiv ℝ f x` applied to the `a`-th unit vector in the `i`-th
  electron's coordinates; `|∇_iψ|² = ∑_a |∂_{(x_i)_a} ψ|²`. It is only taken of `C^∞` functions
  (`ContDiff ℝ ∞`, with `∞ : ℕ∞`, not the analytic `⊤`), where `fderiv` is the true derivative.

`ionization.tex`.
* Spectral infimum. Mathlib has no unbounded self-adjoint Schrödinger operators, so
  `E_Z(N) = inf σ(H_{Z,N})` is modelled as the infimum of the energy form
  `½∑∫|∇_iψ|² - ∑∫Z|x_i|⁻¹|ψ|² + ∑_{i<l}∫|x_i-x_l|⁻¹|ψ|²` over normalized antisymmetric `ψ`
  with `ψ(·,σ) ∈ C_c^∞((ℝ³)^N)` for every `σ`. Why this is the spectral infimum: the Coulomb
  terms are infinitesimally form bounded with respect to `-Δ` (Hardy/Kato), so by KLMN the
  closed form of `H_{Z,N}` has form domain `H¹` (antisymmetric part) and `C_c^∞` is a form core
  (it is dense in `H¹`, and antisymmetrizing a `C_c^∞` approximant keeps it in `C_c^∞` and
  converges in `H¹`); for a self-adjoint operator bounded below, `inf σ(H)` equals the infimum
  of its closed form over normalized vectors of any form core.
* Integrals. For such `ψ`, `|∇_iψ|²` is continuous with compact support; `|x_i|⁻¹|ψ|²` and
  `|x_i-x_l|⁻¹|ψ|²` are a locally integrable Coulomb singularity (`|y|⁻¹ ∈ L¹_loc(ℝ³)`) times a
  bounded compactly supported function, hence integrable. The integrability clauses in
  `IsTrialState` record this; they hold automatically, so they do not shrink the class, and
  every Bochner integral is of an integrable function. Lean's `‖0‖⁻¹ = 0` changes the
  integrands only on the null sets `{x_i = 0}`, `{x_i = x_l}`.
* Nonempty and bounded below: for `N ≥ 1` a normalized Slater determinant of `N` disjointly
  supported smooth bumps is a trial state; `-½Δ - Z/|x| ≥ -Z²/2` per electron and the
  repulsion is `≥ 0`, so every energy is `≥ -NZ²/2`. Hence the real `sInf` is a true infimum.
  `E_Z(0) = 0` is set by definition as printed.
* `Z` is a natural number; the claims only use `Z > m ≥ 1`, so `Z` is positive there.
  `I_m(Z)` takes the proofs of `1 ≤ m` and `m < Z` as arguments, so `Z - m` in `ℕ` is the true
  difference (never truncated). `ionSeq` extends `Z ↦ I_m(Z)` by `0` for `Z ≤ m`, which the
  `atTop` filter in `Z` never sees.
* Thomas-Fermi. `T = (3/10)(3π²)^{2/3}` with `Real.rpow` of a positive base. `𝒯_Z(ρ)` and
  `E^TF_Z(N)` take real `Z` and real `N` (Proposition `prop:tf-identification` allows real
  charges and real `m > 0`; integer `Z` is a special case). The admissible class is `𝒳`:
  `ρ ≥ 0`, `ρ ∈ L¹ ∩ L^{5/3}`, plus integrability of the three displayed integrands ("finite
  displayed terms"; by 06-fixed-sectors lines 106-130 these hold on all of `𝒳`). The double
  integral is over `ℝ³ × ℝ³` with the product Lebesgue measure. `E^TF_Z(N)` is the infimum over
  admissible `ρ` with `∫ρ = N`; for `N ≥ 0` the set is nonempty (a scaled Gaussian, or `ρ = 0`)
  and bounded below (Lieb-Simon: `𝒯_Z ≥ -C Z^{7/3}`). `I^TF_m(Z)` is used only along
  `Z → ∞` with `m` fixed, where eventually `Z - m > 0`, so the empty-set `sInf` for `N < 0` is
  never seen.
* `a_TF`: not defined by `lim`/`choose`. `IsTFConstant a` says `a > 0` and, for every real
  `m > 0`, `I^TF_m(Z) → a m^{7/3}` as `Z → ∞` through the reals (`atTop` on `ℝ`), the form
  asserted by `prop:tf-identification` (it implies the integer-`Z` version). Each claim is
  stated as `∃ a, IsTFConstant a ∧ …`; `IsTFConstant` determines `a` uniquely (limits in `ℝ`
  are unique; take `m = 1`), so the three theorems speak about the same `a_TF`, and the
  positivity `a_TF > 0` of `eq:joint-limit` is included.
* `eq:joint-limit`: "whenever `m → ∞`, `Z/m → ∞`" over integer pairs `Z > m ≥ 1` is stated in
  `ε`-form: for every `ε > 0` there are thresholds `M` on `m` and `K` on `Z/m` (chosen before the
  pair) such that every admissible pair with `m ≥ M` and `Z/m ≥ K` has
  `|I_m(Z)/m^{7/3} - a| < ε`. This is convergence along the filter on pairs generated by
  `{m ≥ M, Z/m ≥ K}`, the text's joint limit. `Z/m` is a real quotient of casts; `m^{7/3}` is
  `Real.rpow` of the positive cast `m ≥ 1`.
* `eq:iterated-upper/lower`: the inner `limsup`/`liminf` over integers `Z → ∞` at fixed `m`
  are taken in `EReal` (a complete lattice, so they always exist and may be `±∞`); the
  division by `m^{7/3}` is multiplication by the positive real `(m^{7/3})⁻¹` in `EReal`
  (`±∞` times a positive real stays `±∞`); the outer limit is `m → ∞` through `ℕ` to `a` in
  `EReal`. Convergence to a finite `a` forces the inner limits to be finite for large `m`; this
  finiteness is thus part of the claim, not assumed. At `m = 0` the factor and the junk
  extension are irrelevant to the outer `atTop` limit.
* Not stated: the companion's first-ionization bound, the absence of fixed-`m` convergence,
  the priced-deficit material.

`radii.tex` (its own definitions; only the neutral `H_Z`, `N = Z`).
* `H_Z φ = -½Δφ + Vφ` is written explicitly only for smooth compactly supported `φ`.
* Ground state. A normalized ground state is a normalized antisymmetric `L²` function `Ψ`
  with: (i) `⟨Ψ, H_Zφ⟩ = E⟨Ψ, φ⟩` for every `φ` with `C_c^∞` spin components; (ii)
  `⟨φ, H_Zφ⟩ ≥ E‖φ‖²` for every antisymmetric such `φ`. Since `H_Z` is essentially
  self-adjoint on `C_c^∞` (Kato), (i) says exactly `Ψ ∈ D(H_Z)` and `H_ZΨ = EΨ`; (ii) says
  `E ≤ inf σ(H_Z|_⋀)` (antisymmetric `C_c^∞` is a form core there), and (i) gives
  `E ≥ inf σ`. So `IsGroundState` is exactly "normalized eigenvector in `⋀^Z L²(ℝ³;ℂ²)` at the
  bottom of the spectrum", i.e. a normalized minimizer of the closed form; every ground state
  the text means satisfies it (by symmetry of `H_Z`, `⟨Ψ, Hφ⟩ = ⟨HΨ, φ⟩ = E⟨Ψ,φ⟩`), so the
  theorem is not vacuous, and it quantifies over all such choices. The integrands are
  integrable: `Ψ ∈ L²`, and `H_Zφ ∈ L²` because `|y|⁻¹ ∈ L²_loc(ℝ³)`; `conj φ · H_Zφ` is a
  bounded compactly supported function times a locally integrable one.
* Density `ρ_Ψ` (`intro:density`): factor `Z`, sum over all spin configurations (including
  `σ_1`), integral over the other `Z-1` positions (the index set `{i ≠ 0}`), computed as a
  `lintegral` in `ℝ≥0∞` of `‖Ψ‖ₑ²`. For `Z = 1` the index set is empty and the integral is the
  value of the integrand ("the integral is absent"). No `toReal` is taken anywhere: the
  exterior mass `∫⁻_{|x|>r} ρ_Ψ` is compared with `m` in `ℝ≥0∞`.
* `R_m(Ψ_Z)` for integers `1 ≤ m < Z` (proofs taken as arguments): the real `sInf` of
  `{r ≥ 0 : ∫⁻_{|x|>r} ρ_Ψ ≤ m}`. Nonempty: `∫⁻ ρ_Ψ = Z < ∞` (Tonelli and normalization), so
  the exterior mass decreases to `0` as `r → ∞` and is eventually `≤ m` (`m ≥ 1`). Bounded
  below by `0`. So the `sInf` is a true infimum.
* `b_TF = (81π²/2)^{1/3}` with `Real.rpow` of a positive base; the constants of 01-introduction
  lines 116-140 are not stated.
* `intro:limsup`/`intro:liminf`: the ground-state sequence `Ψ` and its hypothesis come first,
  then `m`. The inner `limsup`/`liminf` over integers `Z → ∞` at fixed `m` (values for `Z ≤ m`
  are a junk `0` never seen by `atTop`) are in `EReal`; multiplied by `m^{1/3}` (a positive real
  for `m ≥ 1`) in `EReal`; outer limit `m → ∞` through `ℕ` to `b_TF` in `EReal`. Finiteness of
  the inner limits for large `m` is then part of the claim. The existence of ground states (a
  cited companion result) is not stated; the sequence is indexed by all `Z : ℕ` but only
  `Z ≥ 1` is constrained, and the `Z = 0` entry is unused.
-/
