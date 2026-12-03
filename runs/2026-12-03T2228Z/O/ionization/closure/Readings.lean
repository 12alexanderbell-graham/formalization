import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace ReaderB

/-! # Generalized ionization energies and outer-electron radii (reader B)

Two papers, two sections of definitions: `Ionization` (N-electron Hamiltonians for every `N`,
energies, Thomas-Fermi) and `Radii` (neutral atoms only, ground states, radii). -/

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Paper 1: `ionization.tex` -/
namespace Ionization

/-- Positions of `N` particles. -/
abbrev Conf (N : ℕ) := Fin N → E3

/-- Spin labels (two states) of `N` particles. -/
abbrev Spins (N : ℕ) := Fin N → Fin 2

/-- A state is a function of the spin labels and the positions, `ψ σ x`, with values in `ℂ`.
This is `L²(ℝ^{3N}; ℂ)` tensor `ℂ^{2^N}` (functions of `N` position-spin pairs, with the
position-spin pairs `(x_i, σ_i)`); the measure on configurations is Lebesgue measure on
`Conf N` (`MeasureSpace.pi`) times counting measure on spins (a finite sum). -/
abbrev Wave (N : ℕ) := Spins N → Conf N → ℂ

/-- Antisymmetry under every permutation of the position-spin pairs, with the sign of the
permutation. Pointwise (for smooth states no almost-everywhere ambiguity). -/
def IsAntisym {N : ℕ} (ψ : Wave N) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (σ : Spins N) (x : Conf N),
    ψ (σ ∘ π) (x ∘ π) = ((((Equiv.Perm.sign π : ℤˣ) : ℤ)) : ℂ) * ψ σ x

/-- The class of states on which the energy form is evaluated: smooth with compact support,
for every spin configuration. `ContDiff ℝ ∞` is smoothness. -/
def IsTest {N : ℕ} (ψ : Wave N) : Prop := ∀ σ, ContDiff ℝ ∞ (ψ σ) ∧ HasCompactSupport (ψ σ)

/-- Squared `L²` norm: spin sum of the position integrals of `‖ψ‖²` (integrable since `ψ σ`
is continuous with compact support). -/
noncomputable def l2sq {N : ℕ} (ψ : Wave N) : ℝ := ∑ σ : Spins N, ∫ x, ‖ψ σ x‖ ^ 2

/-- Kinetic form `(1/2) ∑_i ∫ |∇_i ψ|²`. The gradient in `x_i` is taken componentwise: the
Fréchet derivative of `ψ σ` (smooth, so differentiable) applied to the unit vector `e_k` in the
slot `i`. -/
noncomputable def kin {N : ℕ} (ψ : Wave N) : ℝ :=
  (1 / 2) * ∑ i : Fin N, ∑ k : Fin 3, ∑ σ : Spins N,
    ∫ x, ‖fderiv ℝ (ψ σ) x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2

/-- Nuclear attraction `∑_i ∫ Z |x_i|⁻¹ |ψ|²`. The integrand is nonnegative but singular, so it
is integrated with `lintegral` (no Bochner integral of a possibly non-integrable function) and
converted with `toReal`; for `ψ` smooth with compact support the lintegral is finite
because `|x|⁻¹` is locally integrable in `ℝ³` and `ψ` is bounded with compact support, so
`toReal` is never applied to `⊤`. At `x_i = 0` the inverse is junk `0`, a null set. -/
noncomputable def attr (Z : ℕ) {N : ℕ} (ψ : Wave N) : ℝ :=
  ∑ i : Fin N, ∑ σ : Spins N,
    (∫⁻ x, ENNReal.ofReal ((Z : ℝ) * ‖x i‖⁻¹ * ‖ψ σ x‖ ^ 2)).toReal

/-- Electron repulsion `∑_{i<l} ∫ |x_i - x_l|⁻¹ |ψ|²`, again by `lintegral`, finite for the same
reason (the singular set is a null set and `|x|⁻¹` is locally integrable in `ℝ³`). -/
noncomputable def repul {N : ℕ} (ψ : Wave N) : ℝ :=
  ∑ i : Fin N, ∑ l : Fin N, if i < l then
    ∑ σ : Spins N, (∫⁻ x, ENNReal.ofReal (‖x i - x l‖⁻¹ * ‖ψ σ x‖ ^ 2)).toReal else 0

/-- The energy form `⟨ψ, H_{Z,N} ψ⟩` on test states. -/
noncomputable def energy (Z : ℕ) {N : ℕ} (ψ : Wave N) : ℝ := kin ψ - attr Z ψ + repul ψ

/-- `E_Z(N) = inf σ(H_{Z,N})`, modelled as the infimum of the energy form over normalized
antisymmetric smooth compactly supported states (`N ≥ 1`), and `E_Z(0) = 0` as printed.
Why this is the spectral infimum: `H_{Z,N}` is the self-adjoint (Friedrichs/Kato) operator with
domain `H²` and form domain `H¹`; the Coulomb potentials are Kato-small relative to `-Δ`, so
`C_c^∞(ℝ^{3N})` is a form core and an operator core, and the antisymmetrization of a
`C_c^∞` function (an average over permutations with sign) is again `C_c^∞` and commutes with
`H`. The bottom of the spectrum equals the infimum of `⟨ψ, Hψ⟩` over normalized elements of a
form core (min-max, for the restriction of `H` to the antisymmetric subspace). The set is
nonempty for `N ≥ 1` (an antisymmetrized product of `N` orthonormal smooth bump functions with
distinct spin-orbitals) and bounded below (Hardy inequality and stability of matter, the
Lieb-Thirring bound), so `sInf` is neither the junk value of the empty set nor of an unbounded
set. -/
noncomputable def EZ (Z N : ℕ) : ℝ :=
  if N = 0 then 0
  else sInf {e : ℝ | ∃ ψ : Wave N, IsTest ψ ∧ IsAntisym ψ ∧ l2sq ψ = 1 ∧ e = energy Z ψ}

/-- `I_m(Z) = E_Z(Z - m) - E_Z(Z)`. The natural-number subtraction `Z - m` is used ONLY under
the hypothesis `m < Z` (every claim below carries `m < Z`, or looks at `Z → ∞` with `m`
fixed, where `m < Z` eventually), where it is exact. -/
noncomputable def I (m Z : ℕ) : ℝ := EZ Z (Z - m) - EZ Z Z

/-- The Thomas-Fermi kinetic coefficient `T = (3/10)(3π²)^{2/3}`. -/
noncomputable def TT : ℝ := 3 / 10 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- The finite-mass class `𝒳 = {ρ ≥ 0 : ρ ∈ L¹ ∩ L^{5/3}}` (lines of `06-fixed-sectors`). -/
def Xcls : Set (E3 → ℝ) :=
  {ρ | (∀ x, 0 ≤ ρ x) ∧ MemLp ρ 1 volume ∧ MemLp ρ (5 / 3 : ℝ≥0∞) volume}

/-- `𝒯_Z(ρ)` for a real charge `Z` (all three terms are finite on `Xcls`, as the text explains,
so the Bochner integrals are of integrable functions: `ρ^{5/3}` by `ρ ∈ L^{5/3}`; the other two
by the interpolation, Hardy-Littlewood-Sobolev and the local integrability of `|x|⁻¹`). -/
noncomputable def calT (Z : ℝ) (ρ : E3 → ℝ) : ℝ :=
  TT * ∫ x, ρ x ^ (5 / 3 : ℝ) - Z * ∫ x, ρ x / ‖x‖
    + (1 / 2) * ∫ p : E3 × E3, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖ ∂(volume.prod volume)

/-- `E^TF_Z(N)` for REAL `Z` and REAL `N` (the Proposition allows real charges; the
introduction's integer `Z`, `N` is a special case). Infimum over `ρ ∈ 𝒳` of mass `N`.
It is the infimum of a nonempty set when `N ≥ 0` (a rescaled bump, and `ρ = 0` for `N = 0`),
bounded below by the classical Thomas-Fermi bound; for `N < 0` the set is empty and the value
is a junk `0`, which never matters because every use has `N = Z` or `N = Z - m` with `Z`
tending to infinity. -/
noncomputable def ETF (Z N : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ρ ∈ Xcls, ∫ x, ρ x = N ∧ e = calT Z ρ}

/-- `I^TF_m(Z) = E^TF_Z(Z - m) - E^TF_Z(Z)` with real `m`, `Z`. -/
noncomputable def ITF (m Z : ℝ) : ℝ := ETF Z (Z - m) - ETF Z Z

/-- Eq. `eq:tf-constant` as a property of a real number `a`: for EVERY real `m > 0`,
`I^TF_m(Z) → a m^{7/3}` as `Z → ∞` through the REAL numbers (the Proposition proves it through
real charges and for every real `m > 0`; that is the strongest form and implies the integer one;
`m^{7/3}` is `Real.rpow` of a positive real). -/
def IsTFConstant (a : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → Tendsto (fun Z : ℝ => ITF m Z) atTop (𝓝 (a * m ^ (7 / 3 : ℝ)))

/-- The filter on pairs `(m, Z)` of naturals for "`m → ∞` and `Z/m → ∞` jointly" with the side
condition `Z > m ≥ 1` (a principal part): `Z/m` is the REAL quotient. -/
noncomputable def jointFilter : Filter (ℕ × ℕ) :=
  𝓟 {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2} ⊓ comap Prod.fst atTop ⊓
    comap (fun p : ℕ × ℕ => (p.2 : ℝ) / (p.1 : ℝ)) atTop

/-- Existence of `a_TF > 0` with `eq:tf-constant` (Proposition `prop:tf-identification`,
where its value is `3/7` times `q^{-4/3}`; `q` is not defined in the excerpt, so it is not
stated). The constant is not defined by `Classical.choose`: the characterization
`IsTFConstant` is the specification. -/
theorem readingTFConstantExists : ∃ a : ℝ, 0 < a ∧ IsTFConstant a := sorry

/-- Theorem `thm:main`, `eq:joint-limit`: for the `a_TF` characterized by `IsTFConstant`,
`a_TF > 0` and `I_m(Z)/m^{7/3} → a_TF` along the filter "`m → ∞`, `Z/m → ∞`, `Z > m ≥ 1`
integers". -/
theorem readingJointLimit (a : ℝ) (ha : IsTFConstant a) :
    0 < a ∧ Tendsto (fun p : ℕ × ℕ => I p.1 p.2 / (p.1 : ℝ) ^ (7 / 3 : ℝ)) jointFilter (𝓝 a) :=
  sorry

/-- `eq:iterated-upper`: the inner `limsup` is over integers `Z → ∞` with `m` fixed, taken in
`EReal` because it need not be finite; the limit in `m` through the integers is in `EReal`
too (which includes that it is finite for large `m`). The scaling by `m^{7/3} > 0` is inside the
`limsup` (equivalent to dividing the `limsup`). -/
theorem readingIteratedUpper (a : ℝ) (ha : IsTFConstant a) :
    Tendsto (fun m : ℕ =>
      limsup (fun Z : ℕ => ((I m Z / (m : ℝ) ^ (7 / 3 : ℝ) : ℝ) : EReal)) atTop)
      atTop (𝓝 (a : EReal)) := sorry

/-- `eq:iterated-lower`, same conventions with `liminf`. -/
theorem readingIteratedLower (a : ℝ) (ha : IsTFConstant a) :
    Tendsto (fun m : ℕ =>
      liminf (fun Z : ℕ => ((I m Z / (m : ℝ) ^ (7 / 3 : ℝ) : ℝ) : EReal)) atTop)
      atTop (𝓝 (a : EReal)) := sorry

end Ionization

/-! ## Paper 2: `radii.tex` -/
namespace Radii

abbrev Conf (N : ℕ) := Fin N → E3
abbrev Spins (N : ℕ) := Fin N → Fin 2
/-- States of `N` position-spin pairs, as in `Ionization.Wave`. -/
abbrev Wave (N : ℕ) := Spins N → Conf N → ℂ

/-- Antisymmetry up to null sets (states are `L²` classes). -/
def IsAntisymAE {N : ℕ} (ψ : Wave N) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) (σ : Spins N), ∀ᵐ x : Conf N,
    ψ (σ ∘ π) (x ∘ π) = ((((Equiv.Perm.sign π : ℤˣ) : ℤ)) : ℂ) * ψ σ x

/-- Squared `L²` norm. For a state in the form domain it is a Bochner integral of an integrable
function; if it equals `1` the function is integrable (a non-integrable function has
Bochner integral `0 ≠ 1`). -/
noncomputable def l2sq {N : ℕ} (ψ : Wave N) : ℝ := ∑ σ : Spins N, ∫ x, ‖ψ σ x‖ ^ 2

/-- Smooth compactly supported states, used to compute the infimum of the form (a form core of
the neutral Hamiltonian, as in `Ionization.EZ`). -/
def IsTest {N : ℕ} (ψ : Wave N) : Prop := ∀ σ, ContDiff ℝ ∞ (ψ σ) ∧ HasCompactSupport (ψ σ)

/-- Smooth-state kinetic form. -/
noncomputable def kinSmooth {N : ℕ} (ψ : Wave N) : ℝ :=
  (1 / 2) * ∑ i : Fin N, ∑ k : Fin 3, ∑ σ : Spins N,
    ∫ x, ‖fderiv ℝ (ψ σ) x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2

/-- Nuclear attraction with charge `Z = N` (neutral atom), by `lintegral` then `toReal`;
finite on `H¹` (Hardy inequality, relative form-boundedness of `|x|⁻¹`). -/
noncomputable def attr {N : ℕ} (ψ : Wave N) : ℝ :=
  ∑ i : Fin N, ∑ σ : Spins N,
    (∫⁻ x, ENNReal.ofReal ((N : ℝ) * ‖x i‖⁻¹ * ‖ψ σ x‖ ^ 2)).toReal

/-- Electron repulsion, by `lintegral` then `toReal`; finite on `H¹` by the same reason. -/
noncomputable def repul {N : ℕ} (ψ : Wave N) : ℝ :=
  ∑ i : Fin N, ∑ l : Fin N, if i < l then
    ∑ σ : Spins N, (∫⁻ x, ENNReal.ofReal (‖x i - x l‖⁻¹ * ‖ψ σ x‖ ^ 2)).toReal else 0

/-- The bottom of the spectrum of the neutral `H_Z` (`Z = N` electrons) as the infimum of the
form over normalized antisymmetric smooth compactly supported states, for the reasons given
in `Ionization.EZ` (form core, nonempty, bounded below). Used only to define ground states. -/
noncomputable def E0 (N : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : Wave N, IsTest ψ ∧ IsAntisymAE ψ ∧ l2sq ψ = 1 ∧
    e = kinSmooth ψ - attr ψ + repul ψ}

/-- `g` is the weak gradient of `ψ`: `ψ σ` and each partial derivative `g σ i k` (in the
direction `e_k` of the `i`-th particle) are in `L²`, and integration by parts holds against
every smooth compactly supported test function. This is the membership `ψ ∈ H¹` (the form
domain of `H_Z`: the Coulomb terms are form-bounded relative to the kinetic term). -/
def WeakGrad {N : ℕ} (ψ : Wave N) (g : Spins N → Fin N → Fin 3 → Conf N → ℂ) : Prop :=
  ∀ σ, MemLp (ψ σ) 2 volume ∧ ∀ i k, MemLp (g σ i k) 2 volume ∧
    ∀ φ : Conf N → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ψ σ x * fderiv ℝ φ x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))
        = - ∫ x, g σ i k x * φ x

/-- The closed form of `H_Z` at a state of the form domain with weak gradient `g`. -/
noncomputable def formValue {N : ℕ} (ψ : Wave N) (g : Spins N → Fin N → Fin 3 → Conf N → ℂ) : ℝ :=
  (1 / 2) * ∑ σ : Spins N, ∑ i : Fin N, ∑ k : Fin 3, ∫ x, ‖g σ i k x‖ ^ 2
    - attr ψ + repul ψ

/-- A normalized (neutral) ground state: a normalized antisymmetric state of the form domain
`H¹` (it has a weak gradient in `L²`) at which the form attains its infimum `E0`. Any
eigenvector of `H_Z` at the bottom of the spectrum is such a state (an eigenvector lies in the
operator domain `H²` inside the form domain, and `⟨Ψ, HΨ⟩` is the form value), so the class
contains every ground state the text means; conversely a form minimizer is an eigenvector,
so nothing else is admitted. `Z = N`. -/
def IsGroundState (N : ℕ) (ψ : Wave N) : Prop :=
  IsAntisymAE ψ ∧ l2sq ψ = 1 ∧ ∃ g, WeakGrad ψ g ∧ formValue ψ g = E0 N

/-- The density `ρ_Ψ(x) = Z ∑_σ ∫ |Ψ(x,σ_1; x_2,σ_2; …)|² dx_2…dx_Z` for `Z = n + 1`
electrons (so the first electron exists and `Z ≥ 1`), as an element of `ℝ≥0∞` (lintegral).
For `Z = 1` the inner integral is over `Conf 0 = Fin 0 → E3`, a single point of mass one,
so it is absent. -/
noncomputable def rho (n : ℕ) (ψ : Wave (n + 1)) (x : E3) : ℝ≥0∞ :=
  ((n + 1 : ℕ) : ℝ≥0∞) *
    ∑ σ : Spins (n + 1), ∫⁻ y : Conf n,
      ENNReal.ofReal (‖ψ σ (Fin.cons x y : Fin (n + 1) → E3)‖ ^ 2)

/-- Exterior mass `∫_{|x| > r} ρ_Ψ` in `ℝ≥0∞` (no `toReal`). -/
noncomputable def extMass (n : ℕ) (ψ : Wave (n + 1)) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : E3 | r < ‖x‖}, rho n ψ x

/-- `R_m(Ψ_Z) = inf {r ≥ 0 : ∫_{|x|>r} ρ ≤ m}` for `Z = n + 1` electrons and integer `m ≥ 1`.
For a normalized state `∫ρ = Z < ∞` so the exterior mass tends to `0` as `r → ∞`; hence the
set is nonempty (for `m ≥ 1`, in fact for any `m > 0`) and bounded below by `0`, so the real
`sInf` is the true infimum. -/
noncomputable def R (n m : ℕ) (ψ : Wave (n + 1)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ extMass n ψ r ≤ (m : ℝ≥0∞)}

/-- `b_TF = (81π²/2)^{1/3}`. -/
noncomputable def bTF : ℝ := (81 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)

/-- `intro:limsup`. The ground states `Ψ_Z` (`Z = n + 1`) are quantified before `m`; the inner
`limsup` is over `Z → ∞` (equivalently `n → ∞`, which includes `Z > m` eventually) at fixed
`m`, in `EReal` since it is not known to be finite; the factor `m^{1/3} > 0` is inside the
`limsup`. -/
theorem readingRadiiLimsup (Ψ : (n : ℕ) → Wave (n + 1)) (hΨ : ∀ n, IsGroundState (n + 1) (Ψ n)) :
    Tendsto (fun m : ℕ =>
      limsup (fun n : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) * R n m (Ψ n) : ℝ) : EReal)) atTop)
      atTop (𝓝 (bTF : EReal)) := sorry

/-- `intro:liminf`. -/
theorem readingRadiiLiminf (Ψ : (n : ℕ) → Wave (n + 1)) (hΨ : ∀ n, IsGroundState (n + 1) (Ψ n)) :
    Tendsto (fun m : ℕ =>
      liminf (fun n : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) * R n m (Ψ n) : ℝ) : EReal)) atTop)
      atTop (𝓝 (bTF : EReal)) := sorry

end Radii

/- ## Comments: ambiguities and choices

* Spin and measure: a state is `ψ σ x` with `σ : Fin N → Fin 2` (spin of each pair) and `x`
  the positions; the measure is Lebesgue measure (Mathlib's pi measure over `EuclideanSpace`)
  on positions and counting measure (a finite sum) on spins. Antisymmetry is
  `ψ (σ ∘ π) (x ∘ π) = sign π * ψ σ x`.
* The Hamiltonian is not an object: `E_Z(N)` is the infimum of the energy form over normalized
  antisymmetric smooth compactly supported states, which equals the spectral infimum because
  `C_c^∞` is a form core (Kato). The Coulomb terms are integrated by `lintegral` and `toReal`
  (finite on smooth compactly supported states). `E_Z(0) = 0` is by an `if`. Nonempty and
  bounded below for `N ≥ 1` (classical); I did not prove them, and a failure would give the
  junk `sInf` values.
* `I_m(Z)` uses `Z - m` in `ℕ` under `m < Z` only; limits at fixed `m` as `Z → ∞` never see
  the junk values for `Z ≤ m`.
* Thomas-Fermi: `Z`, `N`, `m` are REAL in `ETF`, `ITF`, `IsTFConstant` (the stronger
  real form, as in the Proposition: real charges and real `m > 0`); the integer statement in the
  introduction follows by restriction. `a_TF` is characterized by `IsTFConstant`; its existence
  and positivity is `readingTFConstantExists` and positivity is also part of the conclusion
  of the joint limit. It is unique (take `m = 1`). I do not use `Classical.choose`.
* Joint limit: a `Tendsto` along `jointFilter` on pairs `(m, Z)` combining `m → ∞` and the real
  quotient `Z/m → ∞` with `1 ≤ m < Z`. It is the text's order-free joint limit (the limit along
  every such sequence of pairs, equivalent to the `ε`, `M`, `R` form).
* Iterated limits: `limsup`/`liminf` in `EReal` over `Z → ∞`; the outer limit through integers
  `m → ∞` in `EReal` towards the cast of `a`. No claim about fixed `m`, the first-ionization
  bound, or the priced deficit.
* Radii: the neutral `H_Z` on `Z = n + 1` electrons indexed by `n`, so the first electron
  exists for `Z = 1`. The ground-state class is `IsGroundState`: normalized, antisymmetric,
  with weak gradient in `L²` (the form domain `H¹`), at which the form equals the infimum
  `E0` taken over the smooth core. `∃ g` is unique a.e. so the form value is well defined.
  A ground state is not assumed spherically symmetric. Existence of ground states is not stated
  (cited result); if none existed the theorem would be vacuous for that sequence only, but the
  text proves they exist.
* The exterior integral is a `lintegral` (in `ℝ≥0∞`), compared with the cast `m`; no `toReal`
  of `⊤` occurs, and `R` is a real `sInf` of a nonempty set bounded below by `0`.
* The scaling `m^{1/3}` is inside the `limsup` in `EReal`; it is a positive constant, so it
  commutes with `limsup`. The sequences run over `n` (that is `Z = n + 1`); `Z → ∞` with
  `Z > m` is the same as `n → ∞`.
* The constants in the text's lines on `b_TF` are not stated.
-/

end ReaderB

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace ReaderC

noncomputable section

/-! Reader C, family `ionization` (targets O150: ionization.tex and radii.tex).
Two papers, kept apart: the energy part (ionization.tex) and the radii part (radii.tex).
The N-electron state space and form are written once and used by both, since radii.tex
uses exactly the neutral operator H_Z, i.e. the N = Z case of the energy part. -/

/-! ## Shared N-electron state space (ionization.tex eq:hamiltonian, radii.tex intro:hamiltonian) -/

/-- Euclidean three-space R^3 (Euclidean norm). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Positions of N electrons. -/
abbrev Pos (N : ℕ) := Fin N → E3

/-- Spin labels of N electrons; index 0 is spin 1, index 1 is spin 2. -/
abbrev Spin (N : ℕ) := Fin N → Fin 2

/-- A configuration: N position-spin pairs, encoded as a pair (positions, spins). -/
abbrev Conf (N : ℕ) := Pos N × Spin N

/-- Lebesgue measure on the N positions (product of Lebesgue measures on E3). -/
def posMeasure (N : ℕ) : Measure (Pos N) :=
  Measure.pi fun _ : Fin N => (volume : Measure E3)

/-- Lebesgue on positions times counting measure on spins: the measure on configurations. -/
def cfgMeasure (N : ℕ) : Measure (Conf N) :=
  (posMeasure N).prod Measure.count

/-- Action of a permutation of the N pairs on a configuration. -/
def permConf {N : ℕ} (π : Equiv.Perm (Fin N)) (p : Conf N) : Conf N :=
  (fun i => p.1 (π i), fun i => p.2 (π i))

/-- Antisymmetric, square-integrable states (an element of the antisymmetric part of L^2),
with representatives: the antisymmetry relation holds almost everywhere. -/
def IsAntisymState (N : ℕ) (ψ : Conf N → ℂ) : Prop :=
  MemLp ψ 2 (cfgMeasure N) ∧
    ∀ π : Equiv.Perm (Fin N), ∀ᵐ p ∂(cfgMeasure N),
      ψ (permConf π p) = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) * ψ p

/-- Normalization: the spin-summed L^2 norm is one. -/
def IsNormalized (N : ℕ) (ψ : Conf N → ℂ) : Prop :=
  ∫ p, ‖ψ p‖ ^ 2 ∂(cfgMeasure N) = 1

/-- `g` is the weak partial derivative of `ψ` in the position of electron `i`, coordinate `k`,
tested against smooth compactly supported test functions of the positions, for each spin
configuration separately. The integrals are of L^2 functions against bounded compactly
supported test functions, hence integrable. -/
def HasWeakPartial (N : ℕ) (ψ g : Conf N → ℂ) (i : Fin N) (k : Fin 3) : Prop :=
  ∀ φ : Pos N → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s : Spin N,
    ∫ x, ψ (x, s) * fderiv ℝ φ x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))
        ∂(posMeasure N)
      = -∫ x, g (x, s) * φ x ∂(posMeasure N)

/-- Gradient data: for every electron i and coordinate k, an L^2 function g i k that is the
weak partial derivative of ψ. The gradient is determined a.e. by ψ, so the kinetic term
below does not depend on the choice. -/
def GradData (N : ℕ) (ψ : Conf N → ℂ) (g : Fin N → Fin 3 → Conf N → ℂ) : Prop :=
  ∀ i k, MemLp (g i k) 2 (cfgMeasure N) ∧ HasWeakPartial N ψ (g i k) i k

/-- Integrability of the Coulomb terms: the nuclear term and the electron-electron term are
integrable against |ψ|^2. For states in the form domain (H^1 in the positions, by Kato's
inequality) these hold automatically; requiring them keeps every integral honest. -/
def CoulombOK (N : ℕ) (ψ : Conf N → ℂ) : Prop :=
  (∀ i, Integrable (fun p : Conf N => ‖ψ p‖ ^ 2 * ‖p.1 i‖⁻¹) (cfgMeasure N)) ∧
  (∀ i l, Integrable (fun p : Conf N => ‖ψ p‖ ^ 2 * ‖p.1 i - p.1 l‖⁻¹) (cfgMeasure N))

/-- The admissible class for the form: normalized antisymmetric states with the Coulomb
integrability above and an L^2 gradient. This is the class of states of the form domain
of H_{Z,N} (for N electrons, nuclear charge Z), i.e. H^1-antisymmetric states. -/
def FormElt (N : ℕ) (ψ : Conf N → ℂ) (g : Fin N → Fin 3 → Conf N → ℂ) : Prop :=
  IsAntisymState N ψ ∧ IsNormalized N ψ ∧ CoulombOK N ψ ∧ GradData N ψ g

/-- The energy form of H_{Z,N} at the admissible data (ψ, g):
½ Σ_i Σ_k ∫|∇_{i,k} ψ|² − Z Σ_i ∫|x_i|⁻¹|ψ|² + Σ_{i<l} ∫|x_i − x_l|⁻¹|ψ|².
The Coulomb integrals are over the measure zero sets where a singularity sits, where
Lean's convention x⁻¹ = 0 at 0 is irrelevant. -/
def formValue (Z N : ℕ) (ψ : Conf N → ℂ) (g : Fin N → Fin 3 → Conf N → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ k, ∫ p, ‖g i k p‖ ^ 2 ∂(cfgMeasure N)
    - (Z : ℝ) * ∑ i, ∫ p, ‖ψ p‖ ^ 2 * ‖p.1 i‖⁻¹ ∂(cfgMeasure N)
    + ∑ i, ∑ l, (if i < l then ∫ p, ‖ψ p‖ ^ 2 * ‖p.1 i - p.1 l‖⁻¹ ∂(cfgMeasure N) else 0)

/-- Values of the form over admissible normalized states, as a set of reals. -/
def formValues (Z N : ℕ) : Set ℝ :=
  {c | ∃ (ψ : Conf N → ℂ) (g : Fin N → Fin 3 → Conf N → ℂ),
    FormElt N ψ g ∧ c = formValue Z N ψ g}

/-- E_Z(N) = inf σ(H_{Z,N}), modelled as the infimum of the energy form over the admissible
normalized states, in EReal (the infimum of the empty set is ⊤, of an unbounded-below set
is ⊥; the text's values are finite, and the statements below are about EReal limits, so a
junk value would show up as a failure of convergence, not as a silent number). The text's
convention E_Z(0) = 0 is written as the case distinction. -/
def energyE (Z N : ℕ) : EReal :=
  if N = 0 then 0 else sInf (((↑) : ℝ → EReal) '' formValues Z N)

/-- I_m(Z) = E_Z(Z − m) − E_Z(Z). Only used for integers Z > m ≥ 1, where Z − m is exact
in ℕ; every use is guarded by m < Z. -/
def ionI (m Z : ℕ) : EReal := energyE Z (Z - m) - energyE Z Z

/-! ## Part 1: energy (ionization.tex) -/

/-- The kinetic constant T = (3/10)(3π²)^{2/3}. -/
def Tcoef : ℝ := (3 / 10 : ℝ) * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- Thomas-Fermi admissibility of a density ρ of mass M (real), M ≥ 0: nonnegative,
ρ ∈ L^1 ∩ L^{5/3}, with the three displayed terms finite. Lebesgue measure on E3. -/
def TFAdmissible (M : ℝ) (ρ : E3 → ℝ) : Prop :=
  0 ≤ M ∧ (∀ x, 0 ≤ ρ x) ∧ MemLp ρ 1 volume ∧ MemLp ρ (5 / 3 : ℝ≥0∞) volume ∧
  (∫⁻ x, ENNReal.ofReal (ρ x)) = ENNReal.ofReal M ∧
  (∫⁻ x, ENNReal.ofReal (ρ x ^ (5 / 3 : ℝ))) < ⊤ ∧
  (∫⁻ x, ENNReal.ofReal (ρ x) * ENNReal.ofReal (‖x‖⁻¹)) < ⊤ ∧
  (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y * ‖x - y‖⁻¹)) < ⊤

/-- 𝒯_Z(ρ) for real nuclear charge Z, each term finite on the admissible class. -/
def tfValue (Z : ℝ) (ρ : E3 → ℝ) : ℝ :=
  Tcoef * (∫⁻ x, ENNReal.ofReal (ρ x ^ (5 / 3 : ℝ))).toReal
    - Z * (∫⁻ x, ENNReal.ofReal (ρ x) * ENNReal.ofReal (‖x‖⁻¹)).toReal
    + (1 / 2 : ℝ) * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y * ‖x - y‖⁻¹)).toReal

/-- Values of 𝒯_Z over admissible densities of mass M. -/
def tfValues (Z M : ℝ) : Set ℝ :=
  {c | ∃ ρ : E3 → ℝ, TFAdmissible M ρ ∧ c = tfValue Z ρ}

/-- E^TF_Z(M) for real Z and real M, in EReal. -/
def tfE (Z M : ℝ) : EReal :=
  sInf (((↑) : ℝ → EReal) '' tfValues Z M)

/-- I^TF_m(Z) = E^TF_Z(Z − m) − E^TF_Z(Z), real m and Z with m < Z used. -/
def tfI (m Z : ℝ) : EReal := tfE Z (Z - m) - tfE Z Z

/-- Inner limsup and liminf over integers Z → ∞ with m fixed, Z > m (EReal: complete lattice,
so no junk for unbounded sequences). -/
def innerLimsup (m : ℕ) : EReal :=
  Filter.limsup (fun Z : {Z : ℕ // m < Z} => ionI m Z.1) atTop

def innerLiminf (m : ℕ) : EReal :=
  Filter.liminf (fun Z : {Z : ℕ // m < Z} => ionI m Z.1) atTop

/-- Claim eq:tf-constant: for every real m > 0 the Thomas-Fermi ionization energy has the
limit a m^{7/3} as real charges Z → ∞. -/
def TFClaim (a : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m →
    Tendsto (fun Z : ℝ => tfI m Z) atTop (𝓝 ((a * m ^ (7 / 3 : ℝ) : ℝ) : EReal))

/-- Claim eq:joint-limit: I_m(Z)/m^{7/3} → a as m → ∞ and Z/m → ∞ jointly over integer pairs
Z > m ≥ 1. Stated as: for every neighbourhood U of a in EReal there are a threshold M on m
and a threshold R on the real quotient Z/m, both fixed before the pair, such that every
admissible pair (m, Z) with m ≥ M and Z/m ≥ R lands in U. -/
def JointClaim (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝 (a : EReal), ∃ M : ℕ, ∃ R : ℝ, ∀ m Z : ℕ, 1 ≤ m → M ≤ m → m < Z →
    R ≤ (Z : ℝ) / (m : ℝ) →
    ionI m Z * ((((m : ℝ) ^ (7 / 3 : ℝ))⁻¹ : ℝ) : EReal) ∈ U

/-- Claim eq:iterated-upper: lim_{m→∞} limsup_{Z→∞} I_m(Z)/m^{7/3} = a. -/
def IterUpperClaim (a : ℝ) : Prop :=
  Tendsto (fun m : ℕ => innerLimsup m * ((((m : ℝ) ^ (7 / 3 : ℝ))⁻¹ : ℝ) : EReal))
    atTop (𝓝 (a : EReal))

/-- Claim eq:iterated-lower: lim_{m→∞} liminf_{Z→∞} I_m(Z)/m^{7/3} = a. -/
def IterLowerClaim (a : ℝ) : Prop :=
  Tendsto (fun m : ℕ => innerLiminf m * ((((m : ℝ) ^ (7 / 3 : ℝ))⁻¹ : ℝ) : EReal))
    atTop (𝓝 (a : EReal))

/-- Theorem thm:main with the constant: there is a > 0 for which the Thomas-Fermi
identification (eq:tf-constant), the joint limit (eq:joint-limit), and the two iterated
limits (eq:iterated-upper, eq:iterated-lower) all hold with that same a. -/
theorem ionization_main :
    ∃ a : ℝ, 0 < a ∧ TFClaim a ∧ JointClaim a ∧ IterUpperClaim a ∧ IterLowerClaim a := by
  sorry

/-! ## Part 2: outer radii (radii.tex) -/

/-- b_TF = (81π²/2)^{1/3}. -/
def bTF : ℝ := (81 * Real.pi ^ 2 / 2) ^ (1 / 3 : ℝ)

/-- Spin-summed one-electron density of a state on Z electrons, as an ENNReal valued function
(lintegrals avoid Bochner integrals of possibly non-integrable slices). Z = n + 1 is
structural; the Z = 1 case has the integral over Fin 0 → E3, which is a point of mass one,
matching the text's convention that the integral is absent. The case Z = 0 is not used by
any claim (the claims range over Z > m ≥ 1) and is set to zero. The factor Z multiplies the
spin sum and the lintegral over the other electrons. -/
def neutralDensity : (Z : ℕ) → (Conf Z → ℂ) → E3 → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, ψ, x =>
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ s : Fin (n + 1) → Fin 2,
        ∫⁻ y, ENNReal.ofReal (‖ψ ((Fin.cons x y : Pos (n + 1)), s)‖ ^ 2) ∂(posMeasure n)

/-- Exterior radius R_m(ρ) = inf of { r ≥ 0 : ∫_{|x|>r} ρ ≤ m } in EReal. The set is
nonempty for the density of a state (finite total mass Z) and bounded below by zero; the
integral over the exterior is a lintegral, so no ENNReal.toReal of ⊤ occurs. -/
def radiusR (m : ℕ) (ρ : E3 → ℝ≥0∞) : EReal :=
  sInf (((↑) : ℝ → EReal) '' {r : ℝ | 0 ≤ r ∧
    ∫⁻ x in {x : E3 | r < ‖x‖}, ρ x ≤ ENNReal.ofReal (m : ℝ)})

/-- Neutral ground state: an admissible normalized antisymmetric state (in the form domain,
N = Z) at which the form attains its infimum energyE Z Z. The class contains every ground
state of H_Z, since it is the whole form domain; existence is a cited companion result and
is not stated. -/
def IsNeutralGround (Z : ℕ) (ψ : Conf Z → ℂ) : Prop :=
  ∃ g : Fin Z → Fin 3 → Conf Z → ℂ, FormElt Z ψ g ∧
    ((formValue Z Z ψ g : ℝ) : EReal) = energyE Z Z

/-- Inner limsup and liminf over integers Z → ∞ with Z > m at fixed m, for a family of
neutral ground states Ψ. -/
def innerLimsupR (Ψ : (Z : ℕ) → Conf Z → ℂ) (m : ℕ) : EReal :=
  Filter.limsup (fun Z : {Z : ℕ // m < Z} => radiusR m (neutralDensity Z.1 (Ψ Z.1))) atTop

def innerLiminfR (Ψ : (Z : ℕ) → Conf Z → ℂ) (m : ℕ) : EReal :=
  Filter.liminf (fun Z : {Z : ℕ // m < Z} => radiusR m (neutralDensity Z.1 (Ψ Z.1))) atTop

/-- Theorem intro:main. For every choice of neutral ground states (Ψ_Z) (quantified before
m), the limsup and liminf displays hold with b_TF. -/
theorem radii_main :
    ∀ Ψ : (Z : ℕ) → Conf Z → ℂ, (∀ Z : ℕ, 1 ≤ Z → IsNeutralGround Z (Ψ Z)) →
      Tendsto (fun m : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) : ℝ) : EReal) * innerLimsupR Ψ m)
        atTop (𝓝 (bTF : EReal)) ∧
      Tendsto (fun m : ℕ => (((m : ℝ) ^ (1 / 3 : ℝ) : ℝ) : EReal) * innerLiminfR Ψ m)
        atTop (𝓝 (bTF : EReal)) := by
  sorry

/-! ## Comment block: ambiguities and choices

Ionization energy (ionization.tex).
1. State space. Configurations are pairs (positions in E3 for each of N electrons, spins in
   Fin 2 for each electron), with the measure Lebesgue on positions times counting on spins.
   Antisymmetry under every permutation of the pairs with sign is stated a.e. on
   representatives; L^2 is MemLp with exponent 2 for the configuration measure.
2. Operator. Mathlib has no unbounded Schrödinger operators here, so the spectral infimum
   is modelled as the infimum of the energy form over normalized admissible states. The
   admissible class is the H^1-antisymmetric states with Coulomb integrability. It is the form
   domain: the Coulomb potentials are form-bounded with relative bound zero (Kato), so the
   form domain is H^1, and the class here is that domain. Using the spectral infimum of a
   self-adjoint operator equals the form infimum over the form core, and the H^1 states
   are a form core.
3. Gradient. Weak derivatives in each electron's coordinates, tested against smooth compactly
   supported functions of the positions for each spin sheet. The gradient is an existential
   witness g; the energy is a function of the witness, and the witness is a.e. unique, so the
   set of energy values is unchanged. No Classical.choose is used.
4. Integrals. Kinetic and Coulomb integrals are Bochner integrals whose integrability is
   either given by MemLp (kinetic) or stated (Coulomb). The Coulomb singularities of
   Lean's real inverse at zero (x⁻¹ = 0) lie on null sets.
5. Infimum. energyE takes the infimum in EReal. The set is nonempty and bounded below by
   the form, the text's values are finite; the EReal form lets a failure show as ⊤ or ⊥
   instead of a junk real. E_Z(0) = 0 is the case distinction N = 0 in energyE.
6. Z and N. Nuclear charge Z and electron count N are natural numbers in energyE, as the
   introduction writes. The Thomas-Fermi part uses real Z and real mass.
7. I_m(Z) is ionI m Z = energyE Z (Z − m) − energyE Z Z. ℕ subtraction is exact under m < Z,
   and every use is guarded by m < Z (the limsup/liminf index subtype and the Joint claim).
8. Thomas-Fermi. Densities are real valued nonnegative functions on E3 with the stated
   integrability and finite displayed terms. Z and N are real, so tfE is defined for real
   charge and mass. Mass M is nonnegative (admissibility), so a negative mass gives the
   empty set and ⊤, never a junk zero.
9. T = (3/10)(3π²)^{2/3} is Tcoef, with rpow exponent 2/3 of a positive base.
10. a_TF. Stated as "there is a > 0 with TFClaim a, JointClaim a, IterUpperClaim a,
    IterLowerClaim a" (the brief's allowed form). The Thomas-Fermi eq:tf-constant is over
    real m > 0 and real Z → ∞. The joint limit is over integer pairs with m → ∞ and Z/m → ∞.
11. Joint limit. Stated as: for every U a neighbourhood of a in EReal there are M : ℕ and
    R : ℝ (both before the pair) so that each admissible pair with m ≥ M, Z/m ≥ R lands in U.
    This is the Tendsto along the filter of pairs, written by its neighbourhood form.
12. Iterated limits. The inner limsup and liminf are over the subtype {Z : ℕ // m < Z} with
    atTop, in EReal, so they are total: no junk for unbounded sequences. The outer limit is
    along m : ℕ atTop with the factor (m^{7/3})^{-1} as a real power.
13. Not stated: the companion's first-ionization bound, the absence of fixed-m convergence, the
    priced-deficit material.

Outer radii (radii.tex).
14. Neutral H_Z is the N = Z instance of the form above (the text has only this case).
15. Ground state: admissible normalized state at which the form equals energyE Z Z. The
    theorem quantifies over every Ψ with that property for each Z ≥ 1, so it is not vacuous
    as long as ground states lie in the form domain (they do, by definition of the form
    domain here).
16. Density. neutralDensity uses Z (the factor), the spin sum over all spin configurations,
    and the lintegral over the remaining Z − 1 electrons with Lebesgue measure. For Z = 1
    the integral is over Fin 0 → E3, a point of mass one. A density is determined only up
    to a null set of positions by the L^2 class; the exterior mass is unaffected.
17. Radius. R_m(ρ) is the EReal infimum over {r ≥ 0 : ∫_{|x|>r} ρ ≤ m} (m cast to ℝ≥0∞
    via ENNReal.ofReal). ENNReal.ofReal (m : ℝ) for the natural number m.
18. Theorem intro:main quantifies over all sequences of neutral ground states (Ψ_Z)_{Z≥1}
    before m (the ground state Ψ_Z is quantified for each Z ≥ 1). The limsup and liminf are
    the inner limits over integers Z → ∞ with Z > m at fixed m (subtype atTop, EReal), and
    the outer limit is m → ∞ through naturals with m^{1/3} as a real power.
19. Not stated: the existence of ground states (a companion result), the constants in the
    introduction explaining b_TF, the Thomas-Fermi density identity for the limiting model.
-/

end

end ReaderC

end WrapC
