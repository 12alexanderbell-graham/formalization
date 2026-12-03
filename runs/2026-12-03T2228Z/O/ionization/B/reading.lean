import Mathlib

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
