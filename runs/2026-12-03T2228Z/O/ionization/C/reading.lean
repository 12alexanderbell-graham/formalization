import Mathlib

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
