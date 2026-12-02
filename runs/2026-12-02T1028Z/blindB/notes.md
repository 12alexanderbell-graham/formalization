# Notes for H2PlusBlindB.lean (blind reader B)

## 1. Coordinates and derivation of the separated equations

Nuclei at the foci, separation R, a = R/2. Prolate spheroidal coordinates
ξ = (r₁ + r₂)/R ∈ [1, ∞), η = (r₁ − r₂)/R ∈ [−1, 1], φ ∈ [0, 2π).
Inverting: r₁ = R(ξ + η)/2, r₂ = R(ξ − η)/2.

Laplacian (standard, scale factors h_ξ = a√((ξ²−η²)/(ξ²−1)),
h_η = a√((ξ²−η²)/(1−η²)), h_φ = a√((ξ²−1)(1−η²))):

  Δ = 4/(R²(ξ² − η²)) · [ ∂_ξ (ξ²−1) ∂_ξ + ∂_η (1−η²) ∂_η
                          + (1/(ξ²−1) + 1/(1−η²)) ∂_φ² ].

Coulomb term: 1/r₁ + 1/r₂ = (2/R)(1/(ξ+η) + 1/(ξ−η)) = (2/R)·2ξ/(ξ²−η²)
= 4ξ/(R(ξ²−η²)).

Schrödinger equation with electronic energy ε:
  −½Δψ − (1/r₁ + 1/r₂)ψ = εψ.
Step 1, multiply by −2: Δψ + 2(1/r₁ + 1/r₂)ψ + 2εψ = 0.
Step 2, multiply by R²(ξ²−η²)/4:
  [∂_ξ(ξ²−1)∂_ξ + ∂_η(1−η²)∂_η + (…)∂_φ²]ψ + 2Rξ ψ + (εR²/2)(ξ²−η²)ψ = 0.
  (The Coulomb term: 2 · 4ξ/(R(ξ²−η²)) · R²(ξ²−η²)/4 = 2Rξ;
   the energy term: 2ε · R²(ξ²−η²)/4 = εR²(ξ²−η²)/2.)
Step 3, m = 0: ψ independent of φ, the ∂_φ² term vanishes.
Step 4, R = 2: 2Rξ = 4ξ and εR²/2 = 2ε:
  ∂_ξ(ξ²−1)∂_ξψ + ∂_η(1−η²)∂_ηψ + 4ξψ + 2ε(ξ² − η²)ψ = 0.
Step 5, ψ = L(ξ)M(η), divide by LM:
  [((ξ²−1)L')' + (2εξ² + 4ξ)L]/L = −[((1−η²)M')' − 2εη²M]/M =: A.
  Left side depends only on ξ, right side only on η, so both equal a constant A.

Separated equations (R = 2), as encoded in `xiOp` and `etaOp`:

  (ξ)  d/dξ[(ξ²−1) dL/dξ] + (2εξ² + 4ξ − A) L = 0,   ξ ∈ (1, ∞)
  (η)  d/dη[(1−η²) dM/dη] + (A − 2εη²) M = 0,        η ∈ (−1, 1)

Check: M·(ξ) + L·(η) = ((ξ²−1)L')'M + L((1−η²)M')' + 4ξLM + 2ε(ξ²−η²)LM,
which is the Step-4 equation; A cancels.

## 2. Sign convention for the separation constant

A is defined as the value of [((ξ²−1)L')' + (2εξ² + 4ξ)L]/L, i.e. it is
subtracted in the ξ equation and added in the η equation. With this sign,
in the united-atom-like limit where the η²-term is absent, the η equation is
Legendre's equation with A = l(l+1) (A = 0 for the s-like ground state).
A is existentially quantified; its value is not constrained.

## 3. Energies

ε = electronic energy (eigenvalue of −½Δ − 1/r₁ − 1/r₂).
E = total energy = ε + 1/R = ε + 1/2 (stated as `E = ε + 1 / 2`).
Claim: E ∈ [−0.6026342144950, −0.6026342144949] (closed interval, `Set.Icc`
with decimal real literals), equivalently ε ∈ [−1.1026342144950, −1.1026342144949].

## 4. How the analytic conditions are written

* Derivatives: Mathlib `deriv` (ordinary real derivative of functions ℝ → ℝ).
  The equations are written in the self-adjoint form
  `deriv (fun x => (x^2 - 1) * deriv L x) ξ`, not expanded into
  (ξ²−1)L'' + 2ξL'.
* Domains: L and M are functions ℝ → ℝ; only their values on [1, ∞) and
  [−1, 1] matter. The ODEs are required on the open intervals (1, ∞) and
  (−1, 1), where `deriv` is the genuine two-sided derivative.
* Regularity (at the nuclei and on the internuclear axis): ξ = 1 is the
  segment between the nuclei, η = ±1 are the axis outside the nuclei, and the
  nuclei themselves are (ξ, η) = (1, ±1). Both ODEs have regular singular
  points there with indicial exponents 0, 0, so the second solution has a
  log singularity. Regularity is expressed as `ContDiffOn ℝ 2 L (Set.Ici 1)`
  and `ContDiffOn ℝ 2 M (Set.Icc (-1) 1)`: C² up to and including the
  endpoints (Mathlib's within-set notion). This excludes the logarithmic
  solutions (not even continuous at the endpoints) and implies by continuity
  that the equations' endpoint limits hold, e.g. 2L'(1) + (2ε + 4 − A)L(1) = 0.
  ψ is then continuous at the nuclei (it has the usual cusp in Cartesian
  coordinates, which is fine).
* Bound state / normalizability: the volume element is
  (R/2)³(ξ² − η²) dξ dη dφ. Since M is continuous on the compact [−1, 1]
  and 0 ≤ ξ² − η² ≤ ξ², ∫|ψ|² dV < ∞ follows from
  `IntegrableOn (fun ξ => ξ^2 * L ξ ^ 2) (Set.Ioi 1)` (and conversely, since
  ξ² − η² ≥ ξ²−1 and M ≢ 0). For ε < 0 this excludes the exponentially
  growing solution at ξ → ∞. No separate pointwise decay condition is stated.
* Nontriviality: implied by positivity.
* Ground state: "no nodal surface" is expressed as strict positivity
  L(ξ) > 0 on [1, ∞) and M(η) > 0 on [−1, 1] (the overall sign of ψ is
  fixed without loss of generality). Nodal surfaces of ψ = LM are exactly
  the coordinate surfaces ξ = const (ellipsoids) and η = const
  (hyperboloids, including the midplane η = 0) at zeros of L or M, so this is
  exactly "ψ has no nodes". Mathematically, a positive L² eigenfunction of
  the Hamiltonian is necessarily the ground state (the ground state is
  positive and eigenfunctions for different eigenvalues are orthogonal), so
  together with the other conditions this pins E to the true ground-state
  energy; the existential is then equivalent to "the ground-state total
  energy lies in the interval".
* σ_g: gerade symmetry is added as M(−η) = M(η) on [−1, 1]. It is implied
  by positivity (the ground state is nondegenerate and the Hamiltonian is
  symmetric under η ↦ −η) and is stated only to name the state faithfully.
  m = 0 (σ) is built in by the absence of a φ-dependence.

## 5. What the formalization does not capture

* The three-dimensional operator, its self-adjoint realization, and the
  statement that ψ = L(ξ)M(η) is an eigenfunction of it are not formalized;
  the coordinate change and the separation (Section 1) are done on paper,
  not in Lean.
* "Ground state" is expressed only through nodelessness of the separated
  factors within the m = 0 sector; the facts that the global ground state
  has m = 0, is separable, and is the unique positive eigenfunction are
  physics/analysis facts not checked in Lean. Comparison with other m ≠ 0
  states, or non-separable trial states, is not expressed.
* The C² regularity on closed sets uses Mathlib's `ContDiffOn` on a set with
  boundary; smoothness of ψ as a function on ℝ³ (away from the nuclei) is
  not stated, only on the separated factors.
* Normalizability is stated through the ξ-integral bound described above
  rather than an integral over ℝ³; the reduction is argued on paper.
* Clamped nuclei / Born–Oppenheimer, nonrelativistic, point nuclei: the
  claim itself assumes these, and nothing beyond them is modelled.
* No numerical content is proved (the theorem is `sorry`).
