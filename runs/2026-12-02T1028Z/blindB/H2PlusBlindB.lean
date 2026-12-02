import Mathlib

/-!
# H₂⁺ ground state (clamped nuclei, R = 2 bohr), blind restatement B

Atomic units. Prolate spheroidal coordinates with foci at the two protons,
`ξ = (r₁ + r₂)/R ∈ [1, ∞)`, `η = (r₁ - r₂)/R ∈ [-1, 1]`, azimuth `φ`.
For an `m = 0` state `ψ = L(ξ) M(η)` with electronic energy `ε`, the
Schrödinger equation `(-½Δ - 1/r₁ - 1/r₂) ψ = ε ψ` at `R = 2` separates into
(separation constant `A`, convention: `A` is added to the `η` equation)

* `d/dξ((ξ² - 1) L') + (2 ε ξ² + 4 ξ - A) L = 0`,
* `d/dη((1 - η²) M') + (A - 2 ε η²) M = 0`.

The total energy is `E = ε + 1/R = ε + 1/2`.
See `notes.md` for the derivation and all interpretive choices.
-/

/-- Left-hand side of the radial-like (`ξ`) equation at `R = 2`. -/
noncomputable def xiOp (ε A : ℝ) (L : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  deriv (fun x => (x ^ 2 - 1) * deriv L x) ξ + (2 * ε * ξ ^ 2 + 4 * ξ - A) * L ξ

/-- Left-hand side of the angular-like (`η`) equation at `R = 2`. -/
noncomputable def etaOp (ε A : ℝ) (M : ℝ → ℝ) (η : ℝ) : ℝ :=
  deriv (fun y => (1 - y ^ 2) * deriv M y) η + (A - 2 * ε * η ^ 2) * M η

/-- The ground state `1sσ_g` of H₂⁺ at `R = 2` bohr has total energy
(electronic energy plus nuclear repulsion `1/R`) in
`[-0.6026342144950, -0.6026342144949]` hartree. -/
theorem blind_h2plus_b :
    ∃ (E ε A : ℝ) (L M : ℝ → ℝ),
      -- total energy lies in the claimed interval
      E ∈ Set.Icc (-0.6026342144950 : ℝ) (-0.6026342144949) ∧
      -- total energy = electronic energy + nuclear repulsion 1/R, R = 2
      E = ε + 1 / 2 ∧
      -- regularity: C² up to the boundary (excludes the logarithmic
      -- solutions at ξ = 1 and η = ±1, i.e. on the internuclear axis)
      ContDiffOn ℝ 2 L (Set.Ici 1) ∧
      ContDiffOn ℝ 2 M (Set.Icc (-1) 1) ∧
      -- the two separated equations
      (∀ ξ ∈ Set.Ioi (1 : ℝ), xiOp ε A L ξ = 0) ∧
      (∀ η ∈ Set.Ioo (-1 : ℝ) 1, etaOp ε A M η = 0) ∧
      -- bound state: ψ is square integrable (volume element ∝ (ξ² - η²) dξ dη dφ)
      MeasureTheory.IntegrableOn (fun ξ => ξ ^ 2 * L ξ ^ 2) (Set.Ioi 1) ∧
      -- ground state: no nodal surface (ψ = L M strictly positive)
      (∀ ξ ∈ Set.Ici (1 : ℝ), 0 < L ξ) ∧
      (∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 < M η) ∧
      -- gerade symmetry (σ_g); implied by the above, stated for fidelity
      (∀ η ∈ Set.Icc (-1 : ℝ) 1, M (-η) = M η) := by
  sorry
