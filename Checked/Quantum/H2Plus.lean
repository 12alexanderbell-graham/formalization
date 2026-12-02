import Checked.Quantum.RadialCert
/-! The hydrogen molecular ion with clamped nuclei at internuclear distance two bohr: the separated problem in
prolate spheroidal coordinates has a nodeless bound solution whose total energy lies in a window of width one
unit of the thirteenth decimal. The statement is the frozen statement of run 2026-11-26T1628Z
(`Checked.Quantum.H2PlusBlindClosed.Freeze`, byte-identical); the proof is the certificate of runs
2026-11-26T2228Z to 2026-12-02T0228Z (angular half `Checked.Quantum.AngularCert`, radial events
`Checked.Quantum.RadialCert`, comparison in the separation constant `Checked.Quantum.RadialCompare`).
Promoted in run 2026-12-02T1028Z.

Conventions (atomic units, hartree and bohr): ξ ∈ [1, ∞) and η ∈ [−1, 1] are the prolate spheroidal coordinates,
the wave function is L(ξ) M(η), E is the total energy (electronic energy plus the nuclear repulsion), A is the
separation constant, and each equation is written in flux form with the derivative of the flux given. -/

namespace Checked.Quantum.H2Plus
open Set Filter Topology

/-- The hydrogen molecular ion with nuclei at two bohr: an energy `E` in the window and `A` with a positive
continuous radial solution `L` on `Ici 1` which tends to zero at infinity, with `L ξ ^ 2 * ξ ^ 2`
integrable, and a positive continuous angular solution `M` on `Icc (-1) 1`. -/
theorem h2plus_energy :
    ∃ E ∈ Icc (-0.6026342144950 : ℝ) (-0.6026342144949), ∃ A : ℝ, ∃ L L' M M' : ℝ → ℝ,
      ContinuousOn L (Ici 1) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt L (L' ξ) ξ) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt (fun x => (x ^ 2 - 1) * L' x)
        (-((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)) ξ) ∧
      (∀ ξ ∈ Ici (1 : ℝ), 0 < L ξ) ∧
      Tendsto L atTop (𝓝 0) ∧
      MeasureTheory.IntegrableOn (fun ξ => L ξ ^ 2 * ξ ^ 2) (Ici 1) ∧
      ContinuousOn M (Icc (-1) 1) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt M (M' η) η) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => (1 - x ^ 2) * M' x)
        ((2 * (E - 1 / 2) * η ^ 2 + A) * M η) η) ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, 0 < M η) :=
  Checked.Quantum.RadialCert.h2plus_freeze

end Checked.Quantum.H2Plus
