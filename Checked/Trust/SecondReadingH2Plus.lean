import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
/-! Blind literal reading of the clamped-nuclei hydrogen molecular ion at internuclear distance two bohr (run 2026-12-02T1028Z): the coefficients of the two separated equations in flux form, the ranges of the two coordinates, the limit of the radial solution at infinity, the integrand of the normalizability condition, and the window of the total energy computed by the reader. Copied verbatim (code) from `runs/2026-12-02T1028Z/h2p_reader/SecondReadingH2Plus.lean`, written by a blind reader (Sonnet subagent) from the brief committed alone before it in that folder. Source: the reader's own derivation of the separation and its own multiprecision computation of the energy by two routes (series with Taylor stepping, and a variational basis); nothing external consulted. -/
namespace Checked.Trust.SecondReading
open Set Filter Topology
/-- Hydrogen molecular ion: the window of the total energy. -/
def h2pWindow : Set ℝ := Icc (-0.6026342144950 : ℝ) (-0.6026342144949)
/-- Hydrogen molecular ion: the range of ξ, type written out. -/
def h2pRadialRange : Set ℝ := Ici (1 : ℝ)
/-- Hydrogen molecular ion: the range of ξ. -/
def h2pRadialRangeU : Set ℝ := Ici 1
/-- Hydrogen molecular ion: the range of ξ without its inner end. -/
def h2pRadialOpen : Set ℝ := Ioi (1 : ℝ)
/-- Hydrogen molecular ion: the radial flux at x. -/
noncomputable def h2pRadialFlux (L' : ℝ → ℝ) (x : ℝ) : ℝ := (x ^ 2 - 1) * L' x
/-- Hydrogen molecular ion: the derivative of the radial flux at ξ. -/
noncomputable def h2pRadialRhs (E A : ℝ) (L : ℝ → ℝ) (ξ : ℝ) : ℝ := -((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)
/-- Hydrogen molecular ion: the radial solution of a bound state at infinity. -/
def h2pDecay (L : ℝ → ℝ) : Prop := Tendsto L atTop (𝓝 0)
/-- Hydrogen molecular ion: the radial integrand of the normalizability condition. -/
noncomputable def h2pNormWeight (L : ℝ → ℝ) (ξ : ℝ) : ℝ := L ξ ^ 2 * ξ ^ 2
/-- Hydrogen molecular ion: the range of η, type written out. -/
def h2pAngularRange : Set ℝ := Icc (-1 : ℝ) 1
/-- Hydrogen molecular ion: the range of η. -/
def h2pAngularRangeU : Set ℝ := Icc (-1) 1
/-- Hydrogen molecular ion: the range of η without its ends. -/
def h2pAngularOpen : Set ℝ := Ioo (-1 : ℝ) 1
/-- Hydrogen molecular ion: the angular flux at x. -/
noncomputable def h2pAngularFlux (M' : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x ^ 2) * M' x
/-- Hydrogen molecular ion: the derivative of the angular flux at η. -/
noncomputable def h2pAngularRhs (E A : ℝ) (M : ℝ → ℝ) (η : ℝ) : ℝ := (2 * (E - 1 / 2) * η ^ 2 + A) * M η
end Checked.Trust.SecondReading
