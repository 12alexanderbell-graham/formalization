# Brief: blind literal reading of the clamped-nuclei hydrogen molecular ion at internuclear distance two bohr

You are an independent reader. Do not read anything in /home/claude/formalization except this brief and the output path below; in particular never open `Checked/`, `Work/`, `_archive/`, `runs/` (other than this folder), `scripts/`, `validation/`, `.lake/` sources or any `*.md` there, and do not use git to look at history.

## The problem

Atomic units (ħ = mₑ = e = 4πε₀ = 1; energies in hartree, lengths in bohr). Two protons (charge 1) are held fixed at distance R = 2 bohr; one electron moves in their Coulomb field. The electronic energy ε of a state is an eigenvalue of −½Δ − 1/r₁ − 1/r₂ (r₁, r₂ the distances of the electron to the two nuclei); its total energy is E = ε + 1/R. The ground state is 1sσ_g.

Prolate spheroidal coordinates: ξ = (r₁ + r₂)/R ∈ [1, ∞), η = (r₁ − r₂)/R ∈ [−1, 1], azimuth φ. For a state with no φ dependence, ψ = L(ξ) M(η) separates the Schrödinger equation into two ordinary differential equations with a separation constant A.

Jobs:

1. **Derive** the two separated equations yourself, with R = 2 substituted and written in terms of the total energy E (not ε), in flux form, with the separation constant A defined so that they read exactly

   - radial: d/dξ [ (ξ^P1 − Z1) · L′(ξ) ] = −((C1 · ξ + C2 · (E − N1 / D1) · ξ^P2 + A) · L(ξ)),
   - angular: d/dη [ (Z1 − η^P1) · M′(η) ] = (C2 · (E − N1 / D1) · η^P2 + A) · M(η),

   with P1, P2, Z1, C1, C2, N1, D1 plain natural-number numerals (N1 / D1 a fraction in lowest terms). Check that the two equations together give back the separated Schrödinger equation for this sign of A (A must cancel).
2. **Ranges**: Z2 is the value of ξ at the inner end of its range; W is the absolute value of the two ends of the range of η (plain natural-number numerals). K0 is the limit of L(ξ) as ξ → ∞ for a bound state (a plain numeral).
3. **Normalizability**: the volume element in these coordinates is (R/2)³ (ξ² − η²) dξ dη dφ. The claim asks for integrability on the radial range of the square of L times the power of ξ that bounds the factor (ξ² − η²) from above for every η in its range; Q1 is the power of L and Q2 that power of ξ (plain natural-number numerals).
4. **Compute yourself** (do not look the value up) the total energy E of the ground state at R = 2 to at least 16 significant digits, by two independent routes (for example: the angular equation solved by an expansion in Legendre functions or a power series with a three-term recurrence, the radial one by Jaffé's or Hylleraas's expansion or by shooting, both with Python `mpmath` at two precisions; the energy and the separation constant are found together by requiring both equations to have the regular, decaying, nodeless solution). Estimate your error.
5. **Round**: WL is the largest integer multiple of ten to the power minus thirteen not exceeding E, and WU = WL plus ten to the power minus thirteen; write both as plain decimals with exactly thirteen digits after the point and a leading minus sign (for example `-0.1234567890123`). If your error estimate does not decide the rounding, say so.

Scripts and scratch files go to a temporary directory outside the repository (e.g. /tmp/h2p_reader). Web access: a failed, blocked or timed-out WebFetch/WebSearch is recorded as "not read" — never fetch the same content with curl, wget or code; for arXiv only arxiv.org/abs or arxiv.org/pdf, never ar5iv or e-print. Do not take the energy from any web page or book: the point is an independent computation.

## What to write

ONE Lean 4 file `runs/2026-12-02T1028Z/h2p_reader/SecondReadingH2Plus.lean`, with exactly the template below. Replace each capital placeholder by your numeral (a placeholder that occurs several times gets the same numeral each time; in `(-W : ℝ)` and `(-W)` the minus sign stays and the numeral follows it with no space, and `WL`, `WU` carry their own minus sign). Nothing else changes: keep every other token, the parentheses and the order exactly as shown (`ℝ`, `atTop`, `𝓝` and the binder names are not placeholders).

```lean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
/-! Blind literal reading of the clamped-nuclei hydrogen molecular ion at internuclear distance two bohr (reader: <you>; derivation, computation and sources: <what you used>). -/
namespace Checked.Trust.SecondReading
open Set Filter Topology
/-- Hydrogen molecular ion: the window of the total energy. -/
def h2pWindow : Set ℝ := Icc (WL : ℝ) (WU)
/-- Hydrogen molecular ion: the range of ξ, type written out. -/
def h2pRadialRange : Set ℝ := Ici (Z2 : ℝ)
/-- Hydrogen molecular ion: the range of ξ. -/
def h2pRadialRangeU : Set ℝ := Ici Z2
/-- Hydrogen molecular ion: the range of ξ without its inner end. -/
def h2pRadialOpen : Set ℝ := Ioi (Z2 : ℝ)
/-- Hydrogen molecular ion: the radial flux at x. -/
noncomputable def h2pRadialFlux (L' : ℝ → ℝ) (x : ℝ) : ℝ := (x ^ P1 - Z1) * L' x
/-- Hydrogen molecular ion: the derivative of the radial flux at ξ. -/
noncomputable def h2pRadialRhs (E A : ℝ) (L : ℝ → ℝ) (ξ : ℝ) : ℝ := -((C1 * ξ + C2 * (E - N1 / D1) * ξ ^ P2 + A) * L ξ)
/-- Hydrogen molecular ion: the radial solution of a bound state at infinity. -/
def h2pDecay (L : ℝ → ℝ) : Prop := Tendsto L atTop (𝓝 K0)
/-- Hydrogen molecular ion: the radial integrand of the normalizability condition. -/
noncomputable def h2pNormWeight (L : ℝ → ℝ) (ξ : ℝ) : ℝ := L ξ ^ Q1 * ξ ^ Q2
/-- Hydrogen molecular ion: the range of η, type written out. -/
def h2pAngularRange : Set ℝ := Icc (-W : ℝ) W
/-- Hydrogen molecular ion: the range of η. -/
def h2pAngularRangeU : Set ℝ := Icc (-W) W
/-- Hydrogen molecular ion: the range of η without its ends. -/
def h2pAngularOpen : Set ℝ := Ioo (-W : ℝ) W
/-- Hydrogen molecular ion: the angular flux at x. -/
noncomputable def h2pAngularFlux (M' : ℝ → ℝ) (x : ℝ) : ℝ := (Z1 - x ^ P1) * M' x
/-- Hydrogen molecular ion: the derivative of the angular flux at η. -/
noncomputable def h2pAngularRhs (E A : ℝ) (M : ℝ → ℝ) (η : ℝ) : ℝ := (C2 * (E - N1 / D1) * η ^ P2 + A) * M η
end Checked.Trust.SecondReading
```

No other definitions and no comments other than the module doc and the docstrings above (fill in the module doc's reader, sources and method in words; write no decimal numbers or fractions in the module doc). If the problem does not fit the template, do not change the shape: say so in the module doc and in your report.

Compile the file with `export PATH=$HOME/.elan/bin:$PATH; cd /home/claude/formalization; lake env lean runs/2026-12-02T1028Z/h2p_reader/SecondReadingH2Plus.lean` (timeout 300000 ms). Do not run `lake build`.

Also write `notes.md` in the same folder: the derivation of job 1, your reasoning for jobs 2 and 3, and the computation of job 4 (method, precisions, the digits you trust, the separation constant you found in the template's convention, error estimate).

Finally report: every placeholder value; E with all digits you trust and your error estimate; what you consulted; anything uncertain. Report both files' contents in your final message.
