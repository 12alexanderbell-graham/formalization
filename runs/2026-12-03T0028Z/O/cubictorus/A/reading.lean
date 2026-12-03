import Mathlib

/-!
# Reader A: the isoperimetric profile of the cubic flat three-torus

Blind reading of the main theorem (label `intro:main`) of the excerpt
`cubictorus/sources/cubictorus.tex`. The torus is `ℝ³ ⧸ ℤ³`, sets of the torus are
subsets of the quotient type, and every measure-theoretic or variational notion is computed
on the `ℤ³`-periodic lift of the set to Euclidean space `ℝ³`, against the Lebesgue measure on
the half-open unit cube (a fundamental domain, total mass one).
-/

open MeasureTheory Set Real
open scoped ContDiff ENNReal

noncomputable section

namespace ReaderA

/-- Euclidean three-space (the Euclidean norm, not the sup norm). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The integer lattice `ℤ³ ⊆ ℝ³`. -/
def lattice : AddSubgroup E3 where
  carrier := {x | ∀ i, ∃ n : ℤ, x i = n}
  add_mem' := by
    intro a b ha hb i
    obtain ⟨m, hm⟩ := ha i
    obtain ⟨n, hn⟩ := hb i
    exact ⟨m + n, by simp [hm, hn]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  neg_mem' := by
    intro a ha i
    obtain ⟨m, hm⟩ := ha i
    exact ⟨-m, by simp [hm]⟩

/-- The cubic flat three-torus `ℝ³/ℤ³`. -/
abbrev Torus := E3 ⧸ lattice

/-- The covering map `ℝ³ → ℝ³/ℤ³`. -/
def proj : E3 → Torus := QuotientAddGroup.mk

/-- The `ℤ³`-periodic lift of a subset of the torus. -/
def lift (S : Set Torus) : Set E3 := proj ⁻¹' S

/-- The half-open unit cube `[0,1)³`, a fundamental domain of `ℤ³`. -/
def cube : Set E3 := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The Haar probability volume of a subset of the torus: Lebesgue measure of its lift
inside the fundamental cube. -/
def torusVol (S : Set Torus) : ℝ≥0∞ := volume (lift S ∩ cube)

/-- Divergence of a vector field on `ℝ³` (used only for `C^∞` fields, so `fderiv` is the
genuine derivative). -/
def divergence (φ : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1)

/-- Admissible test fields: smooth vector fields on the torus (= `ℤ³`-periodic smooth fields on
`ℝ³`; on the compact torus every smooth field is compactly supported) of pointwise Euclidean
norm at most one. -/
def AdmissibleField (φ : E3 → E3) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ x, ∀ n ∈ lattice, φ (x + n) = φ x) ∧ ∀ x, ‖φ x‖ ≤ 1

/-- De Giorgi perimeter on the torus: total variation of the indicator,
`sup { ∫_{T³} 1_S div φ : φ smooth, ‖φ‖ ≤ 1 }`, valued in `[0, ∞]`. -/
def perimeter (S : Set Torus) : ℝ≥0∞ :=
  ⨆ (φ : E3 → E3) (_ : AdmissibleField φ),
    ENNReal.ofReal (∫ x in cube, (lift S).indicator (fun _ => (1 : ℝ)) x * divergence φ x)

/-- A finite-perimeter subset of the torus (measurable, with finite De Giorgi perimeter). -/
def FinitePerimeter (S : Set Torus) : Prop :=
  MeasurableSet (lift S) ∧ perimeter S < ⊤

/-- The profile `I_unit(V) = min{(36π)^{1/3} v^{2/3}, 2√(πv), 2}` with `v = min(V, 1 - V)`. -/
def profile (V : ℝ) : ℝ :=
  let v := min V (1 - V)
  min (min ((36 * π) ^ ((1 : ℝ) / 3) * v ^ ((2 : ℝ) / 3)) (2 * Real.sqrt (π * v))) 2

/-- A minimizing region of volume `V`. -/
def IsMinimizer (V : ℝ) (S : Set Torus) : Prop :=
  FinitePerimeter S ∧ torusVol S = ENNReal.ofReal V ∧
    ∀ S' : Set Torus, FinitePerimeter S' → torusVol S' = ENNReal.ofReal V →
      perimeter S ≤ perimeter S'

/-- A Euclidean isometry of `ℝ³` descending (with its inverse) to the torus; these are exactly
the lifts of the isometries of the flat torus `ℝ³/ℤ³`. -/
def IsTorusIsometryLift (g : E3 ≃ᵢ E3) : Prop :=
  ∀ x : E3, ∀ n ∈ lattice, g (x + n) - g x ∈ lattice ∧ g.symm (x + n) - g.symm x ∈ lattice

/-- The image of a torus set under the torus isometry induced by `g`. -/
def torusImage (g : E3 ≃ᵢ E3) (S : Set Torus) : Set Torus := proj '' (g '' lift S)

/-- Equality of torus sets up to a null set. -/
def AEEqTorus (S T : Set Torus) : Prop := lift S =ᵐ[volume] lift T

/-- The (projected) open ball of radius `r` centred at `c`. -/
def ballRegion (c : E3) (r : ℝ) : Set Torus := proj '' Metric.ball c r

/-- A shortest nonzero lattice vector: the direction of a shortest closed geodesic. -/
def IsShortestLatticeVector (u : E3) : Prop :=
  u ∈ lattice ∧ u ≠ 0 ∧ ∀ w ∈ lattice, w ≠ 0 → ‖u‖ ≤ ‖w‖

/-- The shortest closed geodesic through `proj c` with direction `u`, as a torus set. -/
def geodesic (c u : E3) : Set Torus := proj '' range (fun t : ℝ => c + t • u)

/-- The solid circular tube of radius `ρ` about the closed geodesic through `c` with
direction `u` (points at Euclidean distance `< ρ` from the lifted line). -/
def tubeRegion (c u : E3) (ρ : ℝ) : Set Torus :=
  proj '' {x | Metric.infDist x (range (fun t : ℝ => c + t • u)) < ρ}

/-- The slab of width `w` between the coordinate tori `{x_i = a}` and `{x_i = a + w}`. -/
def slabRegion (i : Fin 3) (a w : ℝ) : Set Torus :=
  proj '' {x | a ≤ x i ∧ x i ≤ a + w}

/-- Ball of the volume-`V` radius. -/
def IsBallOfVolume (V : ℝ) (R : Set Torus) : Prop :=
  ∃ c, R = ballRegion c ((3 * V / (4 * π)) ^ ((1 : ℝ) / 3))

/-- Tube of radius `√(V/π)` about a shortest closed geodesic. -/
def IsTubeOfVolume (V : ℝ) (R : Set Torus) : Prop :=
  ∃ c u, IsShortestLatticeVector u ∧ R = tubeRegion c u (Real.sqrt (V / π))

/-- Slab of width `V` between coordinate tori. -/
def IsSlabOfVolume (V : ℝ) (R : Set Torus) : Prop :=
  ∃ i a, R = slabRegion i a V

/-- The table of the theorem: `R` is a listed region for a range containing `V`. -/
def ListedRegion (V : ℝ) (R : Set Torus) : Prop :=
  (0 < V ∧ V ≤ 4 * π / 81 ∧ IsBallOfVolume V R) ∨
  (4 * π / 81 ≤ V ∧ V ≤ 1 / π ∧ IsTubeOfVolume V R) ∨
  (1 / π ≤ V ∧ V ≤ 1 / 2 ∧ IsSlabOfVolume V R)

/-- Profile: for `V ∈ (0,1)` the perimeters of finite-perimeter sets of volume `V` have least
element `I_unit(V)` (the infimum is `I_unit(V)` and it is attained). -/
theorem reading_profile (V : ℝ) (hV : V ∈ Ioo (0 : ℝ) 1) :
    IsLeast {p : ℝ≥0∞ | ∃ S : Set Torus, FinitePerimeter S ∧
        torusVol S = ENNReal.ofReal V ∧ perimeter S = p}
      (ENNReal.ofReal (profile V)) := sorry

/-- Profile, infimum form (same content, written with `⨅` over a nonempty family). -/
theorem reading_profile_iInf (V : ℝ) (hV : V ∈ Ioo (0 : ℝ) 1) :
    (⨅ (S : Set Torus) (_ : FinitePerimeter S ∧ torusVol S = ENNReal.ofReal V), perimeter S)
        = ENNReal.ofReal (profile V) ∧
      ∃ S : Set Torus, FinitePerimeter S ∧ torusVol S = ENNReal.ofReal V ∧
        perimeter S = ENNReal.ofReal (profile V) := sorry

/-- Classification for `0 < V ≤ 1/2`: every minimizer is, up to an ambient isometry and a null
set, the listed region of its range. -/
theorem reading_classification (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (S : Set Torus)
    (hS : IsMinimizer V S) :
    ∃ g : E3 ≃ᵢ E3, IsTorusIsometryLift g ∧
      ∃ R : Set Torus, ListedRegion V R ∧ AEEqTorus S (torusImage g R) := sorry

/-- The listed regions are minimizers (each listed type occurs throughout its range). -/
theorem reading_listed_are_minimizers (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2)
    (R : Set Torus) (hR : ListedRegion V R) : IsMinimizer V R := sorry

/-- Both listed types occur at each common endpoint `4π/81` and `1/π`. -/
theorem reading_both_types_at_endpoints :
    (∃ R, IsBallOfVolume (4 * π / 81) R ∧ IsMinimizer (4 * π / 81) R) ∧
    (∃ R, IsTubeOfVolume (4 * π / 81) R ∧ IsMinimizer (4 * π / 81) R) ∧
    (∃ R, IsTubeOfVolume (1 / π) R ∧ IsMinimizer (1 / π) R) ∧
    (∃ R, IsSlabOfVolume (1 / π) R ∧ IsMinimizer (1 / π) R) := sorry

/-- No further equality cases: for `0 < V ≤ 1/2` the minimizers are exactly the listed regions
(for ranges containing `V`) up to an ambient isometry and a null set. -/
theorem reading_no_further_equality_cases (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2)
    (S : Set Torus) :
    IsMinimizer V S ↔
      ∃ g : E3 ≃ᵢ E3, IsTorusIsometryLift g ∧
        ∃ R : Set Torus, ListedRegion V R ∧ AEEqTorus S (torusImage g R) := sorry

/-- For `V > 1/2` the minimizers are the complements of those at volume `1 - V`. -/
theorem reading_complements (V : ℝ) (hV : V ∈ Ioo (1 / 2 : ℝ) 1) :
    {S : Set Torus | IsMinimizer V S} = compl '' {S : Set Torus | IsMinimizer (1 - V) S} :=
  sorry

end ReaderA

end

/-
Ambiguities and choices (Reader A).

1. The torus. `Torus := E3 ⧸ lattice`, with `E3 = EuclideanSpace ℝ (Fin 3)` (Euclidean norm)
   and `lattice` the integer points. A subset of the torus is a `Set Torus`; all analysis is
   done on its `ℤ³`-periodic lift `proj ⁻¹' S`. The Haar probability volume is
   `volume (lift S ∩ [0,1)³)` (Lebesgue measure on a fundamental domain, total mass one);
   it is an `ℝ≥0∞` and is compared with `ENNReal.ofReal V`.

2. Perimeter. Mathlib has no BV functions, so the perimeter is written as De Giorgi's total
   variation of the indicator: the supremum over smooth `ℤ³`-periodic vector fields `φ` on
   `ℝ³` (= smooth vector fields on the compact torus, automatically compactly supported) with
   `‖φ(x)‖ ≤ 1` (Euclidean norm) of `∫_{[0,1)³} 1_S div φ`. The value is taken in `ℝ≥0∞`
   (each term through `ENNReal.ofReal`; harmless since `φ = 0` gives `0` and `-φ` is admissible,
   so the supremum of the real integrals is `≥ 0`); a set of infinite perimeter gets `⊤`,
   which is the genuine value, not a junk value. Smoothness is `ContDiff ℝ ∞` so the
   `fderiv` in the divergence is the true derivative. Measurability of the lift is demanded in
   `FinitePerimeter`, so the Bochner integral is of a bounded measurable function on a set of
   finite measure (no junk zero). Nothing is lost relative to the usual definition on the
   flat torus (this is the standard definition), except that the reduced boundary / Hausdorff
   measure description is not available and the perimeter is the variational one.

3. "Minimum perimeter". Written as `IsLeast` of the set of perimeters of finite-perimeter
   sets of volume `V` (infimum equal to `I(V)` and attained), and also as an `⨅` together with
   an explicit attainment. The family is nonempty, so the `⨅` is not a junk `⊤`.

4. The profile `I(V)` uses `Real.rpow` with base `36π > 0` and base `v = min(V,1-V) > 0` for
   `V ∈ (0,1)`; `Real.sqrt` of `π v > 0`. Outside `(0,1)` `profile` is not used.

5. Ambient isometries: the isometries of the flat torus are exactly the maps induced by
   Euclidean isometries `g` of `ℝ³` such that `g` and `g⁻¹` send lattice-translates to
   lattice-translates (`g(x+n) - g(x) ∈ ℤ³`); these are the maps `x ↦ Ax + b` with `A` a signed
   permutation matrix. I quantify over all such `g` (`IsTorusIsometryLift`), acting on torus
   sets by `proj '' (g '' lift S)`. "Up to a null set": the lifts are equal Lebesgue-a.e. on
   `ℝ³` (`=ᵐ[volume]`), equivalently on the fundamental cube by periodicity.

6. Regions. A ball is `proj '' ball(c, r)` (open; open/closed is irrelevant mod null sets).
   For `V ≤ 4π/81` the radius is at most `1/3 < 1/2`, so the ball embeds. A shortest closed
   geodesic is the projection of a line `c + ℝu` with `u` a shortest nonzero lattice vector
   (closed geodesics of the flat torus are projections of lines in lattice directions, of
   length `‖u‖` for primitive `u`); the tube is the projection of the set of points at
   Euclidean distance `< ρ` from that line. A slab between coordinate tori is
   `proj '' {a ≤ x_i ≤ a + V}`. Since each region family already contains all positions, the
   extra isometry `g` in the classification is redundant but kept to follow the text.

7. The table has overlapping endpoints; I read "every minimizing region is one of the
   following" as: it is a listed region for some range containing `V` (`ListedRegion`).
   I also state the (implicit) converse that each listed region is a minimizer.

8. "Both listed types occur at each common endpoint": existence of a minimizer of each of
   the two types at `V = 4π/81` (ball, tube) and at `V = 1/π` (tube, slab).

9. "There are no further equality cases": read as the exactness statement that the
   minimizers at volume `V ∈ (0, 1/2]` are precisely the listed ones (an iff). An alternative
   reading (the three branches of the profile coincide only at the transition volumes, or a
   region of a type outside its range is never a minimizer) is not stated separately; it
   follows from the iff only with extra geometric work (that the types are not a.e.
   congruent to each other).

10. Complements: for `V ∈ (1/2, 1)` the set of minimizers at `V` is the image under
    complement of the set of minimizers at `1 - V`. The trivial cases `V = 0` and `V = 1` are
    not stated ("the conclusion is trivial").
-/
