import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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
end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

open MeasureTheory

namespace ReaderB

/-! Reading of O126: the isoperimetric profile of the cubic three-torus.
Sets of the torus are written as Z^3-periodic subsets of Euclidean 3-space. -/

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The lattice vector with integer coordinates `z`. -/
noncomputable def lat (z : Fin 3 → ℤ) : E3 := ∑ i, (z i : ℝ) • EuclideanSpace.single i (1 : ℝ)

/-- The half-open unit cube, a fundamental domain (Lebesgue measure one). -/
def cell : Set E3 := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

/-- Periodicity of a function (or of the indicator of a set) under the lattice. -/
def IsPer {α : Type*} (f : E3 → α) : Prop := ∀ (z : Fin 3 → ℤ) (x : E3), f (x + lat z) = f x

/-- Divergence of a vector field, from the Frechet derivative. Only used for smooth fields. -/
noncomputable def divg (φ : E3 → E3) (x : E3) : ℝ :=
  ∑ i, (fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) i

/-- Admissible test fields: smooth, periodic (= smooth on the torus), pointwise Euclidean norm ≤ 1. -/
def IsTestField (φ : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ IsPer φ ∧ ∀ x, ‖φ x‖ ≤ 1

/-- Perimeter on the torus (De Giorgi): sup of ∫_cell 1_E div φ over test fields; a value in `[0,∞]`. -/
noncomputable def per (E : Set E3) : ENNReal :=
  ⨆ (φ : E3 → E3) (_ : IsTestField φ), ENNReal.ofReal (∫ x in cell, E.indicator (divg φ) x)

/-- Volume of a periodic set as a subset of the torus. -/
noncomputable def vol (E : Set E3) : ENNReal := volume (E ∩ cell)

/-- Torus subsets of finite perimeter and volume `V`. -/
def Adm (V : ℝ) (E : Set E3) : Prop :=
  MeasurableSet E ∧ IsPer (E.indicator (1 : E3 → ℝ)) ∧ per E ≠ ⊤ ∧ vol E = ENNReal.ofReal V

/-- A minimizer of perimeter among admissible sets of the same volume. -/
def IsMin (V : ℝ) (E : Set E3) : Prop :=
  Adm V E ∧ ∀ F, Adm V F → per E ≤ per F

/-- The profile. -/
noncomputable def prof (V : ℝ) : ℝ :=
  min (min ((36 * Real.pi) ^ ((1 : ℝ) / 3) * (min V (1 - V)) ^ ((2 : ℝ) / 3))
           (2 * Real.sqrt (Real.pi * min V (1 - V)))) 2

/-- Isometries of the torus, lifted: isometries of 3-space carrying lattice-translate classes to
lattice-translate classes, in both directions (translations, signed permutations, compositions). -/
def IsTorusIso (g : E3 ≃ᵢ E3) : Prop :=
  (∀ x y, (∃ z, x - y = lat z) → ∃ z, g x - g y = lat z) ∧
  (∀ x y, (∃ z, x - y = lat z) → ∃ z, g.symm x - g.symm y = lat z)

/-- Same region up to an ambient (torus) isometry and a null set. -/
def Equiv (E R : Set E3) : Prop :=
  ∃ g : E3 ≃ᵢ E3, IsTorusIso g ∧ E =ᵐ[volume] (g '' R)

/-- Ball of radius `(3V/(4π))^{1/3}` about the origin (open, periodized). -/
noncomputable def ballR (V : ℝ) : Set E3 :=
  {x | ∃ z, ‖x - lat z‖ < (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)}

/-- Solid circular tube of radius `√(V/π)` about the closed geodesic along the third axis
through the origin (open, periodized). -/
noncomputable def tubeR (V : ℝ) : Set E3 :=
  {x | ∃ a b : ℤ, (x 0 - a) ^ 2 + (x 1 - b) ^ 2 < Real.sqrt (V / Real.pi) ^ 2}

/-- Slab of width `V` between the coordinate tori `x_0 = 0` and `x_0 = V`. -/
def slabR (V : ℝ) : Set E3 := {x | Int.fract (x 0) < V}

/-- Profile: for `V ∈ (0,1)` the infimum is attained and equals `I(V)`. -/
theorem readingProfile (V : ℝ) (hV : V ∈ Set.Ioo (0 : ℝ) 1) :
    IsLeast {p : ENNReal | ∃ E, Adm V E ∧ per E = p} (ENNReal.ofReal (prof V)) := sorry

/-- Classification for `0 < V ≤ 1/2`: every minimizer is, up to isometry and null set, the region
listed for (some range containing) its volume. -/
theorem readingClassification (V : ℝ) (hV : V ∈ Set.Ioc (0 : ℝ) (1 / 2)) (E : Set E3)
    (hE : IsMin V E) :
    (V ≤ 4 * Real.pi / 81 ∧ Equiv E (ballR V)) ∨
    (4 * Real.pi / 81 ≤ V ∧ V ≤ 1 / Real.pi ∧ Equiv E (tubeR V)) ∨
    (1 / Real.pi ≤ V ∧ Equiv E (slabR V)) := sorry

/-- The listed regions are minimizers in their ranges. -/
theorem readingListedAreMinimizers (V : ℝ) (hV : V ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (V ≤ 4 * Real.pi / 81 → IsMin V (ballR V)) ∧
    (4 * Real.pi / 81 ≤ V → V ≤ 1 / Real.pi → IsMin V (tubeR V)) ∧
    (1 / Real.pi ≤ V → IsMin V (slabR V)) := sorry

/-- Both types occur (are minimizers) at each common endpoint. -/
theorem readingEndpoints :
    (IsMin (4 * Real.pi / 81) (ballR (4 * Real.pi / 81)) ∧
      IsMin (4 * Real.pi / 81) (tubeR (4 * Real.pi / 81))) ∧
    (IsMin (1 / Real.pi) (tubeR (1 / Real.pi)) ∧ IsMin (1 / Real.pi) (slabR (1 / Real.pi))) := sorry

/-- No further equality cases: off the endpoints only the listed type of the range is a minimizer
(up to isometry and null set), and the other types are not. -/
theorem readingNoFurther (V : ℝ) (hV : V ∈ Set.Ioc (0 : ℝ) (1 / 2)) (E : Set E3) (hE : IsMin V E) :
    (V < 4 * Real.pi / 81 → Equiv E (ballR V) ∧ ¬ Equiv E (tubeR V) ∧ ¬ Equiv E (slabR V)) ∧
    (4 * Real.pi / 81 < V → V < 1 / Real.pi →
      Equiv E (tubeR V) ∧ ¬ Equiv E (ballR V) ∧ ¬ Equiv E (slabR V)) ∧
    (1 / Real.pi < V → Equiv E (slabR V) ∧ ¬ Equiv E (ballR V) ∧ ¬ Equiv E (tubeR V)) := sorry

/-- For `V ∈ (1/2, 1)` the minimizers are exactly the complements of the minimizers at `1 - V`
(hence, by classification, of the listed regions at `1 - V`, up to isometry and null set). -/
theorem readingComplement (V : ℝ) (hV : V ∈ Set.Ioo (1 / 2 : ℝ) 1) (E : Set E3) :
    IsMin V E ↔ IsMin (1 - V) Eᶜ := sorry

theorem readingComplementClassification (V : ℝ) (hV : V ∈ Set.Ioo (1 / 2 : ℝ) 1) (E : Set E3)
    (hE : IsMin V E) :
    (1 - V ≤ 4 * Real.pi / 81 ∧ Equiv Eᶜ (ballR (1 - V))) ∨
    (4 * Real.pi / 81 ≤ 1 - V ∧ 1 - V ≤ 1 / Real.pi ∧ Equiv Eᶜ (tubeR (1 - V))) ∨
    (1 / Real.pi ≤ 1 - V ∧ Equiv Eᶜ (slabR (1 - V))) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES.
* Torus: not a quotient type. A subset of R^3/Z^3 is a Z^3-periodic subset E of E3 = EuclideanSpace R (Fin 3)
  (IsPer of its indicator); volume is Lebesgue measure of E meet the half-open unit cube (Haar probability).
  Lost: nothing of substance; torus sets and periodic sets correspond bijectively.
* Perimeter: De Giorgi total variation on the torus: sup over C^infinity periodic fields phi with
  pointwise Euclidean norm at most 1 of the integral over the cell of 1_E div phi. Value in ENNReal (top allowed,
  sup over a nonempty family, phi = 0 included, so no junk of empty sup). Negative integrals are cut to 0 by ofReal,
  harmless since -phi is also a field. div uses fderiv only on smooth fields (no junk); integrand is integrable
  because E is measurable and div phi is continuous on the bounded cell, so no Bochner junk. Finite perimeter = per E ≠ top.
  Smooth periodic fields on R^3 = smooth fields on the torus. Lost: Mathlib has no BV theory, so no check this agrees with
  other definitions of perimeter (e.g. Hausdorff measure of the reduced boundary); it is the standard one.
* Minimum: stated as IsLeast of the set of attained perimeters (infimum attained), so no sInf junk. IsMin = admissible and
  perimeter below all admissible sets of the same volume.
* Admissible requires measurability (an assumption in the paper only implicitly).
* I(V): min of three terms with v = min V (1-V); rpow bases are positive for V in (0,1). prof is evaluated only there.
* Isometries of the torus: all isometries of the flat torus lift to isometries of R^3 that normalize Z^3 (affine maps
  with linear part a signed permutation matrix, plus any translation). I write this as an IsometryEquiv g of E3 with
  both g and g.symm carrying lattice-equivalent points to lattice-equivalent points. Includes reflections and translations.
  "Up to isometry and null set": Equiv E R := exists such g with E =ae g '' R in R^3 (equal a.e. in R^3 iff in the cell, by periodicity).
* Regions (open, periodized): ball about the origin of radius (3V/(4 pi))^(1/3); tube of radius sqrt(V/pi) about the
  closed geodesic through the origin in direction e_2 (a shortest closed geodesic has length 1: the lines in direction
  +-e_i; all others equivalent under the isometries); slab {fract x_0 < V}. Fixing center/axis loses nothing because Equiv
  absorbs them. Embeddedness: radius < 1/2 at the stated ranges.
* "Both types occur at each endpoint" written as: the listed regions are minimizers at the endpoint. readingListedAreMinimizers
  gives existence in each range (closed ranges).
* "No further equality cases": written as readingNoFurther (open ranges: exactly one type; the other types are not
  equivalent). At the endpoint two types are allowed (classification disjunction).
* Complements: V > 1/2 stated as IsMin V E iff IsMin (1-V) of the complement (set complement of the periodic set; per is
  invariant), plus classification of the complement through readingClassification's list at 1-V. "Zero or full volume
  trivial" omitted (profile stated on (0,1) only).
* The ENNReal volume and Real V are linked by vol E = ofReal V, with V in (0,1) so no truncation.
-/
end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

open MeasureTheory Set Filter Real
open scoped ENNReal Classical

namespace ReaderC

-- Model of the flat torus R^3 / Z^3 by Z^3-periodic subsets of R^3.
-- A torus subset is a Z^3-periodic subset E of R^3. Its volume is the
-- Lebesgue measure of E inside the fundamental domain [0,1)^3, which has
-- mass one, so this is the Haar probability volume of the torus.

noncomputable def fund : Set (Fin 3 → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1

def IsZ3Periodic (E : Set (Fin 3 → ℝ)) : Prop :=
  ∀ (x : Fin 3 → ℝ) (n : Fin 3 → ℤ), x ∈ E ↔ (x + fun i => (n i : ℝ)) ∈ E

noncomputable def torusVol (E : Set (Fin 3 → ℝ)) : ℝ≥0∞ := volume (E ∩ fund)

-- Divergence of a vector field on R^3.
noncomputable def divergence (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (fun y => φ y i) x (Pi.single i 1)

-- Admissible test fields: smooth, Z^3-periodic, Euclidean length at most one.
def AdmissibleField (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
  (∀ (x : Fin 3 → ℝ) (n : Fin 3 → ℤ), φ (x + fun i => (n i : ℝ)) = φ x) ∧
  ∀ x, ∑ i, (φ x i) ^ 2 ≤ 1

-- Perimeter as total variation: sup over admissible fields of the integral
-- of 1_E div phi over the fundamental domain. Value in [0, infinity].
-- For non-measurable E we set the value to infinity (convention, not a
-- junk zero from a non-integrable Bochner integral).
noncomputable def perimeter (E : Set (Fin 3 → ℝ)) : ℝ≥0∞ :=
  if MeasurableSet E then
    ⨆ (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (_ : AdmissibleField φ),
      ENNReal.ofReal (∫ x in fund, (E.indicator (fun _ => (1 : ℝ)) x) * divergence φ x)
  else ⊤

-- Torus sets of volume V (V real). Finite perimeter means perimeter < infinity.
def VolSets (V : ℝ) : Set (Set (Fin 3 → ℝ)) :=
  {E | MeasurableSet E ∧ IsZ3Periodic E ∧ perimeter E < ⊤ ∧ torusVol E = ENNReal.ofReal V}

-- The profile I(V), with v = min(V, 1 - V).
noncomputable def profile (V : ℝ) : ℝ :=
  min ((36 * π) ^ ((1 : ℝ) / 3) * (min V (1 - V)) ^ ((2 : ℝ) / 3))
      (min (2 * Real.sqrt (π * min V (1 - V))) 2)

-- Infimum of perimeters over VolSets V, in extended nonnegative reals.
-- For V in (0,1) the set is nonempty (a ball lies in it), so no empty-infimum junk.
noncomputable def minPerimeter (V : ℝ) : ℝ≥0∞ :=
  ⨅ E ∈ VolSets V, perimeter E

-- Isometries of the flat cubic torus: maps of R^3 of the form
-- x |-> (eps_i * x_{sigma i} + t_i)_i with a signed permutation and a translation.
def IsTorusIsometry (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (ε t : Fin 3 → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x, f x = fun i => ε i * x (σ i) + t i

-- Equality up to an ambient isometry and a null set (torus volume of the symmetric difference).
def AmbientEquiv (E R : Set (Fin 3 → ℝ)) : Prop :=
  ∃ f, IsTorusIsometry f ∧ torusVol (symmDiff (f ⁻¹' E) R) = 0

-- Solid ball of Euclidean radius r around c, as a periodic set.
def ballTorus (c : Fin 3 → ℝ) (r : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ n : Fin 3 → ℤ, ∑ i, (x i - c i - (n i : ℝ)) ^ 2 < r ^ 2}

-- Solid tube of radius rho about the line through c in direction a (a length-one
-- closed geodesic of the cubic torus), as a periodic set.
def tubeTorus (a : Fin 3) (c : Fin 3 → ℝ) (rho : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ n : Fin 3 → ℤ, ∑ i ∈ Finset.univ.erase a, (x i - c i - (n i : ℝ)) ^ 2 < rho ^ 2}

-- Slab between the coordinate tori x_a = s and x_a = s + w, periodic.
def slabTorus (a : Fin 3) (s w : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ n : Fin 3 → ℤ, s ≤ x a - (n a : ℝ) ∧ x a - (n a : ℝ) < s + w}

-- The listed minimizing region types for a volume V in (0, 1/2].
def ListedFor (V : ℝ) (R : Set (Fin 3 → ℝ)) : Prop :=
  (0 < V ∧ V ≤ 4 * π / 81 ∧
      ∃ c : Fin 3 → ℝ, R = ballTorus c ((3 * V / (4 * π)) ^ ((1 : ℝ) / 3))) ∨
  (4 * π / 81 ≤ V ∧ V ≤ 1 / π ∧
      ∃ (a : Fin 3) (c : Fin 3 → ℝ), R = tubeTorus a c (Real.sqrt (V / π))) ∨
  (1 / π ≤ V ∧ V ≤ 1 / 2 ∧ ∃ (a : Fin 3) (s : ℝ), R = slabTorus a s V)

def IsMinimizer (V : ℝ) (E : Set (Fin 3 → ℝ)) : Prop :=
  E ∈ VolSets V ∧ perimeter E = ENNReal.ofReal (profile V)

-- Theorem A (profile): for V in (0,1) the infimum equals I(V) and is attained.
theorem reading_profile (V : ℝ) (hV0 : 0 < V) (hV1 : V < 1) :
    minPerimeter V = ENNReal.ofReal (profile V) ∧
      ∃ E ∈ VolSets V, perimeter E = ENNReal.ofReal (profile V) := sorry

-- Theorem B (classification for 0 < V <= 1/2): every minimizer is, up to an isometry
-- and a null set, one of the listed regions for its range.
theorem reading_classification (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2)
    (E : Set (Fin 3 → ℝ)) (hE : IsMinimizer V E) :
    ∃ R, ListedFor V R ∧ AmbientEquiv E R := sorry

-- Theorem C (both types at each common endpoint): at V = 4 pi / 81 both a ball and a
-- tube are minimizers; at V = 1 / pi both a tube and a slab are minimizers.
theorem reading_both_types_endpoints :
    (∃ E, IsMinimizer (4 * π / 81) E ∧
        ∃ c : Fin 3 → ℝ, AmbientEquiv E (ballTorus c ((3 * (4 * π / 81) / (4 * π)) ^ ((1 : ℝ) / 3)))) ∧
    (∃ E, IsMinimizer (4 * π / 81) E ∧
        ∃ (a : Fin 3) (c : Fin 3 → ℝ), AmbientEquiv E (tubeTorus a c (Real.sqrt ((4 * π / 81) / π)))) ∧
    (∃ E, IsMinimizer (1 / π) E ∧
        ∃ (a : Fin 3) (c : Fin 3 → ℝ), AmbientEquiv E (tubeTorus a c (Real.sqrt ((1 / π) / π)))) ∧
    (∃ E, IsMinimizer (1 / π) E ∧
        ∃ (a : Fin 3) (s : ℝ), AmbientEquiv E (slabTorus a s (1 / π))) := sorry

-- Theorem D (no further equality cases): for 0 < V <= 1/2 the minimizers at V are exactly
-- the sets ambient-equivalent to a listed region for V (the converse is the no-further claim).
theorem reading_no_further_equality (V : ℝ) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2)
    (E : Set (Fin 3 → ℝ)) :
    IsMinimizer V E ↔ ∃ R, ListedFor V R ∧ AmbientEquiv E R := sorry

-- Theorem E (complements for V > 1/2): every minimizer of volume V is the complement, up to an
-- isometry and a null set, of a listed region for volume 1 - V.
theorem reading_complements (V : ℝ) (hV0 : 1 / 2 < V) (hV1 : V < 1)
    (E : Set (Fin 3 → ℝ)) (hE : IsMinimizer V E) :
    ∃ R, ListedFor (1 - V) R ∧ AmbientEquiv Eᶜ R := sorry

end ReaderC

/- Ambiguities and choices (cubictorus, reader C).

1. Torus as periodic sets: a torus subset is a Z^3-periodic subset of R^3. Volume is the Lebesgue
   measure of E intersected with the fundamental domain [0,1)^3 (mass one). Points of the torus are
   represented by orbits; sets are compared through their periodic lifts.

2. Perimeter: total variation, the supremum of the integral of 1_E times div phi over the fundamental
   domain, over Z^3-periodic smooth fields phi with Euclidean length at most one everywhere. This is
   the standard definition on the torus, lifted to periodic sets in R^3. Lost: Mathlib has no BV
   functions, no De Giorgi reduced boundary and no coarea formula; the value is defined here
   directly as the variation, so "finite-perimeter" means perimeter < infinity. Non-measurable sets
   get the value infinity by convention (not an integral junk zero). The ENNReal sup is junk-free.

3. Measurability: "finite-perimeter subset" is taken as measurable with finite perimeter. The volume
   constraint is torusVol E = ofReal V, which uses the outer measure via volume on the intersection,
   so the constraint is on the measure of E intersected with the fundamental domain.

4. Infimum: minPerimeter V is an infimum in extended reals over VolSets V; it is nonempty for V in
   (0,1) (a ball is in it), so no empty-infimum junk. Attainment is stated separately as an existence.

5. Profile: I(V) = min of (36 pi)^(1/3) v^(2/3), 2 sqrt(pi v), and 2 with v = min(V, 1-V). Real.rpow
   is applied only to positive bases for V in (0,1); v is positive there.

6. Ambient isometries: the group of maps x |-> (eps_i x_{sigma i} + t_i) with eps_i in {+1, -1},
   sigma a permutation of three coordinates, t a real translation vector. This is the isometry group
   of the flat cubic torus (signed permutations semidirect torus translations). AmbientEquiv uses the
   torus volume of the symmetric difference of f^{-1}(E) and R, so equality is up to a null set.

7. Shortest closed geodesics: closed geodesics of length one are the lines in the coordinate
   directions, so tubes are indexed by an axis a, a centre c in R^3 (only its transverse coordinates
   matter), and radius rho. The tube has torus volume pi rho^2, so rho = sqrt(V/pi) gives volume V.

8. Ball: radius (3V/(4 pi))^(1/3), so the ball has volume V (4/3 pi r^3 = V). The ball is a
   Euclidean ball in the periodic lift; for these volumes radii are below one half, so it embeds.

9. Slab: between coordinate tori x_a = s and x_a = s + w, width w = V; torus volume is w.

10. Classification: "up to an ambient isometry and a null set" is AmbientEquiv. The listed type for
    V depends on the range; at the endpoints both adjacent types are listed (ListedFor allows both
    closed ranges). The complement statement uses the listed region for volume 1 - V.

11. "No further equality cases" is read as an iff: a set is a minimizer at V in (0, 1/2] exactly when
    it is ambient-equivalent to a listed region. The reverse implication asserts that all listed
    regions are minimizers; this is the attainment part and is not separately assumed.

12. The paper's displayed profile uses I_unit(V) with the minimum over three expressions; the
    rewriting into v = min(V, 1-V) is as written in the text. The paper's statement of
    the listed-range intervals uses closed ranges with overlap only at endpoints, reproduced here.

13. Complement statement: for V > 1/2 the set E^c is the periodic complement and is compared with a
    listed region of volume 1 - V. "At zero or full volume trivial" is not formalized.
-/
end WrapC

