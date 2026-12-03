import Mathlib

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
