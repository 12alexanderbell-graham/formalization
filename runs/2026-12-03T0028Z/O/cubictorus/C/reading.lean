import Mathlib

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
