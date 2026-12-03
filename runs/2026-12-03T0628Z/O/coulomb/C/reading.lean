import Mathlib

/-!
Blind reading C of O137, "A counterexample to the Monge ansatz for the
three-marginal Coulomb cost". Source used: coulomb/sources/coulomb.tex only.

Setting: Euclidean space R^d (d = 3 for the Coulomb cost). Costs take values in
the extended nonnegative reals, so +infinity is kept as a value, not replaced.
Probability measures are on R^d, couplings on (R^d)^3, and Monge plans are pairs
of Borel self-maps preserving mu.
-/

open Filter Topology MeasureTheory Set

namespace ReaderC

noncomputable section

/-- Euclidean space R^d. -/
abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pair cost |x - y|^(-s) with value +infinity when x = y. Values in ℝ≥0∞. -/
def pairCost (d : ℕ) (s : ℝ) (x y : Ed d) : ENNReal :=
  if x = y then ⊤ else ENNReal.ofReal (dist x y ^ (-s))

/-- Three-marginal cost c(x1, x2, x3) = sum over i < j of pairCost(x_i, x_j).
Coulomb cost: d = 3, s = 1. Any coincidence makes the sum +infinity. -/
def tripleCost (d : ℕ) (s : ℝ) (p : Ed d × Ed d × Ed d) : ENNReal :=
  pairCost d s p.1 p.2.1 + pairCost d s p.1 p.2.2 + pairCost d s p.2.1 p.2.2

/-- The Coulomb cost on (R^3)^3. -/
def coulombCost (p : Ed 3 × Ed 3 × Ed 3) : ENNReal := tripleCost 3 1 p

/-- π is a coupling of μ with itself and itself: a probability measure on
(R^d)^3 whose three coordinate marginals are all μ. -/
def IsCoupling {d : ℕ} (μ : Measure (Ed d)) (π : Measure (Ed d × Ed d × Ed d)) : Prop :=
  IsProbabilityMeasure π ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.1) π = μ ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.2.1) π = μ ∧
    Measure.map (fun p : Ed d × Ed d × Ed d => p.2.2) π = μ

/-- Kantorovich infimum E_*(mu) = inf over couplings of the integral of the cost,
in ℝ≥0∞. The set of couplings contains the product measure, so the infimum is
over a nonempty set; the integral is a lintegral, so an infinite value stays
infinite. -/
def Estar (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) : ENNReal :=
  ⨅ (π : Measure (Ed d × Ed d × Ed d)) (_ : IsCoupling μ π), ∫⁻ p, tripleCost d s p ∂π

/-- A Borel map T preserving μ: measurable with pushforward equal to μ. The
measurability condition prevents Measure.map (junk zero for non-AE-measurable)
from giving a spurious pushforward. -/
def IsPresMap {d : ℕ} (μ : Measure (Ed d)) (T : Ed d → Ed d) : Prop :=
  Measurable T ∧ Measure.map T μ = μ

/-- Cost of the Monge pair (T2, T3): the lintegral over mu of c(x, T2 x, T3 x). -/
def MongeCost (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) (T2 T3 : Ed d → Ed d) : ENNReal :=
  ∫⁻ x, tripleCost d s (x, T2 x, T3 x) ∂μ

/-- Monge infimum over pairs of preserving Borel maps. The infimum is over a
nonempty index set since (identity, identity) is an admissible pair. -/
def MongeInf (d : ℕ) (s : ℝ) (μ : Measure (Ed d)) : ENNReal :=
  ⨅ (T2 : Ed d → Ed d) (T3 : Ed d → Ed d) (_ : IsPresMap μ T2 ∧ IsPresMap μ T3),
    MongeCost d s μ T2 T3

/-- A smooth compactly supported density rho on R^d with smooth compactly supported
square root, nonnegative, with integral one. -/
structure SmoothDensity (d : ℕ) where
  ρ : Ed d → ℝ
  nonneg : ∀ x, 0 ≤ ρ x
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  compact : HasCompactSupport ρ
  mass : ∫ x, ρ x = 1
  sqrt_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (ρ x))
  sqrt_compact : HasCompactSupport (fun x => Real.sqrt (ρ x))

/-- mu = rho dx on R^d, as a measure. -/
def Mu {d : ℕ} (D : SmoothDensity d) : Measure (Ed d) :=
  volume.withDensity (fun x => ENNReal.ofReal (D.ρ x))

/-- Properties of the theorem thm:main (and thm:riesz, with general d and s):
E_* finite, attained by a coupling, and every pair of preserving Borel maps has
cost strictly greater than E_*; the cost may be infinite. -/
def MainProps (d : ℕ) (s : ℝ) (D : SmoothDensity d) : Prop :=
  Estar d s (Mu D) ≠ ⊤ ∧
  (∃ π : Measure (Ed d × Ed d × Ed d), IsCoupling (Mu D) π ∧
      ∫⁻ p, tripleCost d s p ∂π = Estar d s (Mu D)) ∧
  ∀ T2 T3 : Ed d → Ed d, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
    Estar d s (Mu D) < MongeCost d s (Mu D) T2 T3

/-- Monge infimum equals E_*, every pair strictly greater, and pairs with
finite cost approach the infimum: for every positive epsilon there is a pair of
preserving maps with finite cost and cost less than E_* + epsilon. -/
def InfimaProps (d : ℕ) (s : ℝ) (D : SmoothDensity d) : Prop :=
  MongeInf d s (Mu D) = Estar d s (Mu D) ∧
  (∀ T2 T3 : Ed d → Ed d, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
    Estar d s (Mu D) < MongeCost d s (Mu D) T2 T3) ∧
  (∀ ε : ENNReal, 0 < ε → ∃ T2 T3 : Ed d → Ed d,
    IsPresMap (Mu D) T2 ∧ IsPresMap (Mu D) T3 ∧
    MongeCost d s (Mu D) T2 T3 < ⊤ ∧
    MongeCost d s (Mu D) T2 T3 < Estar d s (Mu D) + ε)

/-- Theorem thm:main: there is a smooth compactly supported density rho with
smooth compactly supported square root, such that E_* is finite, attained by a
coupling, and every pair of preserving Borel maps has strictly larger cost. -/
theorem reader_main : ∃ D : SmoothDensity 3, MainProps 3 1 D := sorry

/-- Proposition prop:equal-infima for the density of thm:main: the Monge infimum
equals E_*, every pair is strictly greater, and pairs with finite cost approach
the infimum. Stated for any density satisfying the properties of thm:main. -/
theorem reader_equal_infima (D : SmoothDensity 3) (hD : MainProps 3 1 D) :
    InfimaProps 3 1 D := sorry

/-- Abstract sentence 1: a smooth compactly supported probability density on R^3,
with a smooth compactly supported square root, for which the three-marginal
Coulomb transport minimum is not attained by any pair of measure-preserving
Borel maps. -/
theorem reader_abstract_1 : ∃ D : SmoothDensity 3,
    ∀ T2 T3 : Ed 3 → Ed 3, IsPresMap (Mu D) T2 → IsPresMap (Mu D) T3 →
      MongeCost 3 1 (Mu D) T2 T3 ≠ Estar 3 1 (Mu D) := sorry

/-- Abstract sentence 2: the Monge and Kantorovich infima agree, and preserving
maps are constructed whose costs approach the Kantorovich minimum. Stated as
the infimum equality and the approach property (the approach property is the
ε-form of InfimaProps). -/
theorem reader_abstract_2 : ∃ D : SmoothDensity 3,
    MongeInf 3 1 (Mu D) = Estar 3 1 (Mu D) ∧
    (∀ ε : ENNReal, 0 < ε → ∃ T2 T3 : Ed 3 → Ed 3,
      IsPresMap (Mu D) T2 ∧ IsPresMap (Mu D) T3 ∧
      MongeCost 3 1 (Mu D) T2 T3 < Estar 3 1 (Mu D) + ε) := sorry

/-- Theorem thm:riesz: for every integer d >= 2 and real s > 0, there is a density
rho on R^d with the properties of thm:main for the Riesz cost c_s, and the
infimum equality with approach. -/
theorem reader_riesz : ∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, 0 < s →
    ∃ D : SmoothDensity d, MainProps d s D ∧ InfimaProps d s D := sorry

end

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, O137)

1. Cost type and infinity. The cost is ENNReal-valued (ℝ≥0∞). Each pair cost is
   pairCost: +infinity when two points coincide (the "if x = y then ⊤" branch),
   otherwise ofReal(dist^(-s)). The triple cost is the sum of the three pair costs,
   so any coincidence gives +infinity. The Coulomb cost is the case d = 3, s = 1,
   where dist^(-1) = 1/|x - y|. The junk of Real.rpow at 0 (0^(-s) = 0 in Mathlib)
   is avoided by the explicit ⊤ branch.

2. Couplings. Pi(mu, mu, mu) is the set of probability measures on (R^d)^3 with
   the three coordinate marginals equal to mu. Marginals use Measure.map with the
   projection maps (measurable, so no junk zero). The product measure is a coupling,
   so the set is nonempty.

3. E_*(mu) is an infimum in ℝ≥0∞ over couplings of the lintegral of the cost. The
   infimum is over a nonempty set; an infinite lintegral is an honest value ⊤, not
   0. The finiteness claim "E_* finite" is E_* ≠ ⊤.

4. Monge plans. A Borel map T is required to be Measurable, and its pushforward
   Measure.map T mu must equal mu. The measurability conjunct is needed because
   Measure.map of a non-AE-measurable map is the zero measure (a junk value), so
   without it the pushforward condition would be vacuous for bad maps. Monge
   pairs are (T2, T3) with both preserving mu. The Monge infimum (MongeInf) is
   over a nonempty set: the identity pair is admissible.
   The coupling (Id, T2, T3)_# mu is not written separately; the cost of the Monge
   pair is written directly as the lintegral over mu of c(x, T2 x, T3 x), which is
   the same thing (the pushforward of mu under x ↦ (x, T2 x, T3 x) integrated
   against c).

5. Density. mu = rho dx is Measure via withDensity of ENNReal.ofReal(rho). The
   conditions rho >= 0, integral one, rho in C_c^infinity, and sqrt(rho) in
   C_c^infinity are fields of SmoothDensity. The integral is a Bochner integral of a
   compactly supported continuous function, so integrability holds and it is not a
   junk integral.

6. "Pairs with finite cost approach it." Read as the epsilon form: for every
   epsilon > 0 in ℝ≥0∞ there is a pair of preserving Borel maps with finite cost
   that is less than E_* + epsilon (InfimaProps third conjunct). The
   sequential form (a sequence of finite-cost pairs whose costs converge to E_*) is
   equivalent for ℝ≥0∞ values, but not written separately.

7. The abstract's sentences. Sentence 1: non-attainment by any pair of preserving
   Borel maps, written as MongeCost ≠ Estar. Sentence 2: the infima agree and
   preserving maps approach the Kantorovich minimum. The abstract has a third
   sentence about d >= 2 and s > 0; this is the thm:riesz claim and is not repeated.
   Each abstract sentence is an existential over the density (the abstract says we
   construct the density).

8. Theorem thm:main. The existential is over a SmoothDensity 3 satisfying MainProps
   with d = 3 and s = 1. The cost is tripleCost 3 1, the Coulomb cost. Both the
   existence of the density and the properties are in one ∃.

9. Proposition prop:equal-infima is stated for any density D satisfying MainProps
   (the density of thm:main) with InfimaProps as conclusion. "The probability measure
   mu of Theorem" is read as the measure of such a density.

10. Theorem thm:riesz: for every integer d >= 2 and real s > 0, the existence of a
    density with MainProps (E_s finite, attained, strict) and InfimaProps (infima
    equal, approach). The left-hand side can be infinite (the costs are ℝ≥0∞).
    The parameter s is real and positive as printed.

11. Smoothness and the Euclidean norm. ContDiff with order infinity is written as
    (⊤ : ℕ∞). The norm on EuclideanSpace is the Euclidean one, and dist is the
    Euclidean distance, as the excerpt's |·| is the Euclidean norm.

12. Not written: the History paragraph, the remark about the Monge or co-motion
    ansatz in DFT, and the sentence about symmetrizations (permutation averaging
    preserves marginals and cost). The symmetrization sentence is a consequence the
    excerpt describes, not a numbered claim.
-/
