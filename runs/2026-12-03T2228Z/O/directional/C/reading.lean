import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

noncomputable section

/-! Reader C, family `directional` (target O151): zeroone.tex (dimension at least three,
strict ellipticity) and ballisticity.tex (dimension at least two, uniform ellipticity).
The common objects (lattice, steps, rows, environment, quenched and annealed laws) are
defined once below: both papers use the same U, the same simplex, the same product law and
the same Markov chain. The settings are kept apart in the two sections. -/

/-! ## Common objects -/

/-- Lattice sites Z^d as integer vectors (Fin d → ℤ). -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The 2d steps U = {±e_1, …, ±e_d}, indexed by pairs (i, b): (i, true) is +e_i and
(i, false) is −e_i. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- The step vector of an index, as an element of Z^d. -/
def stepVec {d : ℕ} (e : Step d) : Site d :=
  fun j => if j = e.1 then (if e.2 then 1 else -1) else 0

/-- The simplex of rows P_U = Δ_U: nonnegative entries summing to one (this is exactly
the set [0,1]^U with sum one). Its σ-field is the Borel σ-field of the subspace, inherited
from the product σ-field of Step d → ℝ. -/
abbrev Row (d : ℕ) := {p : Step d → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- Environments Ω = P_U^{Z^d} with the product σ-field. -/
abbrev Env (d : ℕ) := Site d → Row d

/-- Path space (Z^d)^{N_0} with the coordinate σ-field. -/
abbrev Path (d : ℕ) := ℕ → Site d

/-- The product environment law ℙ = μ^{⊗Z^d}, Mathlib's infinite product of probability
measures indexed by the countable set Z^d. -/
def envLaw {d : ℕ} (μ : Measure (Row d)) : Measure (Env d) :=
  Measure.infinitePi fun _ : Site d => μ

/-- Strict ellipticity (zeroone.tex eq:ellipticity): μ-almost every row has all entries
positive. No lower bound. -/
def StrictEll {d : ℕ} (μ : Measure (Row d)) : Prop :=
  μ {p | ∀ e, 0 < p.1 e} = 1

/-- Uniform ellipticity (ballisticity.tex): some κ > 0 with min entry at least κ almost surely. -/
def UnifEll {d : ℕ} (ν : Measure (Row d)) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ν {p | ∀ e, κ ≤ p.1 e} = 1

/-- Transition weight from z to z' under the row ω(z, ·): the sum over steps e with
z' = z + stepVec e. The steps are distinct, so at most one term is nonzero. -/
def stepProb {d : ℕ} (ω : Env d) (z z' : Site d) : ℝ :=
  ∑ e : Step d, if z' = z + stepVec e then (ω z).1 e else 0

/-- The quenched law P_{x,ω} is characterized by its finite-dimensional cylinder
probabilities: Q(X_0 = y_0, …, X_n = y_n) = 1{y_0 = x} ∏_{k<n} ω(y_k, y_{k+1} − y_k),
with the product understood through stepProb (zero unless each step is a unit step).
This is the Markov property P(X_{n+1} = X_n + e | X_0, …, X_n) = ω(X_n, e) written on
cylinders. Such a probability measure exists (Ionescu-Tulcea, Mathlib's Kernel.traj) and
is unique (cylinders form a π-system generating the path σ-field); the claims below quantify
over any family with this property. -/
def IsQuenchedLaw {d : ℕ} (x : Site d) (ω : Env d) (Q : Measure (Path d)) : Prop :=
  IsProbabilityMeasure Q ∧
    ∀ (n : ℕ) (y : Fin (n + 1) → Site d),
      Q {p | ∀ k : Fin (n + 1), p k.1 = y k} =
        ENNReal.ofReal ((if y 0 = x then (1 : ℝ) else 0) *
          ∏ k : Fin n, stepProb ω (y k.castSucc) (y k.succ))

/-- A quenched family: for each start x, a law Q x ω that is the quenched law for every
environment ω, and that is measurable in ω on each measurable event. The measurability is
needed for the annealed integral to be a genuine integral. -/
def IsQuenchedFamily {d : ℕ} (Q : Site d → Env d → Measure (Path d)) : Prop :=
  ∀ x : Site d, (∀ ω : Env d, IsQuenchedLaw x ω (Q x ω)) ∧
    ∀ B : Set (Path d), MeasurableSet B → Measurable (fun ω : Env d => Q x ω B)

/-- The annealed law P_x(B) = ∫ P_{x,ω}(B) ℙ(dω), as a lintegral in [0, ∞]; the environment is
drawn once and the walk then moves in that fixed environment. -/
def annealed {d : ℕ} (μ : Measure (Row d)) (Q : Site d → Env d → Measure (Path d))
    (x : Site d) (B : Set (Path d)) : ℝ≥0∞ :=
  ∫⁻ ω, Q x ω B ∂(envLaw μ)

/-- Dot product of two vectors of ℝ^d. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ j, u j * v j

/-- The Euclidean unit sphere S^{d−1} ⊂ ℝ^d, as the set of vectors with sum of squares one
(a set in Fin d → ℝ, avoiding the sup norm of Mathlib's Fin d → ℝ). -/
def sphere (d : ℕ) : Set (Fin d → ℝ) :=
  {ℓ | ∑ j, ℓ j ^ 2 = 1}

/-- A_ℓ = {X_n · ℓ → +∞} for ℓ ∈ ℝ^d. Measurable, being defined by a Tendsto of measurable
real functions of the path coordinates. -/
def escape {d : ℕ} (ℓ : Fin d → ℝ) : Set (Path d) :=
  {p | Tendsto (fun n : ℕ => dot (fun j => ((p n j : ℤ) : ℝ)) ℓ) atTop atTop}

/-- The event X_n / n → v in ℝ^d (coordinatewise, equal to convergence in the Euclidean
topology). -/
def velocityEvent {d : ℕ} (v : Fin d → ℝ) : Set (Path d) :=
  {p | Tendsto (fun n : ℕ => fun j => ((n : ℝ)⁻¹) * ((p n j : ℤ) : ℝ)) atTop (𝓝 v)}

/-- The event liminf_n X_n · ℓ / n > 0, written as: there is a positive c, chosen per path
and inside the event, with c ≤ X_n · ℓ / n eventually. For a real liminf this is equivalent
to liminf > 0 (including +∞). -/
def ballisticEvent {d : ℕ} (ℓ : Fin d → ℝ) : Set (Path d) :=
  {p | ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c ≤ ((n : ℝ)⁻¹) * dot (fun j => ((p n j : ℤ) : ℝ)) ℓ}

/-! ## Part 1: directional zero-one law (zeroone.tex) -/

/-- Theorem thm:main of zeroone.tex: for d ≥ 3, every i.i.d. environment law μ with strict
ellipticity, and every fixed nonzero ℓ ∈ ℝ^d, the annealed escape probability from 0 in
direction ℓ is 0 or 1. The quenched family is any family with the quenched-law property. -/
theorem zeroOne_main (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Row d)) [IsProbabilityMeasure μ]
    (hμ : StrictEll μ) (Q : Site d → Env d → Measure (Path d)) (hQ : IsQuenchedFamily Q)
    (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0) :
    annealed μ Q 0 (escape ℓ) = 0 ∨ annealed μ Q 0 (escape ℓ) = 1 := by
  sorry

/-! ## Part 2: directional transience implies ballisticity (ballisticity.tex) -/

/-- Theorem thm:main of ballisticity.tex: for d ≥ 2, uniform ellipticity, and ℓ on the
Euclidean unit sphere with P_0(A_ℓ) = 1, there is a deterministic vector v with v · ℓ > 0 and
P_0(X_n / n → v) = 1. -/
theorem directional_implies_velocity (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ sphere d)
    (hA : annealed ν Q 0 (escape ℓ) = 1) :
    ∃ v : Fin d → ℝ, 0 < dot v ℓ ∧ annealed ν Q 0 (velocityEvent v) = 1 := by
  sorry

/-- The "in particular" sentence of ballisticity.tex: under the same hypotheses the walk is
ballistic in the direction ℓ, that is P_0(liminf X_n · ℓ / n > 0) = 1. -/
theorem directional_implies_ballistic (d : ℕ) (hd : 2 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ∈ sphere d)
    (hA : annealed ν Q 0 (escape ℓ) = 1) :
    annealed ν Q 0 (ballisticEvent ℓ) = 1 := by
  sorry

/-- The almost-sure deterministic vector limit is unique: two vectors that are each the
P_0-almost sure limit of X_n / n are equal. -/
theorem velocity_unique (d : ℕ) (ν : Measure (Row d)) [IsProbabilityMeasure ν]
    (Q : Site d → Env d → Measure (Path d)) (hQ : IsQuenchedFamily Q)
    (v w : Fin d → ℝ) (hv : annealed ν Q 0 (velocityEvent v) = 1)
    (hw : annealed ν Q 0 (velocityEvent w) = 1) :
    v = w := by
  sorry

/-- Corollary cor:positive-transience of ballisticity.tex. For d ≥ 3, uniform ellipticity,
nonzero ℓ ∈ ℝ^d with P_0(A_ℓ) > 0, there is one deterministic nonzero v with v · ℓ > 0 and
P_0(X_n / n → v) = 1, such that for that same v: the sets of unit directions with
P_0(A_u) = 1, with P_0(A_u) > 0, and with v · u > 0 coincide; and P_0(A_u) = 0 for every
unit u with v · u ≤ 0. The equalities are over fixed directions, not simultaneous. -/
theorem positive_transience (d : ℕ) (hd : 3 ≤ d) (ν : Measure (Row d))
    [IsProbabilityMeasure ν] (hν : UnifEll ν) (Q : Site d → Env d → Measure (Path d))
    (hQ : IsQuenchedFamily Q) (ℓ : Fin d → ℝ) (hℓ : ℓ ≠ 0)
    (hpos : 0 < annealed ν Q 0 (escape ℓ)) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ 0 < dot v ℓ ∧ annealed ν Q 0 (velocityEvent v) = 1 ∧
      {u | u ∈ sphere d ∧ annealed ν Q 0 (escape u) = 1} =
        {u | u ∈ sphere d ∧ 0 < annealed ν Q 0 (escape u)} ∧
      {u | u ∈ sphere d ∧ 0 < annealed ν Q 0 (escape u)} =
        {u | u ∈ sphere d ∧ 0 < dot v u} ∧
      ∀ u ∈ sphere d, dot v u ≤ 0 → annealed ν Q 0 (escape u) = 0 := by
  sorry

/-! ## Comment block: ambiguities and choices

Common objects.
1. U is indexed by Fin d × Bool, with (i, true) = +e_i and (i, false) = −e_i; a step acts on
   Z^d by adding stepVec. Both papers use the same U.
2. P_U is the subtype of Step d → ℝ with nonnegative entries summing to one. This equals the
   text's set of p in [0,1]^U with sum one. Its σ-field is the subspace Borel σ-field.
3. Ω = P_U^{Z^d} carries the product σ-field (Pi measurable space). The product law is
   Mathlib's Measure.infinitePi over the countable index set Z^d. It is the zero measure
   unless every factor is a probability measure; the theorems assume IsProbabilityMeasure.
4. Quenched law. Characterized by cylinder formulas (Markov property on cylinders) rather
   than constructed. Existence holds by Ionescu-Tulcea (Mathlib has Kernel.traj); uniqueness
   by the π-system of cylinders. Each claim quantifies over every family Q with
   IsQuenchedFamily, so the reading is not vacuous.
5. Measurability of ω ↦ Q_ω(B) is part of IsQuenchedFamily, for each measurable B. It is
   a consequence of the cylinder formula; it is imposed rather than derived.
6. Annealed law P_x(B) is a lintegral in [0, ∞], equal to the integral in the text; no
   integrability issue since Q_ω(B) lies in [0, 1].
7. A_ℓ and the velocity event are measurable (defined by Tendsto of measurable real
   functions of coordinates); I do not state measurability of these sets.
8. Path space ℕ → Z^d with the coordinate σ-field (ℕ_0 indexing, as in the text).
9. Strict ellipticity: μ-almost every row has all entries positive. The text's "almost surely"
   is μ-almost surely per row, and by countability ω(x,e) > 0 for all x, e almost surely.
10. Uniform ellipticity: a constant κ > 0 with min entry at least κ almost surely (the text's
    ν(min ≥ κ) = 1). The corollary's hypothesis is uniform ellipticity, which implies strict
    ellipticity; that implication is the text's proof, not a claim stated here.
11. Velocity event: X_n / n → v coordinatewise (product topology on Fin d → ℝ), equivalent to
    Euclidean convergence. v is deterministic (a fixed vector).
12. Ballistic event: liminf_n X_n · ℓ / n > 0, written as existence of c > 0 (chosen per path,
    inside the event) with c ≤ X_n · ℓ / n eventually. This is equivalent to liminf > 0
    (liminf = +∞ allowed). Mathlib's real liminf is avoided.
13. Unit sphere: Euclidean, {ℓ : Σ ℓ_j² = 1}, as a set of Fin d → ℝ. Dot product is the
    real dot product, cast from integer coordinates.
14. escape ℓ: {X_n · ℓ → +∞}, Tendsto to atTop on ℝ. The same for every nonzero multiple of ℓ.
15. Zero-one (zeroone.tex): the statement is for one fixed direction ℓ at a time. No
    exceptional null set uniform in ℓ.
16. Corollary: the quantifier is one existential over v, covering the velocity, the three
    direction-set equalities, and the closed-hemisphere vanishing. The equalities are of sets of
    unit vectors u with fixed deterministic directions.
17. The uniqueness theorem holds for any ν with a quenched family, so it is stated without the
    ellipticity hypothesis; d ≥ 1 is all that is needed.
18. Not stated: the proof steps of the corollary, the regeneration and first-moment
    estimates, the Thm-level remarks on no drift or reversibility.
-/

end

end ReaderC
