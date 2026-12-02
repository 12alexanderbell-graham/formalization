import Mathlib

/-!
Blind reading of O89, "Two limit cycles for quintic Lienard systems", from the
excerpt lienard/sources/excerpts.tex. Namespace `ReaderC`.

The system is the classical Lienard system, with a real polynomial F. Solutions
are maps from the real line to the plane.
-/

namespace ReaderC

open Polynomial

/-- The planar vector field of the classical Lienard system
`x' = y - F(x)`, `y' = -x`, at the point `p = (x, y)`. -/
def lienardField (F : ℝ[X]) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - F.eval p.1, -p.1)

/-- A solution of the system: a map `γ : ℝ → ℝ²` whose derivative at each time `t`
is the vector field evaluated at `γ t`. Solutions are defined for all real times,
which periodic solutions must be anyway. -/
def IsSolution (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (lienardField F (γ t)) t

/-- A nonconstant periodic solution: there is a period `T > 0` with `γ (t + T) = γ t`
for all `t`, and `γ` is not constant (some two times have different values). -/
def IsNonconstPeriodic (γ : ℝ → ℝ × ℝ) : Prop :=
  (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, γ (t + T) = γ t) ∧ ∃ s t : ℝ, γ s ≠ γ t

/-- A periodic orbit (of the system `F`): the image of a nonconstant periodic
solution. -/
def IsPeriodicOrbit (F : ℝ[X]) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, IsSolution F γ ∧ IsNonconstPeriodic γ ∧ Γ = Set.range γ

/-- A limit cycle of the system `F`: a periodic orbit `Γ` (image counted once) that
is isolated among periodic orbits. "Isolated" is read as: there is an open set `U`
containing `Γ` such that `Γ` is the only periodic orbit contained in `U`. -/
def IsLimitCycle (F : ℝ[X]) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit F Γ ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
      ∀ Δ : Set (ℝ × ℝ), IsPeriodicOrbit F Δ → Δ ⊆ U → Δ = Γ

/-- Theorem 1.1, sentence 1 (at most two). If `F` has degree at most five, the
system has no three pairwise distinct limit cycles in `ℝ²`. This is equivalent to
"at most two limit cycles" (an infinite family would contain three). -/
theorem reading_lienard_at_most_two :
    ∀ F : ℝ[X], F.natDegree ≤ 5 →
      ¬ ∃ Γ₁ Γ₂ Γ₃ : Set (ℝ × ℝ),
        Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃ ∧
          IsLimitCycle F Γ₁ ∧ IsLimitCycle F Γ₂ ∧ IsLimitCycle F Γ₃ := by
  sorry

/-- Theorem 1.1, sentence 2 (some members have two). There is a polynomial `F` of
degree at most five with two distinct limit cycles. -/
theorem reading_lienard_some_two :
    ∃ F : ℝ[X], F.natDegree ≤ 5 ∧
      ∃ Γ₁ Γ₂ : Set (ℝ × ℝ), Γ₁ ≠ Γ₂ ∧ IsLimitCycle F Γ₁ ∧ IsLimitCycle F Γ₂ := by
  sorry

/-- Theorem 1.1, sentence 3 (the exact maximum is two). The conjunction of the
bound and of its attainment. -/
theorem reading_lienard_exact_max_two :
    (∀ F : ℝ[X], F.natDegree ≤ 5 →
      ¬ ∃ Γ₁ Γ₂ Γ₃ : Set (ℝ × ℝ),
        Γ₁ ≠ Γ₂ ∧ Γ₁ ≠ Γ₃ ∧ Γ₂ ≠ Γ₃ ∧
          IsLimitCycle F Γ₁ ∧ IsLimitCycle F Γ₂ ∧ IsLimitCycle F Γ₃) ∧
    (∃ F : ℝ[X], F.natDegree ≤ 5 ∧
      ∃ Γ₁ Γ₂ : Set (ℝ × ℝ), Γ₁ ≠ Γ₂ ∧ IsLimitCycle F Γ₁ ∧ IsLimitCycle F Γ₂) := by
  sorry

end ReaderC

/-
Ambiguities and choices (lienard):

1. Degree convention. "Here the degree is that of the primitive F." I read `F`
   itself as the polynomial in the system (the primitive of the damping `F'`,
   per the scalar equation `x'' + F'(x) x' + x = 0`). The degree is
   `Polynomial.natDegree F`, so the zero polynomial has degree 0. The constant
   term of `F` counts in the system and is not removed. Degree at most five is
   `F.natDegree ≤ 5`.

2. Polynomial. `ℝ[X]` with `Polynomial.eval`. Coefficients are real, as in the
   text.

3. Solutions. A solution is a map `γ : ℝ → ℝ × ℝ` with `HasDerivAt` equal to the
   vector field at every time. Solutions are required to be defined on all of
   `ℝ`. The text does not say; this is harmless for periodic orbits, which
   are global by definition. The vector field is `(y - F(x), -x)`.

4. Nonconstant periodic. A period is a real `T > 0` with `γ (t + T) = γ t` for all
   `t`. Nonconstant means there are `s, t` with `γ s ≠ γ t`. This matches
   "nonconstant periodic solution".

5. Periodic orbit and image. A periodic orbit is `Set.range γ` for a nonconstant
   periodic solution `γ`. Different solutions with the same image give the same
   orbit (images are counted as sets, once each).

6. Limit cycle. A limit cycle is a periodic orbit `Γ` with an open `U` such that
   `Γ ⊆ U`, and every periodic orbit `Δ` with `Δ ⊆ U` equals `Γ`. This is the
   reading "isolated among periodic orbits" I chose: `Γ` is the only periodic
   orbit contained in some open neighbourhood. The other reading, "no other
   periodic orbit meets U", is not used. Under the chosen reading, a periodic
   orbit that merely meets a neighbourhood of `Γ` is not excluded. The text
   does not fix this, and the chosen reading is stated as such.

7. Centers. The text says periodic orbits of a center are not limit cycles. This
   follows from the isolation clause (a center's periodic orbits accumulate),
   and is not added as a separate hypothesis.

8. "At most two" and junk values. The count is written as "no three pairwise
   distinct limit cycles", not as `Set.ncard` or `Nat.card`, because those are 0
   on infinite sets, which would be junk. "No three distinct" is equivalent to
   "at most two" including infinite families.

9. Theorem 1.1 sentences. Sentence 1 is "at most two limit cycles in ℝ²" for
   `deg F ≤ 5`. Sentence 2 is "some members of this class have two" (existence
   of `F` with two distinct limit cycles, `deg F ≤ 5`). Sentence 3 is "the exact
   maximum is two", which I read as the conjunction of 1 and 2.

10. Universe. Everything is in `ℝ` and `ℝ × ℝ`; no universe issues.
-/
