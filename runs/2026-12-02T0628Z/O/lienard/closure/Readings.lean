import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of lienard, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/lienard/A/reading.lean

/-!
# Blind reading A of O89: two limit cycles for quintic Liénard systems

Reading of the introduction of "Two limit cycles for quintic Liénard systems": the classical
Liénard system `x' = y - F(x)`, `y' = -x` for a real polynomial `F`, its solutions, its
nonconstant periodic solutions and their images (periodic orbits), limit cycles (images
counted once, isolated among periodic orbits), the degree convention, and the three sentences
of the main theorem `thm:main`.
-/

namespace ReaderA

open Polynomial

/-- The vector field of the classical Liénard system `x' = y - F(x)`, `y' = -x`
at the point `z = (x, y) ∈ ℝ²`. -/
def lienardField (F : ℝ[X]) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 - F.eval z.1, -z.1)

/-- A (global) solution of the system: a curve `γ : ℝ → ℝ²` which is differentiable at every
time with `γ'(s) = (y(s) - F(x(s)), -x(s))`. -/
def IsSolution (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s : ℝ, HasDerivAt γ (lienardField F (γ s)) s

/-- A nonconstant periodic solution: a solution with some period `T > 0` which is not
constant. -/
def IsNonconstPeriodicSolution (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsSolution F γ ∧ (∃ T : ℝ, 0 < T ∧ ∀ s, γ (s + T) = γ s) ∧ ¬ ∃ c : ℝ × ℝ, ∀ s, γ s = c

/-- The periodic orbits: images of nonconstant periodic solutions. As a set of subsets of
`ℝ²`, two solutions with the same image give the same orbit (counted once). -/
def periodicOrbits (F : ℝ[X]) : Set (Set (ℝ × ℝ)) :=
  {O | ∃ γ : ℝ → ℝ × ℝ, IsNonconstPeriodicSolution F γ ∧ O = Set.range γ}

/-- A limit cycle: the image of a nonconstant periodic solution that is isolated among periodic
orbits, i.e. it has an open neighbourhood `U` in `ℝ²` containing no other periodic orbit
(every periodic orbit contained in `U` is the given one). -/
def IsLimitCycle (F : ℝ[X]) (O : Set (ℝ × ℝ)) : Prop :=
  O ∈ periodicOrbits F ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ O ⊆ U ∧ ∀ O' ∈ periodicOrbits F, O' ⊆ U → O' = O

/-- The set of limit cycles of the system (each image counted once). -/
def limitCycles (F : ℝ[X]) : Set (Set (ℝ × ℝ)) :=
  {O | IsLimitCycle F O}

/-- Theorem 1.1, first sentence: if `deg F ≤ 5` (degree of the primitive `F` itself), the
system has at most two limit cycles in `ℝ²`. `Set.encard` is `⊤` for infinite sets, so this
also asserts finiteness. -/
theorem reading_thm_main_at_most_two (F : ℝ[X]) (hF : F.degree ≤ 5) :
    (limitCycles F).encard ≤ 2 := sorry

/-- Theorem 1.1, second sentence: some members of this class have two limit cycles. -/
theorem reading_thm_main_some_have_two :
    ∃ F : ℝ[X], F.degree ≤ 5 ∧ (limitCycles F).encard = 2 := sorry

/-- Theorem 1.1, third sentence: the exact maximum of the number of limit cycles over the
class `deg F ≤ 5` is two (two is the greatest attained value). -/
theorem reading_thm_main_exact_max :
    IsGreatest {n : ℕ∞ | ∃ F : ℝ[X], F.degree ≤ 5 ∧ (limitCycles F).encard = n} 2 := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Polynomial `F`. `F : ℝ[X]` (Mathlib `Polynomial ℝ`), evaluated by `F.eval`. The phase space
   `ℝ²` is `ℝ × ℝ` with the product topology (the same topology as Euclidean `ℝ²`).

2. Degree convention. "Here the degree is that of the primitive F": the bound is on the
   degree of `F` itself (not of the damping `F'`). Formalized as `F.degree ≤ 5` with
   `Polynomial.degree : WithBot ℕ`, so the zero polynomial (degree `⊥`) is included, as
   "degree at most five" in the abstract suggests; this avoids the `natDegree 0 = 0`
   convention question (although `natDegree ≤ 5` would give the same class).

3. Solutions. A solution is a curve `γ : ℝ → ℝ²` defined for all times, with
   `HasDerivAt γ (y - F(x), -x) s` at every `s` (genuine derivative; no `deriv` junk).
   Local solutions on intervals are not modelled; this loses nothing for periodic solutions,
   since a periodic solution on an interval longer than a period extends to all of `ℝ`.

4. Nonconstant periodic solution. A solution with some period `T > 0` (`γ (s + T) = γ s` for
   all `s`) that is not constant. The minimal period is not needed. Equilibria (constant
   solutions) are excluded from "periodic orbits" since the text speaks of images of
   nonconstant periodic solutions. Including equilibria would not change which orbits are
   isolated in the sense of item 5: an equilibrium does not lie on a periodic orbit, so a
   small enough neighbourhood of the (compact) orbit excludes it, and isolation only asks
   for some neighbourhood.

5. "Isolated among periodic orbits". Chosen meaning: there is an open set `U ⊆ ℝ²` containing
   the orbit `O` such that every periodic orbit `O'` with `O' ⊆ U` equals `O` (the classical
   "has a neighbourhood containing no other periodic orbit"). Alternatives: (a) no other
   periodic orbit meets `U`; (b) isolation in the Hausdorff metric on compact subsets of `ℝ²`.
   For planar flows with nested closed orbits these agree in all relevant cases; the chosen
   one makes the periodic orbits of a center non-isolated (every neighbourhood of a center
   orbit contains nearby center orbits), matching "The periodic orbits of a center are not
   limit cycles under this convention".

6. Counting. "We count each such image once, irrespective of its multiplicity, stability, or
   hyperbolicity": limit cycles are elements of a `Set (Set (ℝ × ℝ))` of images, so
   time-shifts and reparametrisations with the same image are one limit cycle, and no
   multiplicity enters. "At most two" is `Set.encard ≤ 2` (`encard` is in `ℕ∞` and equals
   `⊤` for infinite sets, so no `ncard`-of-infinite-set junk); "have two" is `encard = 2`.

7. "Thus its exact maximum is two" is stated via `IsGreatest` on the set of attained values
   of `encard` over the class, avoiding `sSup`/`iSup` (which would be junk if the set were
   unbounded). It follows from the two previous sentences; it is stated separately because
   the brief asks for every sentence.

8. Not formalized: the abstract's attribution (Lins Neto, de Melo, Pugh conjecture) and the
   equivalent scalar equation `x'' + F'(x) x' + x = 0` (an explanatory remark, not part of
   the theorem).
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/lienard/B/reading.lean

/-! Blind reading B of O89, "Two limit cycles for quintic Lienard systems". -/

namespace ReaderB

open Polynomial

/-- `γ = (x, y) : ℝ → ℝ × ℝ` is a solution of `x' = y - F(x), y' = -x` on all of `ℝ`
(differentiable at every time with the equations holding everywhere). -/
def IsSolution (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt (fun s => (γ s).1) ((γ t).2 - F.eval (γ t).1) t ∧
       HasDerivAt (fun s => (γ s).2) (-(γ t).1) t

/-- Periodic with some period `T > 0`. -/
def IsPeriodic (γ : ℝ → ℝ × ℝ) : Prop := ∃ T : ℝ, 0 < T ∧ ∀ t, γ (t + T) = γ t

/-- Nonconstant. -/
def NonConstant (γ : ℝ → ℝ × ℝ) : Prop := ∃ s t, γ s ≠ γ t

/-- A nonconstant periodic solution. -/
def IsNPS (F : ℝ[X]) (γ : ℝ → ℝ × ℝ) : Prop := IsSolution F γ ∧ IsPeriodic γ ∧ NonConstant γ

/-- Periodic orbits: images of nonconstant periodic solutions, each image as one set. -/
def PeriodicOrbits (F : ℝ[X]) : Set (Set (ℝ × ℝ)) := {S | ∃ γ, IsNPS F γ ∧ Set.range γ = S}

/-- `S` is isolated among periodic orbits: there is `ε > 0` such that every other periodic orbit `S'`
is at Hausdorff distance at least `ε` from `S` (Hausdorff extended distance, `ℝ × ℝ` with sup metric). -/
def IsolatedAmong (P : Set (Set (ℝ × ℝ))) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ S' ∈ P, S' ≠ S → ENNReal.ofReal ε ≤ Metric.hausdorffEDist S S'

/-- Limit cycles: periodic orbits (as image sets, counted once) isolated among periodic orbits. -/
def LimitCycles (F : ℝ[X]) : Set (Set (ℝ × ℝ)) :=
  {S | S ∈ PeriodicOrbits F ∧ IsolatedAmong (PeriodicOrbits F) S}

/-- Theorem 1.1, sentence 1: `deg F ≤ 5` gives at most two limit cycles (`encard` is `⊤` if infinite,
so `≤ 2` excludes infinite sets). Degree is that of `F` itself (the primitive). -/
theorem readingAtMostTwo (F : ℝ[X]) (hF : F.degree ≤ 5) : (LimitCycles F).encard ≤ 2 := sorry

/-- Theorem 1.1, sentence 2: some member of the class has two limit cycles. -/
theorem readingSomeHaveTwo : ∃ F : ℝ[X], F.degree ≤ 5 ∧ (LimitCycles F).encard = 2 := sorry

/-- Theorem 1.1, sentence 3: the exact maximum over the class is two. -/
theorem readingExactMax :
    IsGreatest {n : ℕ∞ | ∃ F : ℝ[X], F.degree ≤ 5 ∧ (LimitCycles F).encard = n} 2 := sorry

/-!
Ambiguities and choices.
* System: `ẋ = y - F(x)`, `ẏ = -x`, `F` a real polynomial (`ℝ[X]`), evaluated by `Polynomial.eval`.
* Solutions: defined on all of `ℝ` with `HasDerivAt` at every time (no `deriv`, so no junk values).
  Periodic solutions of this polynomial system are automatically global, and a maximal solution that
  is periodic is global, so no loss; but a partially defined periodic solution is not considered.
* Periodic: some `T > 0` with `γ (t + T) = γ t` for all `t` (not necessarily minimal).  Nonconstant:
  two times with different values.
* Image: `Set.range γ ⊆ ℝ × ℝ`; orbits are counted as sets, so reparametrizations and different
  periods give the same orbit, counted once.
* "Isolated among periodic orbits": the text does not fix a topology on the space of orbits.  My
  reading: Hausdorff distance (via `Metric.hausdorffEDist`, an extended distance, so no `⊤`/junk issue
  in reals; orbits are compact and nonempty) from `S` to every distinct periodic orbit is bounded below
  by some `ε > 0`.  The usual alternative (a neighbourhood of `S` containing no other periodic orbit)
  agrees for planar closed orbits via the Poincare map.  Under it a center's orbits are not isolated
  (nearby orbits at distance → 0), matching the text's remark.  `ℝ × ℝ` carries the sup metric, which
  is topologically (and uniformly) equivalent to the Euclidean one, so isolation is unaffected.
* Multiplicity, stability, hyperbolicity: irrelevant, as the text says; not mentioned in the definition.
* Degree: `F.degree ≤ 5` in `WithBot ℕ`, so the zero polynomial (degree `⊥`) is included, as is
  any `F` of degree ≤ 5.  The convention is the degree of `F`, not of `F'`; equivalently `F'` has
  degree ≤ 4 (restoring term `x` aside).  The scalar equation `x'' + F'(x)x' + x = 0` is not formalized
  (stated as a remark, an equivalent form, not a claim).
* Theorem 1.1 has three sentences: at most two, some have two, exact maximum two.  Third is an
  `IsGreatest` over `ℕ∞` of attained counts, so it needs both the bound and attainment; it is the
  conjunction of the first two logically, stated separately anyway.
* "at most two ... in ℝ²": orbits are subsets of `ℝ × ℝ`.  `Set.encard : ℕ∞` with `= ⊤` when
  infinite, so no `Nat.card` junk.  No `sSup` used.  Abstract's "geometrically distinct isolated
  periodic orbits" is rendered by the same `LimitCycles` set.  The Lins Neto–de Melo–Pugh conjecture
  itself is not formalized.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0628Z/O/lienard/C/reading.lean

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
