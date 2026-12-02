import Mathlib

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
