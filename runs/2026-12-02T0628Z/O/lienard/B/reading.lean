import Mathlib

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
