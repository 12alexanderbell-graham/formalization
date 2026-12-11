import ComparatorChallenges.KoebeCircleDomains
import Readings.Koebe

/-!
# O100 closure round (run 2026-12-11T2028Z, auditor): shared definitions

Two intermediate notions used by every bridge of this round. Nothing here is a claim.

* `HolAtF f p`: `f` is continuous at `p` and its local expression in the frozen charts,
  `z ↦ chart (f p) (f (chartSymm p z))`, is complex differentiable at `chart p p`.
  (The frozen `IsConformalAt` is this plus a nonzero derivative.)
* `DiskForm D`: `D` is one of the three explicit closed round disks of the sphere: a closed
  Euclidean disk, the complement of an open Euclidean disk together with `∞`, or a closed
  half-plane together with `∞` (positive radius, nonzero normal).
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

noncomputable section

/-- Holomorphic at `p` in the frozen charts (continuity plus complex differentiability of the
local expression). -/
def HolAtF (f : Sphere → Sphere) (p : Sphere) : Prop :=
  ContinuousAt f p ∧ DifferentiableAt ℂ (fun z ↦ chart (f p) (f (chartSymm p z))) (chart p p)

/-- The three explicit forms of a closed round disk of the sphere. -/
def DiskForm (D : Set Sphere) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = ((↑) : ℂ → Sphere) '' Metric.closedBall c r) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = insert ∞ (((↑) : ℂ → Sphere) '' {z | r ≤ dist z c})) ∨
  (∃ u : ℂ, ∃ s : ℝ, u ≠ 0 ∧
    D = insert ∞ (((↑) : ℂ → Sphere) '' {z | s ≤ (starRingEnd ℂ u * z).re}))

end

end KoebeClosure
