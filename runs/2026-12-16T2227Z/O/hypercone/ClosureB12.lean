import Mathlib
import Readings.hypercone
import ComparatorChallenges.HyperbolicCones
import Closure.Hypercone
import Closure.HyperconeDiv

/-! # Target O, O123 (`HyperbolicCones`): reader B's `reading_cor12_exists_homogeneous`, unconditionally
(run 2026-12-16T2227Z).

`Closure.Hypercone` (run 2026-12-03T0028Z) proved it modulo `DetXDivides` (`∃ q, pPoly = detX * q`);
`Closure.HyperconeDiv` proves that divisibility (Φ's determinant is `a² det Q (…)`, and Jacobi's identity for the
adjugate of the generic symmetric 4×4 matrix makes the bracket a multiple of `det X`). The other readings that
needed `DetXDivides` also need `SameCone`, which stays open. -/

namespace TargetO.HyperconeB12

theorem detXDivides : HyperbolicClosure.DetXDivides := TargetO.HyperconeDiv.detX_dvd

theorem closure_B_cor12_exists_homogeneous : type_of% @ReaderB.reading_cor12_exists_homogeneous :=
  HyperbolicClosure.closure_B_cor12_exists_homogeneous_of detXDivides

end TargetO.HyperconeB12

#print axioms TargetO.HyperconeB12.closure_B_cor12_exists_homogeneous
