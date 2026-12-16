import Mathlib
import Readings.CurveC
import ComparatorChallenges.CurvePeriodSubspace

/-! Skeleton: the copy of `CBridge.fieldF_le` against `CurvePeriodSubspace` (which redeclares `curvePeriodField`). -/

namespace TargetO.CurveCBridgeSub

local notation "Fz" => OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField

theorem fieldF_le : ReaderCurveC.fieldF ≤ (Fz).toSubfield := by
  sorry

end TargetO.CurveCBridgeSub
