import OAI.Geometry.ConjugatePoints.ThreeManifold
open OAI.ThreeManifold
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
example : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
noncomputable example : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := @NormedSpace.toIsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) _ _ _
