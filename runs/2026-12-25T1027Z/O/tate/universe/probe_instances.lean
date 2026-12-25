import Mathlib
universe u
open CategoryTheory Limits AlgebraicGeometry GrothendieckTopology
noncomputable section
abbrev Et (Y : Scheme.{0}) : Type 1 := ULiftHom.{1} Y.Etale
abbrev J (Y : Scheme.{0}) : GrothendieckTopology (Et Y) :=
  (ULiftHom.equiv.inverse : Et Y ⥤ Y.Etale).inducedTopology Y.smallEtaleTopology
variable (Y : Scheme.{0})
instance : HasLimitsOfSize.{1, 1} AddCommGrpCat.{u + 1} := hasLimitsOfSizeShrink.{1, 1, u + 1, u + 1} _
instance : HasColimitsOfSize.{1, 1} AddCommGrpCat.{u + 1} := hasColimitsOfSizeShrink.{1, 1, u + 1, u + 1} _
instance : PreservesLimitsOfSize.{1, 1} (forget AddCommGrpCat.{u + 1}) := preservesLimitsOfSize_shrink.{1, u + 1, 1, u + 1} _
instance : PreservesFilteredColimitsOfSize.{1, 1} (forget AddCommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_shrink.{1, u + 1, 1, u + 1} _
example (X : Et Y) : PreservesColimitsOfShape ((J Y).Cover X)ᵒᵖ (forget AddCommGrpCat.{u + 1}) := inferInstance
example (X : Et Y) : PreservesColimitsOfShape ((J Y).Cover X)ᵒᵖ (AddCommGrpCat.uliftFunctor.{u + 1, 1}) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
example : (J Y).PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, 1} := inferInstance
