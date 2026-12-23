import Mathlib
open CategoryTheory AlgebraicGeometry
universe u
variable {K : Type u} [Field K] (X : Over (Spec (.of K))) [IsProper X.hom] [GeometricallyIntegral X.hom]
example : IsIntegral X.left := inferInstance
example : IsLocallyNoetherian X.left := inferInstance
example [IsIntegral X.left] : Field X.left.functionField := inferInstance
#check @Scheme.ord_one
#check @GrpObj.inv
#check @Finset.inf'
#check @limUnder
#check @Matrix.det
