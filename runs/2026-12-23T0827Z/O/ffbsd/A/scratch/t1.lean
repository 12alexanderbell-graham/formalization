import Mathlib

open CategoryTheory AlgebraicGeometry

universe u

variable (K : Type u) [Field K]

#check (inferInstance : Field (SeparableClosure K))
#check (inferInstance : TopologicalSpace (SeparableClosure K ≃ₐ[K] SeparableClosure K))
#check @Valuation.valuationSubring
#check @IsLocalRing.ResidueField
example (v : Valuation K (WithZero (Multiplicative ℤ))) : IsLocalRing v.valuationSubring := inferInstance
example (v : Valuation K (WithZero (Multiplicative ℤ))) : Field v.Completion := inferInstance
example (v : Valuation K (WithZero (Multiplicative ℤ))) : Valued v.Completion (WithZero (Multiplicative ℤ)) := inferInstance
#check @UniformSpace.Completion.coeRingHom
#check @WithVal.equiv
#check @AlgebraicGeometry.Scheme.ΓSpecIso
#check @AlgebraicGeometry.Scheme.Hom.appLE
#check @AlgebraicGeometry.Scheme.germToFunctionField
#check @AlgebraicGeometry.Scheme.ord
#check @MonObj.comp_one
#check @MonObj.comp_mul
#check @AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral
#check @Scheme.homOfLE
#check @Scheme.homOfLE_ι
#check @DualNumber
#check @TrivSqZeroExt.fstHom
#check @Scheme.fromSpecResidueField
#check @Scheme.fromSpecStalk
#check @Scheme.functionField
#check @AddCommGroup.torsion
#check @Polynomial.reverse
#check @LinearMap.charpoly
#check @meromorphicOrderAt
#check @WithZero.log
#check @Multiplicative.toAdd
#check @PadicInt
#check (inferInstance : Algebra ℤ_[3] ℚ_[3])
example (p : ℕ) [Fact p.Prime] : Algebra ℤ_[p] ℚ_[p] := inferInstance
#check @IsLocalRing.closedPoint
#check @AlgebraicGeometry.Smooth
#check @CategoryTheory.IsPullback
#check @Order.coheight
#check @CommRingCat.ofHom_comp
#check @Spec.map_comp
