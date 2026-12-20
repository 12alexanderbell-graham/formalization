import ComparatorChallenges.ShaAV
set_option pp.proofs false
#synth TopologicalSpace (Field.absoluteGaloisGroup ℚ)
set_option pp.explicit true in
#check (inferInstance : TopologicalSpace (Field.absoluteGaloisGroup ℚ))
#print Field.absoluteGaloisGroup
#print SAV.AbVar.galoisRepresentation
#print TopRep
#print TopRep.of
#print continuousCohomology
#print ContinuousCohomology.map
#print Field.absoluteGaloisGroup.mapOfAlgebra
example : (inferInstance : TopologicalSpace (Field.absoluteGaloisGroup ℚ)) = krullTopology ℚ (AlgebraicClosure ℚ) := rfl
