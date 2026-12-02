import Closure.Lattice
import ComparatorChallenges.PlanarPacking

/-!
# `lattice` (O111): packing closures of `Closure.Lattice` instantiated with the frozen
`OAI.sharp_fourier_certificate` (this module imports only the `PlanarPacking` challenge).
`ReaderB.readingRescaledWitness` needs no frozen statement (`LatticeClosure.closure_B_RescaledWitness`).
`ReaderA.reading_packing_abstract_isLeast` stays open: only its membership half and its reduction to the
Cohn–Elkies inequality are instantiated here.
-/

namespace LatticeInstPacking

theorem inst_A_sharp_fourier_certificate : type_of% @ReaderA.reading_sharp_fourier_certificate :=
  LatticeClosure.closure_A_sharp_fourier_certificate OAI.sharp_fourier_certificate

theorem inst_A_packing_abstract : type_of% @ReaderA.reading_packing_abstract :=
  LatticeClosure.closure_A_packing_abstract OAI.sharp_fourier_certificate

theorem inst_A_rescaled_witness_from_f : type_of% @ReaderA.reading_rescaled_witness_from_f :=
  LatticeClosure.closure_A_rescaled_witness_from_f OAI.sharp_fourier_certificate

theorem inst_A_rescaled_witness : type_of% @ReaderA.reading_rescaled_witness :=
  LatticeClosure.closure_A_rescaled_witness OAI.sharp_fourier_certificate

theorem inst_B_SharpCertificate : type_of% @ReaderB.readingSharpCertificate :=
  LatticeClosure.closure_B_SharpCertificate OAI.sharp_fourier_certificate

theorem inst_B_PackingAbstract : type_of% @ReaderB.readingPackingAbstract :=
  LatticeClosure.closure_B_PackingAbstract OAI.sharp_fourier_certificate

theorem inst_B_WitnessExists : type_of% @ReaderB.readingWitnessExists :=
  LatticeClosure.closure_B_WitnessExists OAI.sharp_fourier_certificate

theorem inst_C_sharp_fourier_certificate : type_of% @ReaderC.reading_sharp_fourier_certificate :=
  LatticeClosure.closure_C_sharp_fourier_certificate OAI.sharp_fourier_certificate

theorem inst_C_two_point_bound_attains : type_of% @ReaderC.reading_two_point_bound_attains :=
  LatticeClosure.closure_C_two_point_bound_attains OAI.sharp_fourier_certificate

theorem inst_C_rescaled_witness : type_of% @ReaderC.reading_rescaled_witness :=
  LatticeClosure.closure_C_rescaled_witness OAI.sharp_fourier_certificate

/-- Membership half of `ReaderA.reading_packing_abstract_isLeast` (the reading itself is open). -/
theorem inst_A_packing_abstract_isLeast_mem :
    type_of% (LatticeClosure.partial_A_packing_abstract_isLeast_mem OAI.sharp_fourier_certificate) :=
  LatticeClosure.partial_A_packing_abstract_isLeast_mem OAI.sharp_fourier_certificate

/-- `ReaderA.reading_packing_abstract_isLeast` from the missing Cohn–Elkies inequality `hCE`. -/
theorem inst_A_packing_abstract_isLeast_reduction :
    type_of% (LatticeClosure.reduction_A_packing_abstract_isLeast OAI.sharp_fourier_certificate) :=
  LatticeClosure.reduction_A_packing_abstract_isLeast OAI.sharp_fourier_certificate

end LatticeInstPacking

#print axioms LatticeInstPacking.inst_A_sharp_fourier_certificate
#print axioms LatticeInstPacking.inst_A_packing_abstract
#print axioms LatticeInstPacking.inst_A_rescaled_witness_from_f
#print axioms LatticeInstPacking.inst_A_rescaled_witness
#print axioms LatticeInstPacking.inst_B_SharpCertificate
#print axioms LatticeInstPacking.inst_B_PackingAbstract
#print axioms LatticeInstPacking.inst_B_WitnessExists
#print axioms LatticeInstPacking.inst_C_sharp_fourier_certificate
#print axioms LatticeInstPacking.inst_C_two_point_bound_attains
#print axioms LatticeInstPacking.inst_C_rescaled_witness
#print axioms LatticeInstPacking.inst_A_packing_abstract_isLeast_mem
#print axioms LatticeInstPacking.inst_A_packing_abstract_isLeast_reduction
