import Closure.Lattice
import ComparatorChallenges.TriangularEnergy

/-!
# `lattice` (O111): energy closures of `Closure.Lattice` instantiated with the frozen
`OAI.AtomicTriangular.universal_energy_minimum` (this module imports only the `TriangularEnergy` challenge).
Reader-only theorems needing no frozen statement (`closure_B_TriAdensityOne`, `closure_C_lattice_density_one`)
live in `Closure.Lattice` itself.
-/

namespace LatticeInstEnergy

theorem inst_A_universal_energy_minimum : type_of% @ReaderA.reading_universal_energy_minimum :=
  LatticeClosure.closure_A_universal_energy_minimum OAI.AtomicTriangular.universal_energy_minimum

theorem inst_A_lattice_energy : type_of% @ReaderA.reading_lattice_energy :=
  LatticeClosure.closure_A_lattice_energy OAI.AtomicTriangular.universal_energy_minimum

theorem inst_A_atomic_abstract : type_of% @ReaderA.reading_atomic_abstract :=
  LatticeClosure.closure_A_atomic_abstract OAI.AtomicTriangular.universal_energy_minimum

theorem inst_B_UniversalInequality : type_of% @ReaderB.readingUniversalInequality :=
  LatticeClosure.closure_B_UniversalInequality OAI.AtomicTriangular.universal_energy_minimum

theorem inst_B_UniversalEquality : type_of% @ReaderB.readingUniversalEquality :=
  LatticeClosure.closure_B_UniversalEquality OAI.AtomicTriangular.universal_energy_minimum

theorem inst_B_Abstract : type_of% @ReaderB.readingAbstract :=
  LatticeClosure.closure_B_Abstract OAI.AtomicTriangular.universal_energy_minimum

theorem inst_C_universal_minimum : type_of% @ReaderC.reading_universal_minimum :=
  LatticeClosure.closure_C_universal_minimum OAI.AtomicTriangular.universal_energy_minimum

theorem inst_C_universal_lattice_energy : type_of% @ReaderC.reading_universal_lattice_energy :=
  LatticeClosure.closure_C_universal_lattice_energy OAI.AtomicTriangular.universal_energy_minimum

theorem inst_C_atomic_abstract : type_of% @ReaderC.reading_atomic_abstract :=
  LatticeClosure.closure_C_atomic_abstract OAI.AtomicTriangular.universal_energy_minimum

end LatticeInstEnergy

#print axioms LatticeInstEnergy.inst_A_universal_energy_minimum
#print axioms LatticeInstEnergy.inst_A_lattice_energy
#print axioms LatticeInstEnergy.inst_A_atomic_abstract
#print axioms LatticeInstEnergy.inst_B_UniversalInequality
#print axioms LatticeInstEnergy.inst_B_UniversalEquality
#print axioms LatticeInstEnergy.inst_B_Abstract
#print axioms LatticeInstEnergy.inst_C_universal_minimum
#print axioms LatticeInstEnergy.inst_C_universal_lattice_energy
#print axioms LatticeInstEnergy.inst_C_atomic_abstract
