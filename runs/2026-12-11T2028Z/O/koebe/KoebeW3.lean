import Closure.KoebeIface
import Closure.KoebeW1

/-!
# O100 closure round, writer W3: a holomorphic bijection between open sets of the sphere is a
frozen conformal equivalence

Holomorphic in the frozen charts (`HolAtF`) at every point of an open `U`, and a bijection of `U`
onto an open `V`, gives the frozen `IsConformalEquivalence`: nonzero derivative everywhere
(`deriv_ne_zero_of_injOn`, writer W1) and an inverse that is conformal on `V`.
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

theorem conformalEquivalence_of_holAtF {U V : Set Sphere} {f : Sphere → Sphere}
    (hU : IsOpen U) (hV : IsOpen V) (hf : Set.BijOn f U V) (hhol : ∀ p ∈ U, HolAtF f p) :
    IsConformalEquivalence f U V := by
  sorry

end KoebeClosure
