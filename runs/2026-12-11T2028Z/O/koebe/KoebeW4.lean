import Closure.KoebeIface

/-!
# O100 closure round, writer W4: the readers' holomorphy and conformality against the frozen charts
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

theorem readerA_hol_of_conf {f : Sphere → Sphere} {p : Sphere} (h : IsConformalAt f p) :
    ReaderA.HolomorphicAt f p := by
  sorry

theorem holAtF_of_readerA {f : Sphere → Sphere} {p : Sphere} (h : ReaderA.HolomorphicAt f p) :
    HolAtF f p := by
  sorry

theorem readerB_hol_of_conf {f : Sphere → Sphere} {U : Set Sphere} {p : Sphere} (hU : IsOpen U)
    (hp : p ∈ U) (h : IsConformalAt f p) : ReaderB.HolAt f U p := by
  sorry

theorem holAtF_of_readerB {f : Sphere → Sphere} {U : Set Sphere} {p : Sphere}
    (h : ReaderB.HolAt f U p) : HolAtF f p := by
  sorry

theorem readerC_conf_of_conf {f : Sphere → Sphere} {p : Sphere} (h : IsConformalAt f p) :
    ReaderC.IsConformalAt f p := by
  sorry

theorem conf_of_readerC_conf {f : Sphere → Sphere} {p : Sphere} (h : ReaderC.IsConformalAt f p) :
    IsConformalAt f p := by
  sorry

end KoebeClosure
