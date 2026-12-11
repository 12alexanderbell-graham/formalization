import Closure.KoebeIface

/-!
# O100 closure round, writer W2: round disks, Möbius maps and circle domains

The frozen round closed disk (an image of the closed unit disk under the action of `GL (Fin 2) ℂ`)
is exactly one of the three explicit forms `DiskForm`; the readers' disks are the same forms; the
readers' explicit Möbius maps are the frozen action; the circle domains agree.
-/

namespace KoebeClosure

open OAI.CircleDomainRigidity
open scoped OnePoint

theorem isRoundClosedDisk_iff (D : Set Sphere) : IsRoundClosedDisk D ↔ DiskForm D := by
  sorry

theorem readerA_disk_iff (D : Set Sphere) : ReaderA.IsClosedRoundDisk D ↔ DiskForm D := by
  sorry

theorem readerB_disk_iff (D : Set Sphere) : ReaderB.IsClosedRoundDisk D ↔ DiskForm D := by
  sorry

theorem readerC_disk_iff (D : Set Sphere) : ReaderC.IsClosedRoundDisk D ↔ DiskForm D := by
  sorry

theorem readerA_isMobius_iff (M : Sphere → Sphere) :
    ReaderA.IsMobius M ↔ ∃ g : Mobius, ∀ p, M p = g • p := by
  sorry

theorem readerC_isMobius_iff (M : Sphere → Sphere) :
    ReaderC.IsMobius M ↔ ∃ g : Mobius, ∀ p, M p = g • p := by
  sorry

theorem readerA_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderA.IsCircleDomain U := by
  sorry

theorem readerB_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderB.IsCircleDomain U := by
  sorry

theorem readerC_circle_iff (U : Set Sphere) : IsCircleDomain U ↔ ReaderC.IsCircleDomain U := by
  sorry

end KoebeClosure
