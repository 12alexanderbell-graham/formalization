import Closure.DirectionalDT
import Closure.DirectionalCyl

/-!
# O151, reader C: the cylinder bridge `CylC_DT` discharged (run 2026-12-03T2228Z)

`DirectionalCyl.cylDT_gen` (finite-dimensional marginals of the frozen trajectory measure) proves the named
Prop `DirectionalClosure.CylC_DT`; reader C's readings that rested on it become unconditional.
-/

namespace DirectionalLinkDT

theorem cylC_DT : DirectionalClosure.CylC_DT := fun d μ _ n y =>
  DirectionalCyl.cylDT_gen d μ DirectionalClosure.rowDT DirectionalClosure.measurable_rowDT (fun _ _ => rfl) n y

theorem closure_C_main_uncond : type_of% @ReaderC.directional_implies_velocity :=
  DirectionalClosure.closure_C_main_cyl cylC_DT

theorem closure_C_ballistic_uncond : type_of% @ReaderC.directional_implies_ballistic :=
  DirectionalClosure.closure_C_ballistic_cyl cylC_DT

end DirectionalLinkDT

#print axioms DirectionalLinkDT.cylC_DT
#print axioms DirectionalLinkDT.closure_C_main_uncond
#print axioms DirectionalLinkDT.closure_C_ballistic_uncond
