import Closure.DirectionalZO
import Closure.DirectionalCyl

/-!
# O151, reader C: the cylinder bridge `CylC_ZO` discharged (run 2026-12-03T2228Z)

`DirectionalCyl.cylZO_gen` (finite-dimensional marginals of the frozen trajectory measure) proves the named
Prop `DirectionalClosure.CylC_ZO`; reader C's readings that rested on it become unconditional.
-/

namespace DirectionalLinkZO

theorem cylC_ZO : DirectionalClosure.CylC_ZO := fun d μ _ n y =>
  DirectionalCyl.cylZO_gen d μ DirectionalClosure.rowZO DirectionalClosure.measurable_rowZO (fun _ _ => rfl) n y

theorem closure_C_zeroone_uncond : type_of% @ReaderC.zeroOne_main :=
  DirectionalClosure.closure_C_zeroone_cyl cylC_ZO

end DirectionalLinkZO

#print axioms DirectionalLinkZO.cylC_ZO
#print axioms DirectionalLinkZO.closure_C_zeroone_uncond
