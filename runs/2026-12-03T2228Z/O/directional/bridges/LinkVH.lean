import Closure.DirectionalVH
import Closure.DirectionalCyl2

/-!
# O151, reader C: the cylinder bridge `CylC_VH` discharged (run 2026-12-03T2228Z)

`DirectionalCyl2.cylDT_gen` (finite-dimensional marginals of the frozen trajectory measure) proves the named
Prop `DirectionalClosure2.CylC_VH`; reader C's corollary reading becomes unconditional.
-/

namespace DirectionalLinkVH

theorem cylC_VH : DirectionalClosure2.CylC_VH := fun d μ _ n y =>
  DirectionalCyl2.cylDT_gen d μ DirectionalClosure2.rowDT DirectionalClosure2.measurable_rowDT
    (fun _ _ => rfl) n y

theorem closure_C_corollary_uncond : type_of% @ReaderC.positive_transience :=
  DirectionalClosure2.closure_C_corollary_cyl cylC_VH

end DirectionalLinkVH

#print axioms DirectionalLinkVH.cylC_VH
#print axioms DirectionalLinkVH.closure_C_corollary_uncond
