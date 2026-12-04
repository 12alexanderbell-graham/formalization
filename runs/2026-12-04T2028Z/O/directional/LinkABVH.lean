import Closure.DirectionalVH
import Closure.DirectionalCyl2
import Closure.DirectionalReadersAB

/-!
# O151, readers A and B: the corollary bridges `BridgeA_VH`, `BridgeB_VH` proved (run 2026-12-04T2028Z)

Against the `VelocityHemisphere` challenge (`closure/Closure2.lean`, namespace `DirectionalClosure2`): the
readers' path laws (`DirectionalAB.readerA_law`, `readerB_law`) and the frozen annealed law
(`DirectionalCyl2.cylDT_gen`) have the same point-cylinder values, hence are equal. Readers A's and B's
positive-transience corollary readings become unconditional.
-/

namespace DirectionalLinkABVH

open MeasureTheory

theorem bridgeA_VH : DirectionalClosure2.BridgeA_VH := by
  intro d μ _ B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerA_law d μ
  rw [hAB B hB]
  have : (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) =
      OAI.DirectionalTransience.annealedLaw (μ.map DirectionalClosure2.rowDT) :=
    DirectionalClosure2.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl2.cylDT_gen d μ DirectionalClosure2.rowDT
        DirectionalClosure2.measurable_rowDT (fun _ _ => rfl) n y]
  rw [this]

theorem bridgeB_VH : DirectionalClosure2.BridgeB_VH := by
  intro d μ _ Ξ _ P _ env X hW B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerB_law hW
  rw [hAB B hB]
  have : P.map (fun ξ n => X n ξ) =
      OAI.DirectionalTransience.annealedLaw (μ.map DirectionalClosure2.rowDT) :=
    DirectionalClosure2.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl2.cylDT_gen d μ DirectionalClosure2.rowDT
        DirectionalClosure2.measurable_rowDT (fun _ _ => rfl) n y]
  rw [this]

theorem closure_A_corollary_uncond : type_of% @ReaderA.reading_ballisticity_corollary :=
  DirectionalClosure2.closure_A_corollary bridgeA_VH

theorem closure_B_corollary_uncond : type_of% @ReaderB.readingPositiveTransience :=
  DirectionalClosure2.closure_B_corollary bridgeB_VH

end DirectionalLinkABVH

#print axioms DirectionalLinkABVH.bridgeA_VH
#print axioms DirectionalLinkABVH.bridgeB_VH
#print axioms DirectionalLinkABVH.closure_A_corollary_uncond
#print axioms DirectionalLinkABVH.closure_B_corollary_uncond
