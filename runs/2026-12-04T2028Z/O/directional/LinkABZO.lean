import Closure.DirectionalZO
import Closure.DirectionalCyl
import Closure.DirectionalReadersAB

/-!
# O151, readers A and B: the zero-one bridges `BridgeA_ZO`, `BridgeB_ZO` proved (run 2026-12-04T2028Z)

The readers' path laws (`DirectionalAB.readerA_law`, `readerB_law`) and the frozen zero-one annealed law
(`DirectionalCyl.cylZO_gen`) are probability measures with the same point-cylinder values, hence equal
(`DirectionalClosure.ext_of_cyl`). Readers A's and B's zero-one readings become unconditional.
-/

namespace DirectionalLinkABZO

open MeasureTheory

theorem bridgeA_ZO : DirectionalClosure.BridgeA_ZO := by
  intro d μ _ B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerA_law d μ
  rw [hAB B hB]
  have : (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) =
      OAI.DirectionalZeroOne.annealed (μ.map DirectionalClosure.rowZO) 0 :=
    DirectionalClosure.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl.cylZO_gen d μ DirectionalClosure.rowZO
        DirectionalClosure.measurable_rowZO (fun _ _ => rfl) n y]
  rw [this]

theorem bridgeB_ZO : DirectionalClosure.BridgeB_ZO := by
  intro d μ _ Ξ _ P _ env X hW B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerB_law hW
  rw [hAB B hB]
  have : P.map (fun ξ n => X n ξ) =
      OAI.DirectionalZeroOne.annealed (μ.map DirectionalClosure.rowZO) 0 :=
    DirectionalClosure.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl.cylZO_gen d μ DirectionalClosure.rowZO
        DirectionalClosure.measurable_rowZO (fun _ _ => rfl) n y]
  rw [this]

theorem closure_A_zeroone_uncond : type_of% @ReaderA.reading_zeroone_main :=
  DirectionalClosure.closure_A_zeroone bridgeA_ZO

theorem closure_B_zeroone_uncond : type_of% @ReaderB.readingZeroOne :=
  DirectionalClosure.closure_B_zeroone bridgeB_ZO

end DirectionalLinkABZO

#print axioms DirectionalLinkABZO.bridgeA_ZO
#print axioms DirectionalLinkABZO.bridgeB_ZO
#print axioms DirectionalLinkABZO.closure_A_zeroone_uncond
#print axioms DirectionalLinkABZO.closure_B_zeroone_uncond
