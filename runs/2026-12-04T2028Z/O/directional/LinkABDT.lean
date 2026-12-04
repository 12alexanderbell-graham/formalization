import Closure.DirectionalDT
import Closure.DirectionalCyl
import Closure.DirectionalReadersAB

/-!
# O151, readers A and B: the ballisticity bridges `BridgeA_DT`, `BridgeB_DT` proved (run 2026-12-04T2028Z)

The readers' path laws (`DirectionalAB.readerA_law`, `readerB_law`) and the frozen transience annealed law
(`DirectionalCyl.cylDT_gen`) are probability measures with the same point-cylinder values, hence equal
(`DirectionalClosure.ext_of_cyl`). Readers A's and B's ballisticity readings become unconditional.
-/

namespace DirectionalLinkABDT

open MeasureTheory

theorem bridgeA_DT : DirectionalClosure.BridgeA_DT := by
  intro d μ _ B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerA_law d μ
  rw [hAB B hB]
  have : (ReaderA.envLaw μ).bind (fun ω => ReaderA.quenched ω 0) =
      OAI.DirectionalTransience.annealedLaw (μ.map DirectionalClosure.rowDT) :=
    DirectionalClosure.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl.cylDT_gen d μ DirectionalClosure.rowDT
        DirectionalClosure.measurable_rowDT (fun _ _ => rfl) n y]
  rw [this]

theorem bridgeB_DT : DirectionalClosure.BridgeB_DT := by
  intro d μ _ Ξ _ P _ env X hW B hB
  obtain ⟨hP, hAB, hcyl⟩ := DirectionalAB.readerB_law hW
  rw [hAB B hB]
  have : P.map (fun ξ n => X n ξ) =
      OAI.DirectionalTransience.annealedLaw (μ.map DirectionalClosure.rowDT) :=
    DirectionalClosure.ext_of_cyl _ _ fun n y => by
      rw [hcyl n y, DirectionalCyl.cylDT_gen d μ DirectionalClosure.rowDT
        DirectionalClosure.measurable_rowDT (fun _ _ => rfl) n y]
  rw [this]

theorem closure_A_main_uncond : type_of% @ReaderA.reading_ballisticity_main :=
  DirectionalClosure.closure_A_main bridgeA_DT

theorem closure_A_ballistic_uncond : type_of% @ReaderA.reading_ballisticity_ballistic :=
  DirectionalClosure.closure_A_ballistic bridgeA_DT

theorem closure_B_main_uncond : type_of% @ReaderB.readingBallisticityMain :=
  DirectionalClosure.closure_B_main bridgeB_DT

theorem closure_B_ballistic_uncond : type_of% @ReaderB.readingBallisticityInParticular :=
  DirectionalClosure.closure_B_ballistic bridgeB_DT

end DirectionalLinkABDT

#print axioms DirectionalLinkABDT.bridgeA_DT
#print axioms DirectionalLinkABDT.bridgeB_DT
#print axioms DirectionalLinkABDT.closure_A_main_uncond
#print axioms DirectionalLinkABDT.closure_B_ballistic_uncond
