import Closure.VCHGlue
import Closure.VCBConv
import Closure.UGamesBridgeCLBB

/-!
# O155: reader B's `reading_vc_hardness` CLOSED (binding form, against OpenAI's library; run 2026-12-04T2028Z)

`VCH.closure_B_vc_hardness` applied to OpenAI's `OAI.VertexCover.explicit_cover_gap`, to
`UGamesBridgeCLBB.bridgeB_cookLevin` (Cook–Levin in reader B's model, from OpenAI's bin-packing library) and to the
converter `VCBConv.conv`.
-/

namespace VCHBind

/-- **Closed.** Reader B's reading of corollary thm:hardness of the vertex-cover paper ("an `α`-approximation,
`1 ≤ α < 2`, would give `P = NP`"), on OpenAI's proofs plus our machines. -/
theorem closure_B_reading_vc_hardness : type_of% @ReaderB.reading_vc_hardness :=
  VCH.closure_B_vc_hardness OAI.VertexCover.explicit_cover_gap UGamesBridgeCLBB.bridgeB_cookLevin VCBConv.conv

end VCHBind

#print axioms VCHBind.closure_B_reading_vc_hardness
