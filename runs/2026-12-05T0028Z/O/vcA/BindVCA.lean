import Closure.UGAIn
import Closure.VCAConv
import Closure.VCAGlue

/-!
# O155: reader A's `reading_vc_gap` CLOSED (binding form, against OpenAI's frozen `explicit_cover_gap`;
run 2026-12-05T0028Z)

`VCA.closure_A_vc_gap` (`GlueVCA.lean`) applied to OpenAI's `OAI.VertexCover.explicit_cover_gap`, reader A's input
bridge `UGA.inA` and the converter `VCA.convVCA` (`ConvVCA.lean`, `ConvVCAFinal.lean`).
-/

namespace VCABind

/-- **Closed.** Reader A's thm:gap of the vertex-cover paper. -/
theorem closure_A_reading_vc_gap : type_of% @ReaderA.reading_vc_gap :=
  VCA.closure_A_vc_gap (fun m hm => OAI.VertexCover.explicit_cover_gap m hm) UGA.inA VCA.convVCA

end VCABind

#print axioms VCABind.closure_A_reading_vc_gap
