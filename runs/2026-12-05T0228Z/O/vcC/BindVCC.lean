import Closure.UGCIn
import Closure.VCCGlue

/-!
# O155: reader C's `reading_vc_gap` CLOSED (binding form, against OpenAI's frozen `explicit_cover_gap`;
run 2026-12-05T0228Z)

`VCC.closure_C_vc_gap` (`GlueVCC.lean`) applied to OpenAI's `OAI.VertexCover.explicit_cover_gap` and reader C's input
bridge `UGC.inC`; the converter `VCC.convC` is built inside the glue.
-/

namespace VCCBind

/-- **Closed.** Reader C's thm:gap of the vertex-cover paper. -/
theorem closure_C_reading_vc_gap : type_of% @ReaderC.reading_vc_gap :=
  VCC.closure_C_vc_gap (fun m hm => OAI.VertexCover.explicit_cover_gap m hm) UGC.inC

end VCCBind

#print axioms VCCBind.closure_C_reading_vc_gap
