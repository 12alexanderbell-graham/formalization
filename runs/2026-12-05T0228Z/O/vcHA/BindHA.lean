import Closure.VCHAGlue

/-!
# O155 reader A's `reading_vc_hardness_unless` CLOSED (binding; run 2026-12-05T0228Z)

`VCHA.closure_A_vc_hardness_unless` applied to OpenAI's frozen `explicit_cover_gap` and the converter `VCA.convVCA`.
The only non-standard axiom is the challenge stub's `sorryAx` (replaced by OpenAI's proof in the replay).
-/

namespace VCHABind

/-- **Closed.** Reader A's second sentence of corollary thm:hardness of the vertex-cover paper. -/
theorem closure_A_reading_vc_hardness_unless : type_of% @ReaderA.reading_vc_hardness_unless :=
  VCHA.closure_A_vc_hardness_unless (fun m hm => OAI.VertexCover.explicit_cover_gap m hm) VCA.convVCA

end VCHABind

#print axioms VCHABind.closure_A_reading_vc_hardness_unless
