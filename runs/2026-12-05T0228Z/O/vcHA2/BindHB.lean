import Closure.VCHBGlue

/-!
# O155 reader A's `reading_vc_hardness` CLOSED (binding; run 2026-12-05T0228Z)

`VCHB.closure_A_vc_hardness` applied to OpenAI's frozen `explicit_cover_gap` and the converter `VCA.convVCA`.
The only non-standard axiom is the challenge stub's `sorryAx` (replaced by OpenAI's proof in the replay).
-/

namespace VCHBBind

/-- **Closed.** Reader A's first sentence of corollary thm:hardness of the vertex-cover paper. -/
theorem closure_A_reading_vc_hardness : type_of% @ReaderA.reading_vc_hardness :=
  VCHB.closure_A_vc_hardness (fun m hm => OAI.VertexCover.explicit_cover_gap m hm) VCA.convVCA

end VCHBBind

#print axioms VCHBBind.closure_A_reading_vc_hardness
