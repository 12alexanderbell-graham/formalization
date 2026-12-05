import Closure.VCHCGlue

/-!
# O155 reader C's `reading_vc_hardness` and `reading_vc_2eps` CLOSED (binding; run 2026-12-05T0228Z)

`VCHC.closure_C_vc_hardness`, `VCHC.closure_C_vc_2eps` applied to OpenAI's frozen `explicit_cover_gap`.
The only non-standard axiom is the challenge stub's `sorryAx` (replaced by OpenAI's proof in the replay).
-/

namespace VCHCBind

/-- **Closed.** Reader C's corollary thm:hardness of the vertex-cover paper (first sentence). -/
theorem closure_C_reading_vc_hardness : type_of% @ReaderC.reading_vc_hardness :=
  VCHC.closure_C_vc_hardness (fun m hm => OAI.VertexCover.explicit_cover_gap m hm)

/-- **Closed.** Reader C's "no `2 - ε` approximation unless P = NP". -/
theorem closure_C_reading_vc_2eps : type_of% @ReaderC.reading_vc_2eps :=
  VCHC.closure_C_vc_2eps (fun m hm => OAI.VertexCover.explicit_cover_gap m hm)

end VCHCBind

#print axioms VCHCBind.closure_C_reading_vc_hardness
#print axioms VCHCBind.closure_C_reading_vc_2eps
