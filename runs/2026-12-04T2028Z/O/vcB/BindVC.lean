import Closure.VCBGlue
import Closure.VCBConv

/-!
# O155: reader B's `reading_vc_gap` CLOSED (binding form, against OpenAI's library; run 2026-12-04T2028Z)

Reader B's thm:gap of the vertex-cover paper (for every `m ≥ 4`, a polynomial-time reduction from reader B's 3-CNF
words to graphs with `τ < (1/2 + 1/m) n` on satisfiable and `τ > (1 - 1/m) n` on unsatisfiable formulas):
`VCB.closure_B_vc_gap` (run 2026-12-04T1828Z: OpenAI's frozen gap reductions, reader B's input bridge `InB.T`,
`tau_toG`) applied to OpenAI's `OAI.VertexCover.explicit_cover_gap` and to the converter `VCBConv.conv`
(`CV.lean`: frozen `ExplicitGraph.bits` to reader B's upper-triangle `encGraph`, `50 (|w|+1)³` steps on every word).
-/

namespace VCBBind

/-- **Closed.** Reader B's reading of thm:gap of the vertex-cover paper, on OpenAI's proof plus our machines. -/
theorem closure_B_reading_vc_gap : type_of% @ReaderB.reading_vc_gap :=
  VCB.closure_B_vc_gap OAI.VertexCover.explicit_cover_gap VCBConv.conv

end VCBBind

#print axioms VCBBind.closure_B_reading_vc_gap
