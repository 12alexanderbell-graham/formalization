import Closure.VCHBind

/-!
# O155: reader B's `reading_vc_two_minus_eps` CLOSED (run 2026-12-04T2028Z)

The corollary's second sentence ("for every `ε ∈ (0, 1]`, unless P = NP there is no polynomial-time
`(2 - ε)`-approximation"), from reader B's closed first sentence `VCHBind.closure_B_reading_vc_hardness` at
`α = 2 - ε ∈ [1, 2)`.
-/

namespace VCHBind

/-- **Closed.** Reader B's reading of the second sentence of corollary thm:hardness of the vertex-cover paper. -/
theorem closure_B_reading_vc_two_minus_eps : type_of% @ReaderB.reading_vc_two_minus_eps := by
  intro ε hε hε1 hP hf
  obtain ⟨f, hpoly, hS⟩ := hf
  exact hP (closure_B_reading_vc_hardness (2 - ε) (by linarith) (by linarith) f hpoly hS)

end VCHBind

#print axioms VCHBind.closure_B_reading_vc_two_minus_eps
