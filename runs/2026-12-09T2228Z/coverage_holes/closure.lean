namespace ClosureZ
/-- (H1) closed only modulo a hypothesis Prop: not a closure. -/
def Bridge : Prop := False
theorem closure_a (h : Bridge) : type_of% @ReaderZ.claim_a := h.elim
/-- (H2) the reading REFUTED, not closed. -/
theorem gap_b : ¬ (type_of% @ReaderZ.claim_b) := sorry
-- (H3) only a comment mentions it: type_of% @ReaderZ.claim_c is still open.
/-- (H4) a docstring: closing `type_of% @ReaderZ.claim_d` needs a bridge not written. -/
theorem unrelated : True := trivial
end ClosureZ
