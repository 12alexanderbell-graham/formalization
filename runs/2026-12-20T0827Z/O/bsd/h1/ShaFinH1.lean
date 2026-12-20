import OAI.NumberTheory.ShaFiniteness.Comparator
import Closure.ShaH1

/-!
# O176 ShaFiniteness: the frozen statement is equivalent to finiteness of the textbook Sha (run 2026-12-20T0827Z)

Same tool as `Closure.ShaAVH1`, on the second frozen Sha statement of the release (elliptic curves over ℚ): the
H¹ link of `WeierstrassCurve.Affine.Rat.finite_tateShafarevich` is a Lean fact.
-/

/-- Closure: OpenAI's theorem gives the textbook (crossed-homomorphism) statement over ℚ. -/
theorem closure_shaFin_textbook :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite (ShaH1.NFCrossedSha ℚ E.galoisRepresentation) :=
  fun E _ => (ShaH1.nfShaEquiv ℚ E.galoisRepresentation).finite_iff.1
    (WeierstrassCurve.Affine.Rat.finite_tateShafarevich E)

/-- Converse: the two statements are equivalent. -/
theorem shaFin_frozen_of_textbook
    (h : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite (ShaH1.NFCrossedSha ℚ E.galoisRepresentation)) :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Finite ↥E.tateShafarevich :=
  fun E _ => (ShaH1.nfShaEquiv ℚ E.galoisRepresentation).finite_iff.2 (h E)

#print axioms closure_shaFin_textbook
#print axioms shaFin_frozen_of_textbook
