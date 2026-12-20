import OAI.NumberTheory.ShaAV.Comparator
import Closure.ShaH1

/-!
# O176 ShaAV: the frozen statement is equivalent to finiteness of the textbook Sha (run 2026-12-20T0827Z)

`SAV.AbVar.finite_tateShafarevich` (OpenAI, rev 25d68c071) states finiteness of a subgroup of Mathlib's
`continuousCohomology 1`. With `Closure.ShaH1` the H¹ link is a Lean fact: the frozen statement holds iff, for every
abelian variety over every number field, the group of continuous crossed homomorphisms `G_k → A(k̄)` that are
principal on every decomposition group, modulo principal ones, is finite.
-/

open NumberField

/-- Closure: OpenAI's theorem gives the textbook (crossed-homomorphism) statement. -/
theorem closure_shaAV_textbook :
    ∀ (k : Type) [Field k] [NumberField k] (A : SAV.AbVar k),
      Finite (ShaH1.NFCrossedSha k A.galoisRepresentation) :=
  fun k _ _ A => (ShaH1.nfShaEquiv k A.galoisRepresentation).finite_iff.1 (SAV.AbVar.finite_tateShafarevich k A)

/-- Converse: the textbook statement gives the frozen one, so the two statements are equivalent. -/
theorem shaAV_frozen_of_textbook
    (h : ∀ (k : Type) [Field k] [NumberField k] (A : SAV.AbVar k),
      Finite (ShaH1.NFCrossedSha k A.galoisRepresentation)) :
    ∀ (k : Type) [Field k] [NumberField k] (A : SAV.AbVar k), Finite ↥A.tateShafarevich :=
  fun k _ _ A => (ShaH1.nfShaEquiv k A.galoisRepresentation).finite_iff.2 (h k A)

#print axioms closure_shaAV_textbook
#print axioms shaAV_frozen_of_textbook
