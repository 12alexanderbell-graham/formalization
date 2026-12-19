# O58 referee: reader C's projective dimension (run 2026-12-19T2027Z)

Referee: a fresh Sonnet subagent, shown only `REFEREE_IN.md` (the introduction's definition of findim/Findim, Theorem 1.1 and Corollary 1.2 from `runs/2026-11-27T1628Z/O/finitistic/sources/`, reader C's file verbatim, and the corrected reading C' = C with free resolutions replaced by projective resolutions, `ReaderCprime.lean`, compiled at OpenAI's pin, Lean 4.34.1, Mathlib d13f23b). Its reply, verbatim:

1. No. Every free resolution is a projective resolution, so pdFree ≥ pd always. The inequality can be strict. The smallest counterexample is A = k×k (or any non-local algebra) with M = e₁A, a finitely generated projective module that is not free. Here pd M = 0, but a length-0 free resolution would make M free, so pdFree M ≥ 1. In fact pdFree M = 1, via 0 → A^(ℕ) → A^(ℕ) → M → 0 (Eilenberg swindle; ι i ranges over all of Type, so infinite rank is allowed). For modules with finite pd, my belief is that pdFree ≤ pd+1. In particular pdFree < ⊤ if and only if pd < ∞. I did not check this bound line by line.

2. Reading C's Theorem 1.1 is weaker, though only slightly. The condition pdFree < ⊤ is equivalent to pd < ∞. The conclusion findim A = ⊤ is equivalent to the source's, because pdFree is unbounded exactly when pd is. The lower bound is the only difference. pd ≥ 2m−2 implies pdFree ≥ 2m−2, but the converse gives only pd ≥ 2m−3. The quantifier order (A before m), the ℂ-structure and the ℕ∞ encoding 2m ≤ pd+2 are fine.

3. Reading C's Corollary 1.2 is not faithful. It is stronger, and in fact it cannot be proved: it is false for every Λ.
   - Under pdFree, every finitely generated non-free projective right Λ-module has pdFree = 1 < ⊤, so findim Λᵐᵒᵖ ≥ 1.
   - So findim Λᵐᵒᵖ = 0 would force every finitely generated projective Λᵐᵒᵖ-module to be free, which means Λ is local.
   - A local finite-dimensional algebra has findim Λ = 0, contradicting findim Λ = ⊤.
   - The source's equalities say that finite-pd modules are projective (pd 0). Reader C's version says they are free, which is much stronger.
   - The ⊤ values of findim Λ and Findim Λ are fine.

4. Reading C' is faithful to Theorem 1.1 and to the displayed equalities of Corollary 1.2.
   - pdProj is the true projective dimension. The infimum over the empty set is ⊤ and means "no finite resolution", which is not a junk value.
   - The sSup sets are nonempty (they contain pd A = 0) and contain only finite values, so ⊤ means unbounded. In particular findim Λᵐᵒᵖ = 0 really says finite-pd finitely generated modules are projective.
   - The remaining issues are minor.
     - Modules and projectives live in Type 0. This is harmless for finitely generated modules.
     - It formally weakens the claim Findim Λᵐᵒᵖ = 0 to modules in Type 0 only. This is not substantive, but I did not prove it.
     - The conclusion findim A = ⊤ in Theorem 1.1 is redundant given the N_m, since finite-dimensional implies finitely generated.

5. C thm: weaker; C cor: defect; C' thm: faithful; C' cor: faithful

## What follows (run 2026-12-19T2027Z)
- C's Corollary 1.2 is a reader defect that claims MORE than the source (free instead of projective): the ADJUDICATED route applies once C' is closed. C' needs a bridge `pdProj = ` Mathlib's Ext-based `projectiveDimension` (the frozen one) for modules in `Type`: projective resolution of length n ⇔ `HasProjectiveDimensionLE n` (dimension shifting). Not written this run.
- The referee's claim "false for every Λ" (local finite-dimensional ⇒ findim 0) is argued, not formalized.
- C's Theorem 1.1 is weaker than the source (pdFree ≥ pd): closable from the frozen theorem once `pdFree ≥ pd` and "pd finite ⇒ pdFree finite" (Eilenberg swindle) are in Lean.
