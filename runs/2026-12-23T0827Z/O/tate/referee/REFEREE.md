# Referee report: TateDivisorsSurface blind readings (run 2026-12-23T0827Z)

## Verdicts

A rational: FAITHFUL WITH GAPS
A integral: FAITHFUL WITH GAPS
B rational: FAITHFUL
B integral: FAITHFUL
C rational: FALSE AS STATED
C integral: FALSE AS STATED

## Checks run

- All three `reading.lean` files compile (exit 0, with `-DautoImplicit=false`). B takes about 11 minutes.
- In each, the only `sorry`s are the two claim theorems; a grep finds no `axiom` or `native_decide`.
- `referee/CRefute.lean` (a copy of C's file plus a test) compiles. `integral_false` and `rational_false` show that
  each of C's statements implies `False` as soon as one `IsSurface` exists. Axioms: `propext, Classical.choice,
  Quot.sound` only (no `sorryAx`).

## Justifications

### A rational: FAITHFUL WITH GAPS
- Surface: smooth of relative dimension 2, proper, closed immersion in ℙᴺ over k, nonempty. Correct.
- Cohomology is `Ext^n(ℤ[h_U], F)` on the big étale site of Spec k. This agrees with small-site cohomology
  (standard comparison, not formalized).
- μ, x ↦ x^ℓ, the limit, the ℤ_ℓ-action, ⊗_{ℤ_ℓ}ℚ_ℓ, the action id × Spec σ, the invariants and the Kummer
  boundary followed by pullback are the textbook ones. Surjectivity is onto the invariant submodule.
- Gap: `KummerEpi k ℓ` is an added hypothesis. It holds for every ℓ ≠ char k (ℓⁿ-th roots of units exist étale
  locally), so the claim is not vacuous. This is a mathematical argument; neither A nor I proved it in Lean on the
  big site. B's `epi_nsmul` proves the small-site analogue.

### A integral: FAITHFUL WITH GAPS
- Same objects. The map is the ℤ_ℓ-linear extension ℤ_ℓ ⊗ Pic → (lim H²)^Gal, stated as surjective.
- Same single gap (`KummerEpi`, true for ℓ ≠ char k). ℓ = char k is excluded.

### B rational: FAITHFUL
- Small étale site (hom-sets universe-lifted, an equivalent category), `Sheaf.H`, canonical 𝔾_m, μ and pullbacks.
- Kummer exactness is proved, not assumed. The ℚ_ℓ form is ℚ_ℓ ⊗_{ℤ_ℓ} lim H²; invariants are under id ⊗ σ.
- `range = invariants` is surjectivity plus invariance of cycle classes. The second is true (pr₁ ∘ conj σ = pr₁,
  by functoriality), though not proved in the file, so the extra inclusion does no harm.
- The empty scheme is admitted and gives a trivially true instance only. Non-surfaces are otherwise excluded.
- Caveat: `pullH` is hand-built. By reading it is the usual pullback; its identity and composition laws are unproved.

### B integral: FAITHFUL
- Same objects, `range (ℤ_ℓ ⊗ Pic → lim H²) = invariants`. Same remarks and caveat.

### C rational: FALSE AS STATED
- `∀ D : MuData` leaves Pic, H², transitions and pullbacks free. Take Pic = 0, H² = ℚ_ℓ, identity maps: the
  constant family is invariant and has no preimage (`rational_false`).
- C's note that degenerate data make the claim "vacuously true" is wrong: the claim is universal over data.
- Independently, it tensors over ℤ (`Z2 ⊗[ℤ] ℚ_ℓ`), not over ℤ_ℓ. With the genuine H², the invariants contain
  (a·h) ⊗ 1 for every a ∈ ℤ_ℓ (h a hyperplane class), while the image of the finitely generated NS group spans far
  less. So it would be false even with D pinned (mathematical argument, not Lean-checked).
- Conditional only on a surface existing (ℙ² over a finite field; not constructed in Lean here).

### C integral: FALSE AS STATED
- Same free `D`, and also a free ℤ_ℓ-module structure `zl` unrelated to the limit. `integral_false` refutes it.
- Same conditionality on the existence of a surface.
- Also, `topologicalKrullDim X = 2` with `Smooth` admits non-pure X such as ℙ² ⊔ ℙ¹ (both claims).

## Disagreements between readers that change the meaning of a claim

1. Étale data: defined (A, B) or universally quantified `MuData` (C). A and B are right.
2. ℤ_ℓ-structure on lim H²: induced levelwise (A, B) or a free parameter (C, integral). A and B are right.
3. Rational target: ⊗_{ℤ_ℓ} ℚ_ℓ (A, B) or ⊗_ℤ ℚ_ℓ (C). A and B are right.
4. Dimension 2: relative dimension 2, pure (A, B) or total Krull dimension 2 (C). A and B are right.
5. Kummer exactness: hypothesis (A) or proved (B). Same truth value for ℓ ≠ char k, but A's statement is formally
   weaker until `KummerEpi` is proved. B is right.

## Differences that do not change the meaning

- Big (A) or small (B) étale site: same cohomology by the comparison theorem.
- Boundary on X then pullback (A), or pullback then boundary on X_k̄ (B, C): equal by naturality.
- `range = invariants` (B), surjective onto the invariant submodule (A), or "every invariant has a preimage" (C):
  equivalent once cycle classes are invariant, which holds for the genuine maps.
- Empty scheme excluded (A) or admitted (B): that instance is trivially true.
- Any algebraic closure (A, B) or `AlgebraicClosure k` (C); `ℓ ≠ ringChar k` or `(ℓ : k) ≠ 0`: equivalent.
- None of the three requires geometric connectedness.
