# Blind reading brief: target O, OpenAI release update of 2026-12-19 (rev 25d68c071): the TateDivisorsSurface challenge

Committed before any reader runs (run 2026-12-23T0627Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
The session that wrote this brief has seen the frozen statement (runs of 2026-12-20); this brief therefore gives
only the claim's name and the standard textbook definitions in their usual notation, and makes no choice for you.

**Claim.** The release has a comparator challenge named `TateDivisorsSurface`, with two theorems, a rational one and an
integral one. The claim is *the Tate conjecture for divisors on surfaces over finite fields*: for every finite field k,
every smooth projective surface X over k and every prime ℓ different from the characteristic of k,

- (rational) the cycle class map  c : Pic(X) ⊗_ℤ ℚ_ℓ → H²(X_k̄, ℚ_ℓ(1))^{Gal(k̄/k)}  is surjective;
- (integral) the cycle class map  c : Pic(X) ⊗_ℤ ℤ_ℓ → H²(X_k̄, ℤ_ℓ(1))^{Gal(k̄/k)}  is surjective.

**Standard definitions (textbook notation; e.g. Milne, Étale Cohomology, Ch. VI §§5-6 and V §3; Tate, "Algebraic
cycles and poles of zeta functions", 1965):**

- A *surface* over k is a scheme X over k that is smooth, projective and of dimension 2 (you decide whether to also
  require geometric connectedness or geometric integrality, and say why). k̄ is an algebraic closure of k and
  X_k̄ = X ×_{Spec k} Spec k̄.
- Pic(X) is the group of isomorphism classes of invertible sheaves on X, equivalently H¹(X, 𝒪_X^×) (Zariski or étale
  cohomology of the sheaf of units 𝔾_m; Hilbert 90).
- μ_{ℓⁿ} is the étale sheaf of ℓⁿ-th roots of unity (the kernel of ℓⁿ on 𝔾_m). For ℓ invertible on X the Kummer sequence
  1 → μ_{ℓⁿ} → 𝔾_m → 𝔾_m → 1 (x ↦ x^{ℓⁿ}) is exact on the étale site, and its boundary map gives
  c₁ : Pic(X) = H¹(X_et, 𝔾_m) → H²(X_et, μ_{ℓⁿ}).
- H²(X_k̄, ℤ_ℓ(1)) = lim_n H²(X_k̄,et, μ_{ℓⁿ}) (inverse limit over n, transition maps induced by μ_{ℓⁿ⁺¹} → μ_{ℓⁿ},
  x ↦ x^ℓ), and H²(X_k̄, ℚ_ℓ(1)) = H²(X_k̄, ℤ_ℓ(1)) ⊗_{ℤ_ℓ} ℚ_ℓ.
- Gal(k̄/k) acts on X_k̄ through the second factor, hence on H²(X_k̄, μ_{ℓⁿ}) and on the limit; ^{Gal(k̄/k)} denotes the
  invariants (for a finite field, equivalently the elements fixed by the Frobenius).
- The cycle class map is c₁ on X composed with pullback along X_k̄ → X, then the limit over n, extended ℤ_ℓ- (or
  ℚ_ℓ-) linearly. Its image lies in the invariants.

You have NOT seen, and must not look for, any Lean formalization of this claim outside Mathlib: not OpenAI's release,
not any file under `/home/claude/ext/` except Mathlib's sources, not `runs/` other than your own folder, no web. You
may read Mathlib at `/home/claude/ext/pin/.lake/packages/mathlib` (the Mathlib of OpenAI's pin) for general notions:
`AlgebraicGeometry.Scheme`, `Spec`, `CategoryTheory.Over`, pullbacks, morphism properties (`IsSmooth`, `IsProper`,
`LocallyOfFiniteType`, any projectivity notion if present), dimension (`krullDim`, `topologicalKrullDim`, relative
dimension notions if present), sites (`AlgebraicGeometry/Sites/Etale.lean`, `Sites/BigZariski.lean`,
`Sites/SmallAffineZariski.lean`), sheaf cohomology (`CategoryTheory/Sites/SheafCohomology/`), `Ab`, limits, `ℤ_[ℓ]`,
`ℚ_[ℓ]`, `TensorProduct`, `AlgebraicClosure`, `Field.absoluteGaloisGroup`, `FiniteField`. Do not open Mathlib files
whose name contains `Tate`, `Picard`, `CycleClass` or `Kummer` if any exist, and do not use `ElladicCohomology.lean`
(pro-étale cohomology without Galois action or twist; write your own étale limit as above).

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-23T0627Z/O/tate/<your letter>/reading.lean`, inside
`namespace ReaderTate<your letter>` (`ReaderTateA`, `ReaderTateB`, `ReaderTateC`), with every definition the claim
needs written by you from the definitions above (Mathlib's general notions only), and the two claims as
`theorem reading_tate_rational : … := sorry` and `theorem reading_tate_integral : … := sorry`, as literally as
possible (quantified over every finite field, every surface over it, every prime ℓ ≠ char k, and every algebraic
closure if your statement depends on one). If some piece cannot be defined from Mathlib, define it with an explicit
structure of data and axioms that pins it (say why the axioms determine it) rather than leaving it free, and say so.
Fix and justify, in a comment block below the code:
- what a smooth projective surface is in your file (which Mathlib notions; how "projective" and "dimension 2" are
  expressed);
- Pic(X), μ_{ℓⁿ}, the étale cohomology groups, the inverse limit, the twist (1), and ⊗ ℚ_ℓ;
- the Galois action and the invariants;
- the cycle class map (Kummer boundary, pullback, limit);
- junk values: a cohomology group that is accidentally zero or a subsingleton, an invariant subgroup that is the whole
  group by construction, a map that is zero by construction, an empty class of surfaces, ℓ = char k admitted. Say why
  your claims cannot be trivially true.

Check names and arities in Mathlib's source. Check the file compiles: `cd /home/claude/ext/pin && export
PATH=$HOME/.elan/bin:$PATH && timeout 1500 lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the two claim theorems). No git commands. Reply with the file path, the two theorems' statements, and
one line each for the surface, Pic, the cohomology, the Galois action, the cycle class map and the quantifiers.
