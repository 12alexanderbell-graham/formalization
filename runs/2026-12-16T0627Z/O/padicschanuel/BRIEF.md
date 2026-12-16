# Blind reading brief, round 5: target O, family 382 (the full p-adic Schanuel theorem: transcendence degree and rank of the exponential differentials) (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0627Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`Padic` outside Mathlib, `Schanuel`, `Transcendence`, `Discrepanc`). Read only this brief and `sources/excerpts.tex`
in this folder (verbatim excerpts; its first line names the files, sha256 prefixes and line ranges). You may read
Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names of general notions
(`PadicComplex` / `ℂ_[p]`, `NormedSpace.exp`, `Algebra.trdeg`, `IntermediateField.adjoin`, `AlgebraicIndependent`,
`IsTranscendenceBasis`, `KaehlerDifferential` (`Ω[S⁄R]`, `KaehlerDifferential.D`), `Derivation`, `Module.finrank`,
`Submodule.span`, `LinearIndependent`, `padicValRat`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0627Z/O/padicschanuel/<your letter>/reading.lean`,
inside `namespace ReaderPSch<your letter>` (`ReaderPSchA`, `ReaderPSchB`, `ReaderPSchC`), with every definition the
claims need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_trdeg`: Theorem A (`thm:main`), first display: for every prime p and every tuple z ∈ D_p^n,
   trdeg_ℚ ℚ(z, Ez) ≥ r(z) (D_p, E = exp_p and r(z) as the excerpt defines them).
2. `reading_rank`: Theorem A, second display: with d the universal derivation of ℂ_p over ℚ,
   ω(u) = dE(u)/E(u) − du, the ℂ_p-dimension of the span of ω(z_1), …, ω(z_n) equals r(z).
3. `reading_lindemann`: the paragraph "At the other extreme": if the z_i ∈ D_p are algebraic and rationally
   independent, the E(z_i) are algebraically independent (say over which field; say why that field is the one meant).

Definitions you must fix and justify: ℂ_p and its norm (Mathlib's `ℂ_[p]`: check which normalization |p| has, and
translate v_p(z) > 1/(p−1) with v_p(p) = 1 into a norm condition); exp_p on D_p (series; say why your exp agrees with
the series on D_p, and what value off D_p your definition takes and why the claims never use it); r(z) (dimension of
the ℚ-span, a natural number); the field ℚ(z, Ez) and its transcendence degree (as a cardinal or a natural number:
say which and why the comparison is the same); "universal derivation" (Kähler differentials of ℂ_p over ℚ as a
ℂ_p-module, or an equivalent: say why), the division by E(u) (E(u) ≠ 0 on D_p: say why), "dimension" of a span.
For each choice say whether it could make the claim easier than the source means and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes). Reply with the file path and one line per
theorem.

Not read in this round (recorded for the index gate, not for these readers): the excerpt's paragraph "Complete
fields" (the bound over any complete rank-one valued extension of ℚ_p, and r(z)+1 when an input is transcendental
over ℚ_p: the paper's Corollary `rank:extension`), which the scope document does not list among the Lean statements.
