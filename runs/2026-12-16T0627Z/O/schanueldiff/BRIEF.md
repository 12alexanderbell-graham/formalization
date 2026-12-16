# Blind reading brief, round 6: target O, family 382 (differential independence on the complex exponential graph: rank of the exponential differentials, realization of additive maps by field derivations) (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0627Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`Schanuel`, `Transcendence`, `Discrepanc` outside Mathlib). Read only this brief and `sources/excerpts.tex` in this
folder (verbatim excerpts; its first line names the files, sha256 prefixes and line ranges). You may read Mathlib's
source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names of general notions
(`Complex.exp`, `KaehlerDifferential` (`Ω[S⁄R]`, `KaehlerDifferential.D`), `Derivation`, `AddMonoidHom` (`→+`),
`Module.finrank`, `Submodule.span`, `LinearIndependent`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0627Z/O/schanueldiff/<your letter>/reading.lean`,
inside `namespace ReaderSDiff<your letter>` (`ReaderSDiffA`, `ReaderSDiffB`, `ReaderSDiffC`), with every definition
the claims need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_rank`: Theorem `diff`, first sentence: for any finite complex tuple z, the complex span of the w(z_j)
   has dimension rk_ℚ z (w as the excerpt defines it; "finite tuple": say how you index it and why that is general).
2. `reading_realization`: Theorem `diff`, second sentence: for each additive f : ℂ → ℂ there is a field derivation
   δ on ℂ with δz − δ(e^z)/e^z = f(z) for every z.

Definitions you must fix and justify: the universal derivation and Ω¹_{ℂ/ℚ} (Kähler differentials of ℂ over ℚ as a
ℂ-module, or an equivalent: say why); w(z) (division by e^z ≠ 0); rk_ℚ z (dimension of the ℚ-span, a natural number);
"dimension" of a complex span; "additive"; "field derivation on ℂ" (additive and Leibniz: say over which base ring
you take it and why that is the same class of maps). For each choice say whether it could make the claim easier than
the source means and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes). Reply with the file path and one line per
theorem.
