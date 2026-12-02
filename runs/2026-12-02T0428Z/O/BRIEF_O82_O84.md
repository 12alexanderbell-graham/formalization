# Blind reading brief: target O, O82 "Riesz transforms and uniform rectifiability in higher codimension", O83 "A smooth metric with no local isometric immersion into three-space", O84 "Symmetry of semialgebraic bounded domains with compact quotient" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `riesz/sources/excerpts.tex` (sha256 prefix cf7319b5da49d523);
`isometric/sources/excerpts.tex` (d6249cfa7a83325b); `symdomains/sources/excerpts.tex` (7ed138275d8ecc06). All paths are
under /home/claude/formalization/runs/2026-12-02T0428Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0428Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `riesz`, `isometric`, `symdomains` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O82 (riesz): Ahlfors–David regularity with its admissible radii, the hard truncations and the L² bound (2), uniform
  rectifiability (Definition 1.2) and Theorem 1.3, including the last sentence (θ and M depend only on d, n, C_AD, C_R:
  state where the quantifiers go).
- O83 (isometric): smooth positive definite metrics on (-1,1)², smooth isometric immersions of a neighbourhood U of
  the origin into ℝ³, and Theorem A (both sentences).
- O84 (symdomains): complex affine varieties (with a fixed embedding in some ℂ^N), semialgebraic sets, biholomorphisms,
  properly discontinuous actions with compact quotient, smoothness, bounded symmetric domains, and Theorem 1.1. If a
  notion has no usable Mathlib counterpart, define it from the text and say how.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
