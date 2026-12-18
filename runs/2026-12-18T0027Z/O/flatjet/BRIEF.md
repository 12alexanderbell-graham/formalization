# Blind reading brief: target O, O83 "A smooth metric with no local isometric immersion into three-space", the flat-jet corollary

Committed before any reader runs (run 2026-12-18T0027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim. Read exactly these files and no
others: this brief; `/home/claude/formalization/runs/2026-12-18T0027Z/O/flatjet/sources/excerpts.tex` (sha256 prefix
d1e1f67d4c419e52). Its comment lines name the lines it copies. Do not list directories (no `ls`), do not use
wildcards or globs in any path, do not open anything else in the repository or under /tmp or /home/claude/ext; no
web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the
Grep tool (a Bash `grep` may be refused). \cite, \Cref, \eqref, \ref, \label are references.

Write one file at exactly /home/claude/formalization/runs/2026-12-18T0027Z/O/flatjet/<your letter>/reading.lean
(create the directory with `mkdir -p` of that exact path): a Lean 4 file, `import Mathlib` only, wrapped in
`namespace Reader<your letter>`, with every definition written by you from the source (Mathlib's notions may be used
where they say what the text says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- smooth positive definite metrics on (-1,1)² in the fixed coordinates X, Y; smooth isometric immersions of an open
  neighbourhood U of the origin into ℝ³;
- the corollary `cor:flat-jet` as one theorem: a metric with every property Theorem A states AND the Euclidean
  Taylor jet at the origin (every partial derivative of every order of g_ij − δ_ij vanishes at 0, every i, j).
  State what "partial derivative of order α" is in Lean and how the multi-index enters.
- the abstract's first sentence as a second theorem only if you read it as a different claim from the corollary
  (say why or why not in the comment block).
In a comment block below the code: every ambiguity and your choice. Avoid junk values (`deriv`/`fderiv`/
`iteratedFDeriv` of a function that is not differentiable is 0 in Mathlib: say why your statement never relies on
that, e.g. by also asserting smoothness; ℕ subtraction; x/0 = 0) and say how. Write no decimals or fractions in a
`/-! -/` module doc.
Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile). Reply with the path and a one-line summary;
do not commit.
