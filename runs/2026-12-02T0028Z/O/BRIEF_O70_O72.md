# Blind reading brief: target O, O70 "Subpolynomial dimension reduction in L_p", O71 "Quadratic stabilization of the canonical Foulkes–Howe map", O72 "Average sensitivity of polynomial threshold functions" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `lpdim/sources/excerpts.tex` (sha256 prefix fcfe14719de5ab05); `foulkes/sources/excerpts.tex`
(621e272de0a0b382); `ptf/sources/excerpts.tex` (cc5b9f92430a1701). All paths are under
/home/claude/formalization/runs/2026-12-02T0028Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0028Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `lpdim`, `foulkes`, `ptf` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O70 (lpdim): the definition of d_p(n,D) and Theorem 1.1 (all three displayed statements: the bounds for D > 1,
  the exact-embedding bounds, and the limit). "Any L_p space": say which measure spaces you quantify over and why.
  If the least integer d is a minimum you must show exists to state it, state the bounds in a form that does not
  depend on a junk value (for instance: every d with the property, or a d with the property, as the text means).
- O71 (foulkes): the canonical Foulkes–Howe map μ_{a,b,V} as the text defines it, Theorem 1.1 (surjectivity), the
  sentence "The case a = 1 is the identity map in every degree", and the Corollary (equivariant embedding, and its
  sixth-power sentence). If a construction has no usable Mathlib counterpart, define it yourself from the text, or
  state in the comment block exactly which part you could not write and why.
- O72 (ptf): the definition of I(f) and Theorem 1.1, and the noise-sensitivity Corollary (NS_η as defined there).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
