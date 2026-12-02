# Blind reading brief: target O, O85 "A sharp threshold bound for monotone graph properties", O86 "Finite congruence lattices: characterization and undecidability", O87 "Unbounded violations of the square-root degree bound" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `threshold/sources/excerpts.tex` (sha256 prefix 3c09acbe8a74768b);
`congruence/sources/excerpts.tex` (20badafe88278b01); `sqrtdeg/sources/excerpts.tex` (89aba198ebbe2337). All paths are
under /home/claude/formalization/runs/2026-12-02T0428Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0428Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `threshold`, `congruence`, `sqrtdeg` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O85 (threshold): graphs on n vertices as edge configurations, increasing nontrivial graph properties, μ_p,
  p_a(𝒫) (the infimum), and Theorem 1.1 with the explicit constant.
- O86 (congruence): finite algebras (finitely many operations of finite arity on a nonempty finite set), congruences and
  the congruence lattice, representability R(L), L-colored complete graphs, admissible placements, Γ_S and a_S
  (Definition 2.1), and the graph criterion (Theorem 2.2, "if and only if", which is Theorem 1.1(i)'s first sentence).
  Parts (ii)-(iv) of Theorem 1.1 need not be formalized; say so.
- O87 (sqrtdeg): the sign cube, Fourier coefficients, degree, Boolean functions, and Theorem 1.1 (both displays; state
  how you avoid the junk value of a supremum).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
