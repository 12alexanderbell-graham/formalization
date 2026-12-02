# Blind reading brief: target O, O79 "Boundedness and persistence of weakly reversible mass-action systems", O80 "Exponential decay in two-dimensional classical O(n) models", O81 "The cotype–cotype conjecture under the approximation property" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `massaction/sources/excerpts.tex` (sha256 prefix a7f793d235784bd8);
`classicalon/sources/excerpts.tex` (191653fe5cbddb16); `cotype/sources/excerpts.tex` (c196c92434d06a5e). All paths are
under /home/claude/formalization/runs/2026-12-02T0428Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0428Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `massaction`, `classicalon`, `cotype` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O79 (massaction): reaction networks, weak reversibility, the mass-action equation and Theorem 1.1 (global existence
  for every positive initial state, and the two-sided bound with one ε for all t ≥ 0 and all species), for every
  d ≥ 1, every finite network and all positive rates. Say how you state "the solution exists for every t ≥ 0" and
  which solutions the bound is about.
- O80 (classicalon): finite nearest-neighbour subgraphs of ℤ², edge strengths, the Gibbs measure (1) with uniform
  probability measure on the sphere, the expectation ⟨σ_x·σ_y⟩, and Theorem 1.1 (both inequalities, constants
  depending only on n and β); also Corollary 1.2's first display (the limsup bound) as a theorem.
- O81 (cotype): the approximation property, Rademacher cotype C_q, the Rademacher projection and K-convexity, and
  Theorem 1.1 (both directions under AP for nonzero real Banach spaces, and the sentence "the forward implication
  holds for every real Banach space, without an approximation hypothesis" as its own theorem).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0)) and say how. Write no decimals or
fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
