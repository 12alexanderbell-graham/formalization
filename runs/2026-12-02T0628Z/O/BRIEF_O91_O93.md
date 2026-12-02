# Blind reading brief: target O, O91 "The joint Dickman law for consecutive integers", O92 "A translational tile with no fully periodic tiling in dimension three", O93 "The sharp terminal leave in random triangle removal" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `dickman/sources/excerpts.tex` (sha256 prefix 90a9c0a99e63ff05);
`tiling/sources/excerpts.tex` (56c62907780a5007); `triremoval/sources/excerpts.tex` (09c11585f358159f). All paths are
under /home/claude/formalization/runs/2026-12-02T0628Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0628Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `dickman`, `tiling`, `triremoval` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O91 (dickman): P⁺ (with P⁺(1) = 1), the Dickman–de Bruijn function ρ as the text determines it (say how you pin
  it down without assuming what the text does not say), Theorem 1.1 (limit over all real X, ordinary counting) and
  Corollary 1.2 (both orderings), each as a separate theorem.
- O92 (tiling): A ⊕ F = G, translational tiles, fully periodic translation sets, the Euclidean notions (tiling up to
  null sets by a bounded measurable set, invariance under a full-rank lattice), the unit-cube thickening
  T + [0,1]³, Theorem 1.1 (both items), and the statement that dimension three is the least lattice dimension for
  the conclusion of item (i) (state it as a theorem in its own right, as the text asserts it).
- O93 (triremoval): the uniform triangle-removal process from K_n as a random process (its law), the terminal
  leave F_n, and Theorem 1.1: the L² convergence and both "in particular" statements, each as a separate theorem.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0), cardinalities of infinite sets
(`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no decimals or fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
