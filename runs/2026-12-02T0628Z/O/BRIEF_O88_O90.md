# Blind reading brief: target O, O88 "The Kervaire theorem for groups", O89 "Two limit cycles for quintic Liénard systems", O90 "The maximal triangular Hilbert transform at the symmetric point" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `kervaire/sources/excerpts.tex` (sha256 prefix 26aa0409c53411ed);
`lienard/sources/excerpts.tex` (2d79cb621ffa10b5); `trihilbert/sources/excerpts.tex` (f4bee9cd13230af5). All paths are
under /home/claude/formalization/runs/2026-12-02T0628Z/O/. Each excerpt's first line names the lines it copies. Do not
list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in the repository
or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0628Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `kervaire`, `lienard`, `trihilbert` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says),
and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O88 (kervaire): the group A, the free product H = A * ⟨t⟩ with ⟨t⟩ infinite cyclic, the homomorphism p, unimodular
  words, the normal closure, the canonical homomorphism, Theorem 1.1, and Corollary 1.2 (the Kervaire conjecture) as a
  separate theorem. Say which universe(s) the groups live in and why.
- O89 (lienard): the system for a real polynomial F, solutions, nonconstant periodic solutions and their images,
  limit cycles (as the text defines them: images counted once, isolated among periodic orbits; say exactly what
  "isolated" means in your reading), the degree convention, and every sentence of Theorem 1.1 (at most two; some
  members have two; the exact maximum is two).
- O90 (trihilbert): B_{ε,R}(F,G), B_*(F,G), L^3 and L^{3/2} norms, Theorem 1.1 with the supremum over both endpoints,
  the a.e. convergence and measurability statements as the excerpt states them (the sentence before Theorem 1.1 and
  the Finite truncations lemma, including the displayed bound), the joint principal value statement, and the scalar
  endpoint-uniform bound for Λ_{ε,R} (as much as the excerpt pins down; say what it does not).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0), cardinalities of infinite sets
(`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no decimals or fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>`
(`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the
three paths and a one-line summary each; do not commit.
