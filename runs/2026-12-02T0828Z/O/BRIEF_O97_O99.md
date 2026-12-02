# Blind reading brief: target O, O97 "A C^1 counterexample to the entropy conjecture", O98 "The second Kahn–Kalai conjecture", O99 "Polynomial removal fails for ordered binary matrices" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `c1entropy/sources/excerpts.tex` (sha256 prefix 1a40b3396de59f2f);
`kahnkalai/sources/excerpts.tex` (2b39c07b5386aee3); `matrixremoval/sources/excerpts.tex` (4f953cd7b5f0d0fc). All
paths are under /home/claude/formalization/runs/2026-12-02T0828Z/O/. Each excerpt's first line names the lines it
copies. Do not list directories (no `ls`), do not use wildcards or globs in any path, do not open anything else in
the repository or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references. In the first excerpt `\htop` is h_top (topological
entropy).

Write each file at exactly /home/claude/formalization/runs/2026-12-02T0828Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `c1entropy`, `kahnkalai`, `matrixremoval` (create the directory with
`mkdir -p` of that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in
`namespace Reader<your letter>`, with every definition written by you from the source (Mathlib's notions may be used
where they say what the text says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O97 (c1entropy): the manifold M = (ℝ/100ℤ) × (S²)^{q+1} as a compact smooth manifold (Mathlib's manifold notions;
  say which model space and which smooth structure), C^1 self-maps, the separated-set count s_f(n, ε) and h_top(f)
  exactly as the excerpt defines them (say how you avoid junk values of the limsup, the limit and log 0, and whether
  h_top may be +∞), singular homology with real coefficients and the induced map on H_2 (say what Mathlib offers and
  what you had to define), Theorem 1.1 (both sentences, the "in particular" with the spectral radius ρ(f_*) of the
  action on the whole of H_*(M; ℝ) as a separate theorem), and the conjecture (eq:conjecture) for every C^1 map of
  a compact smooth manifold without boundary together with "Thus the general C^1 self-map formulation … has a
  negative answer" as a separate theorem (its negation).
- O98 (kahnkalai): finite simple graphs, N(G, F) (ordinary copies: subgraphs of G isomorphic to F), G(n, p) as a
  probability measure or as explicit finite sums over edge sets of the complete graph on [n] (say which), p_c(n, H)
  and p_E(n, H) as the excerpt defines them (say how you avoid junk values of the infimum; "every subgraph F ⊆ H":
  say which subgraphs you include), Theorem 1.1 (eq:stronger, with its hypotheses n ≥ 2, e(H) ≥ 1, at most n
  vertices), and its "In particular", each as a separate theorem; also p_E(n, H) ≤ p_c(n, H) from the paragraph
  before it.
- O99 (matrixremoval): binary n × n matrices, ordered copies and N_H(A), H-free, dist_H(A) (say how you avoid junk
  values of the minimum and of the division), the polynomial removal conjecture for a fixed H, the pattern H of
  eq:pattern-definition (S, η_b, e_1, e_2; indices exactly as the excerpt numbers them), Theorem 1.1 for that H (n_h,
  ε_h, A_h, both inequalities), and "Consequently, no positive constants c, C give a polynomial removal bound for
  this fixed H" (the negation of the conjecture for this H), each as a separate theorem.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, `deriv` of non-differentiable functions, integrals of non-integrable functions (`∫` is 0 then),
⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an empty set (it is 0), cardinalities of infinite sets
(`Nat.card`, `Set.ncard` are 0 then), `limsup` of unbounded sequences) and say how. Write no decimals or fractions
in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
