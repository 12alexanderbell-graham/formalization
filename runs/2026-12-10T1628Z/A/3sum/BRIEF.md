# Blind reading brief: Alman and Vassilevska Williams, "Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs" (arXiv:2610.06783v1; formal-math repository, project 3sum-apsp)

Committed before any reader runs (run 2026-12-10T1628Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this paper (not in this repository's other folders,
not in /home/claude/zeta or any other clone, not on the web). Read only this brief and `sources/excerpts.tex` in this
folder (verbatim LaTeX of the abstract, the introduction's problem list, model and Theorem 2, the definition of Exact
Triangle, Theorems 19, 21, 22 and Corollary 39, numbered as in version 1). No other file of this repository except
Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for names; no web. Search Mathlib with the Grep
tool, not with Bash `grep`.

This is fine-grained complexity: the claims are about algorithms and running time on "a word RAM with O(log n)-bit
words", on inputs whose numbers are "integers of absolute value n^{O(1)}". Mathlib has no word RAM. Define the machine
model yourself (a word RAM: memory cells, words of w bits, a finite program of instructions, one step per instruction),
and say exactly what your choice changes. A model in which some operation is unrealistically strong (unbounded words,
arithmetic on numbers of unbounded size in one step, an instruction that runs a loop, reading the whole input in one
step, a word size that grows faster than O(log n)) could make "runs in time T" easier, and must be excluded. A model so
weak that the claim becomes false for reasons the paper does not intend (no way to read the input, no comparison) is a
reading error too: say why yours is neither.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-10T1628Z/A/3sum/<your letter>/reading.lean`, inside
`namespace Reader3S<your letter>`, with every definition the claims need, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_thm19`: Theorem 19 with the bound O(n^{3−ε_T}), ε_T = 0.0017 (Exact Triangle, n vertices per part,
   weights of absolute value at most n^ν, for every constant ν ≥ 1).
2. `reading_thm22_3sum`: Theorem 22, 3SUM on n integers of absolute value at most n^ν in O(n^{1.9992}).
3. `reading_thm22_minplus`: Theorem 22, the (min,+)-product of two n×n integer matrices with entries of absolute
   value at most n^ν in O(n^{2.99942}).
4. `reading_thm22_apsp`: Theorem 22, APSP on directed n-vertex graphs with integer weights of absolute value at most
   n^ν and no negative cycles in O(n^{2.99942}).
5. `reading_cor39_zero`: Corollary 39, the Zero-Weight case only (decide whether some k-clique with one vertex in each
   part of a complete k-partite graph has total edge weight zero), O(n^{k − ε_T⌊k/3⌋}), for every k ≥ 3.

Definitions you must fix and justify: each problem (the instance, its size n, the answer: yes/no for the decision
problems; for the (min,+)-product and APSP what the output is and how it is returned, and what "no negative cycles"
and an absent edge mean); how the input is laid out in memory and how its numbers are written in words; "deterministic
algorithm"; "time" (number of steps); "O(n^r)" (for all n, or for all large n; which constants may depend on ν, on k);
the word size (O(log n): which constant, chosen by whom, before or after ν?); the order of quantifiers (one algorithm
for every ν, or one per ν?); real exponents (0.0017, 1.9992, 2.99942) and n^r for real r. Junk values: n = 0 or 1,
0^r, ℕ subtraction, `⌊·⌋₊`, division by 0: say where each could arise and why it cannot make a claim easier.
Rationals and reals in exponents: write the printed decimals exactly (e.g. `(19992 : ℝ) / 10000`), no decimals in
the module doc.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the machine model, word size, input layout, time and
the output are built.
