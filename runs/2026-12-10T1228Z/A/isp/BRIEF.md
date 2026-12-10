# Blind reading brief: Anthropic's "A counterexample to the invariant subspace problem on ℓ²" (formal-math repository, project isp-hilbert-spaces, 2026-12-02)

Committed before any reader runs (run 2026-12-10T1228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
/home/claude/zeta23 or any other clone, not on the web). Read only this brief and `sources/excerpts.tex` in this folder
(verbatim: the paper's abstract and its introduction up to Theorem 1.1 and the sentence after it; its first line names
the file, sha256 prefix and line ranges). No other file of this repository except Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`) for names; no web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-10T1228Z/A/isp/<your letter>/reading.lean`, inside
`namespace ReaderISP<your letter>`, with every definition the claims need written by you from the source and the
standard meaning of the words, and each claim as `theorem … : … := sorry`, as literally as possible:

1. `reading_main`: Theorem 1.1 — there is a bounded operator T on ℓ² (= ℓ²(ℕ, ℂ)) whose only closed invariant subspaces
   are {0} and ℓ².
2. `reading_isp_negative`: the negative answer to the invariant subspace problem as the introduction's first sentence
   poses it (write the problem as a `def` (a `Prop`) and the claim as its negation).
3. `reading_norm`: the operator of Theorem 1.1 can be taken with ‖T‖ ≤ 1 (the sentence after the theorem), together with
   the conclusion of Theorem 1.1.

Definitions you must fix and justify: ℓ² (which Mathlib type; complex scalars); "bounded operator" (continuous linear
map? over ℂ?); "subspace" (linear subspace over ℂ; closed in which topology); "invariant" (T(M) ⊆ M); {0} and the whole
space; "separable", "infinite-dimensional", "Hilbert space" for item 2 (which universe or type the space lives in, and
how the space is given: a type with which instances). Say for each choice whether it could make a claim easier than the
source means (e.g. real scalars, non-closed subspaces, invariance under T and T* both, a finite-dimensional or
non-separable space, a Hilbert space in a restricted universe) and why it does not.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how ℓ², the operator and the subspaces are built.
