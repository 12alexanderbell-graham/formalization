# Blind reading brief: target O, family 186 (O85), Theorem 1.2 `thm:variance` (OpenAI release, "A Sharp Threshold Bound for Monotone Graph Properties")

Committed before any reader runs (run 2026-12-09T2228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
Why this reading exists: the sampled re-audit of this run found that the manuscript's second numbered theorem of the
introduction has no blind reading, no comparator challenge, and no line in the verdict row or in OpenAI's scope
document 186. This brief reads it so it can be closed or shown open.

You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release, not in `/home/claude/oai-math`). Read only this brief and `sources/excerpts.tex` in this folder
(verbatim TeX lines 1-11 and 63-80 of the introduction; its first line names the file, sha256 prefix and line ranges).
`\Var_p` is the variance under the product measure with edge probability p. No other file of this repository except
Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for names; no web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-09T2228Z/O/variance/<your letter>/reading.lean`,
inside `namespace ReaderV<your letter>` (`ReaderVA`, `ReaderVB`, `ReaderVC`), with every definition the claim needs
written by you from the source, and the claim as `theorem reading_variance : … := sorry`, as literally as possible:
for every integer n ≥ 2, every Boolean function f on {0,1}^{E_n} invariant under vertex permutations, and every
0 < p < 1, Var_p(f) ≤ 2^17/(log n)^2 · I_p(f).

Definitions you must fix and justify from the source: E_n (the 2-element subsets of [n]); configurations x ∈ {0,1}^{E_n};
the action of a vertex permutation on configurations and "invariant under vertex permutations"; the product measure
μ_p (write it as a finite sum with explicit weights, or with Mathlib measures: say which and why); Var_p(f) of the
0/1-valued function; x_{e←b}; the pivotal influence I_{e,p}(f) = Pr_p(f(x_{e←1}) ≠ f(x_{e←0})) (the probability over
"all coordinates other than e": say how your definition handles coordinate e itself and why the value is the same);
I_p(f); natural log. Say whether "Boolean function" is valued in Bool, in {0,1} ⊆ ℝ, or a set, and why the choice does
not change the claim. Avoid junk values (division by zero at log n, ℕ subtraction, `Real.log` of nonpositive numbers):
say what each returns in the bad case and why the claim's range avoids it.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source with
the Grep tool, not Bash grep.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && timeout 900 lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem). Reply with the file path, the theorem's statement in one line, and one line per
definition choice that could change the claim.
