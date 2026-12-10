# Blind reading brief: Anthropic's "VP ≠ VNP over every field" (formal-math repository, project vp-vnp)

Committed before any reader runs (run 2026-12-10T1228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
/home/claude/zeta23 or any other clone, not the paper's own Section 3, not on the web). Read only this brief and
`sources/excerpts.txt` in this folder (text of the paper's abstract, the definitions of PERM_m and HC_m, Section 1.1
(Theorem 1.1, Corollary 1.2, Definition 1.3, Theorem 1.4) and Section 1.3 (the model, VP, VNP); its first line says how
the text was made: formulas are flattened, and an overline is lost — "VP" with a bar, the class of Definition 1.3, is
printed as "VP" in two places, which the first line names). No other file of this repository except Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`) for names; no web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-10T1228Z/A/vpvnp/<your letter>/reading.lean`, inside
`namespace ReaderVP<your letter>`, with every definition the claims need written by you from the source and the
standard meaning of the words, and each claim as `theorem … : … := sorry`, as literally as possible:

1. `reading_thm_1_1`: Theorem 1.1 (an absolute c > 0; for every p, zero or prime, an m₀; over every field of
   characteristic p, every m ≥ m₀: every circuit for HC_m, and for PERM_m when p ≠ 2, has more than m^{c (log₂ m)^{1/3}}
   gates).
2. `reading_cor_1_2`: Corollary 1.2 (over every field, VP is a proper subset of VNP).
3. `reading_thm_1_4`: Theorem 1.4, both sentences: the bound of Theorem 1.1 for circuits that approximate HC_m,
   respectively PERM_m (Definition 1.3), and "VNP is not contained in VP-bar over every field".

Definitions you must fix and justify from the source: arithmetic circuit and its size (Section 1.3: a finite list of
polynomials, each a variable, a constant, or the sum or product of two earlier entries, possibly the same one; size =
length, variables and constants count); "a circuit for f" (f is one of the entries? the last?); PERM_m and HC_m (which
indices; "cyclic permutations" = permutations with one cycle through all m points); the field and its characteristic
(which universe the field lives in); a family (f_n) of polynomials and "number of variables", "degree", "bounded by a
polynomial in n"; VP; VNP (the sum over e ∈ {0,1}^{r(n)}, what r may be, how e is substituted); VP-bar and "approximates"
(Laurent series k((ε)), the polynomial f + εg with g's coefficients in k[[ε]], how this is stated coefficientwise);
"proper subset". Say for each choice whether it could make a claim easier than the source means (e.g. a size measure
that is not the list length, constants from a larger ring, a VP with no degree bound, a VNP with an unbounded or
non-polynomial r, a "for all large m" weaker than "m ≥ m₀ for one m₀ per p", a field restricted to one universe) and
why it does not.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source
(`MvPolynomial`, `LaurentSeries`, `PowerSeries`, `CharP`, `Equiv.Perm`, `Equiv.Perm.IsCycle`/`IsCycleOn`, `Real.logb`).
Junk values: `Real.logb 2 m` at m = 0, 1; real powers `x ^ (y : ℝ)` of 0; ℕ subtraction; say what each gives in the bad
case and why it cannot make your statement easier.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how circuits, VP, VNP and VP-bar are built.
