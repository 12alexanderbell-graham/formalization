# Blind reading brief: "Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 4)

Committed before any reader runs (run 2026-12-11T0028Z, auditor). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this paper or of the other papers of the project
(not in /home/claude/zeta or any other clone, not in this repository's other folders, not on the web). Read only this
brief and the files in `sources/` of this folder:

- `sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter): pages 1–4 (abstract, Section
  1.1: Definition 1.1, Theorems 1.2 and 1.3, Corollary 1.4, the polynomial-moduli statement, Table 1.1), page 7
  (Section 1.4, the model), page 8 (Section 2.1: Gaussians, widths, statistical distance), pages 36–37 (Definition 8.1,
  Lemma 8.2, Corollary 8.3) and page 40 (Appendix A: the Turing machine conventions). Excerpt pages are numbered 1–9.
- `sources/excerpt.txt`: a plain-text extraction of the same pages, for searching only. **It garbles exponents, roots
  and fractions** (for example it drops the square root in T₀ = ln n + √(k ln ln n)); every formula you state must be
  read from the PDF.

No other file of this repository except Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for
names; no web. Search Mathlib with the Grep tool, not with Bash `grep`.

This is complexity theory over lattices. The claims are about probabilistic algorithms ("probabilistic oracle Turing
machines", Section 1.4 and Appendix A) that are given a stateless oracle for decision LWE and must decide GapSVP, and
about their running time. Mathlib has Turing machines (`Turing.TM0`, `Turing.TM1`, `Turing.TM2`, `Turing.FinTM2`) but
no probabilistic oracle machine, no LWE, no GapSVP and no encryption scheme. Define what you need yourself, and say
exactly what each choice changes. A model in which something is unrealistically strong (one step that does unbounded
arithmetic or reads the whole input, an oracle answer that depends on earlier answers or reveals more than accept or
reject, random bits that are not independent and uniform, real numbers stored exactly in one cell, a time measure that
ignores the input's bit length or the oracle query's length) could make a claim easier, and must be excluded. A model
so weak that a claim becomes false for reasons the paper does not intend (no way to read the input, no way to write a
query) is a reading error too: say why yours is neither.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T0028Z/A/lat4/<your letter>/reading.lean`, inside
`namespace ReaderLat4<your letter>`, with every definition the claims need, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_thm_1_2`: Theorem 1.2 (the decision between λ₁(L) ≤ d and λ₁(L) > C √k n T₀ (T₀/α)^{1/k} d with
   T₀ = ln n + √(k ln ln n), in the time printed there).
2. `reading_thm_1_3`: Theorem 1.3 (the same for ndmin, with its own T₀, factor and time).
3. `reading_cor_1_4a`: Corollary 1.4, part (a) (k fixed).
4. `reading_cor_1_4b`: Corollary 1.4, part (b) (k the largest integer with ⌈log₂ n⌉^k ≤ n^{c₀}).
5. `reading_cor_8_3`: Corollary 8.3 (polynomial moduli).

Definitions you must fix and justify:
- Lattices: a lattice L ⊂ ℚⁿ of rank n given by a basis; λ₁(L); the normalized determinant nd(U) = det(U)^{1/rk U}
  of a sublattice U ≠ 0 (det from the Gram matrix of a basis) and ndmin(L), the minimum over sublattices of all ranks.
- GapSVP in rank n within γ (Definition 1.1(b)): its inputs (basis, rational d > 0), its promise, what "decides" and
  "solves" mean (probability at least 2/3 for every input satisfying the promise; what happens off the promise).
- LWE_{n′,m,q,α} (Definition 1.1(c)): the two distributions on m pairs in ℤ_q^{n′} × ℤ_q; the rounded continuous
  Gaussian of width αq (density ∝ exp(−πx²/(αq)²), rounded to the nearest integer: say how ties are rounded and why it
  does not matter); the uniform distribution.
- Stateless oracle and its advantage (Definition 1.1(d)); how a machine queries it, and that each answer is an
  independent coin with the query's acceptance probability.
- The machine: probabilistic oracle Turing machine with a tape of independent uniform random bits and a query tape; an
  oracle call is one step (Appendix A); the input encoding (integers in binary, rationals as fractions, α given by the
  rational α²); the bit length of the input; the probability that the machine outputs the right answer (over its random
  bits and the oracle's coins); its running time (worst case over random bits and oracle answers, or something else:
  choose, and justify).
- "In time T, times a polynomial in the bit length of the input": which polynomial, chosen before or after the instance.
- Regev's scheme and IND-CPA adversaries (Definition 8.1), "probabilistic polynomial-time adversary", its advantage, and
  "advantage at least n^{−c} for infinitely many n"; "for all but finitely many of these n".
- Corollary 8.3's hypotheses: "computed from n in polynomial time", "for all sufficiently large n", and n′ = (kn + 3)n.
- The order of quantifiers in every claim: what C may depend on (the text says which), whether one algorithm serves all
  n, k, m, p, q, α, whether the oracle is quantified inside or outside the probability.
- Real and natural-number details: ln, log₂, ⌈·⌉, n^{1/k}, (·)^{1/k} for reals, 2^{n/2} for odd n, √k. Junk values: n
  small, log of 0 or 1, ℕ subtraction, division by 0, `Real.log` of a negative number, `Real.sqrt` of a negative number,
  `x ^ (1/k)` with natural-number division: say where each could arise and why it cannot make a claim easier.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the machine model, the oracle, the probabilities,
time and the input encoding are built.
