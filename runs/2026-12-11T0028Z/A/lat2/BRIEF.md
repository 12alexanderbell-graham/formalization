# Blind reading brief: "Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 2)

Committed before any reader runs (run 2026-12-11T0028Z, auditor). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this paper or of the other papers of the project
(not in /home/claude/zeta or any other clone, not in this repository's other folders, not on the web). Read only this
brief and the files in `sources/` of this folder:

- `sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter). Excerpt page → paper page:
  1 → 1 (abstract); 2–3 → 13–14 (Section 1.1: oracles, solvers, SIS and the worst-case problems, Definition 1.2,
  smoothing parameter; Section 1.2: Theorem A); 4–5 → 19–20 (Section 2.1: conventions, bit lengths); 6–7 → 55–56
  (Definitions 12.1, 12.2, Theorem B); 8–9 → 76–77 (LWE in Part 3, Theorem C, Corollary 18.2); 10–11 → 80–81
  (Section 19.1: circuits, Definition 19.1); 12 → 86 (Definition 20.1: LWE, solver, distinguisher).
- `sources/excerpt.txt`: a plain-text extraction of the same pages, for searching only. **It garbles exponents, roots,
  fractions and subscripts**; every formula you state must be read from the PDF. This brief deliberately restates no
  formula: the PDF is the only source of every bound.

No other file of this repository except Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for
names; no web. Search Mathlib with the Grep tool, not with Bash `grep`.

The claims are about classical probabilistic algorithms with access to an oracle (Section 1.1: stateless, a query is
one step, answers read up to a bit length) and quantum algorithms that are given a solver or distinguisher as a
circuit, with copies of its advice, and about their success probability and running time. Mathlib has matrices,
`Submodule.span`, Turing machines and measure-theoretic probability, but no lattice problems (SIS, SVP, SIVP, CVP,
GapSVP, Hermite-SVP, LWE), no smoothing parameter, no Haar measure on lattices and no quantum circuit model. Define
what you need yourself, and say exactly what each choice changes. A model in which something is unrealistically strong
(an algorithm that is an arbitrary function of its input rather than a finite program fixed before the input, a step
that does unbounded arithmetic, exact real numbers stored for free, an oracle answer that depends on earlier queries or
reveals more than the problem allows, post-selection, a time measure that ignores bit lengths or circuit size) could
make a claim easier, and must be excluded. A model so weak that a claim becomes false for reasons the paper does not
intend is a reading error too: say why yours is neither.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T0028Z/A/lat2/<your letter>/reading.lean`, inside
`namespace ReaderLat2<your letter>`, with every definition the claims need, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_thm_A_a`: Theorem A, the first algorithm (part (a), both of its conclusions, and its running time).
2. `reading_thm_A_b`: Theorem A, the second algorithm (part (b) and its running time).
3. `reading_thm_B_a`: Theorem B(a), including the statement on non-adaptive queries.
4. `reading_thm_B_b`: Theorem B(b).
5. `reading_thm_B_c`: Theorem B(c).
6. `reading_thm_C`: Theorem C (both the δ-solver and the δ-distinguisher case; the conclusion for every sublattice;
   the running time and the number of copies of the advice).
7. `reading_cor_18_2`: Corollary 18.2 (with its polynomial ϕ, the hypotheses on m and γ′, and the time).

Definitions you must fix and justify:
- Lattices L = BZⁿ for nonsingular B ∈ ℚ^{n×n}, sublattices, span, successive minima, the dual, the smoothing
  parameter η_ε, the filtration by minima and what it means that vectors approximate it within γ (Definition 1.2);
  normalized determinant nd as the paper uses it in Definition 12.1.
- SIS_{n,m,q,β} and its random instances (Definition 1.1); SIVP_γ, SVP_γ, CVP_γ, GapSVP_γ "in rank n" (Section 1.1);
  HSVP_g and HSVP±_g (Definition 12.1); the distribution W_n and how its instances are given (Definition 12.2);
  LWE_{k,m,q,α}, δ-solvers and δ-distinguishers (Definition 20.1 and the paragraph before Theorem C).
- Oracles and solvers as Section 1.1 defines them (stateless, randomized, unrestricted time, one step per query, the
  success probability of an oracle on a distribution of instances; "a solver … with probability at least 2/3"); how
  an algorithm reads an answer; non-adaptive queries.
- The circuit model of Section 19.1 and Definition 19.1, quantum advice and copies of it, and what it means that the
  algorithm is given a solver "as a circuit".
- The algorithm model: what a classical probabilistic algorithm and a quantum algorithm are, their running time
  ("polynomial in …": which polynomial, chosen before or after the input), "with probability at least 1 − 2^{−n}"
  (over what), and the order of quantifiers in every claim (what C or ϕ may depend on; one algorithm for all inputs;
  where the oracle is quantified relative to the probability).
- Real and natural-number details: log as the paper fixes it in Section 2.1 (check), ln, √, rational parameters, β with
  β² ∈ ℤ, ε defined from δ, n, m and C as printed. Junk values: log of 0 or 1, ℕ subtraction, division by 0,
  `Real.sqrt` of a negative number, `sInf` of an empty set: say where each could arise and why it cannot make a claim
  easier.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the algorithm model, oracles, circuits and advice,
probabilities, time and the input encoding are built.
