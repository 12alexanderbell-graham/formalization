# Blind reading brief: "A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 3)

Committed before any reader runs (run 2026-12-11T0028Z, auditor). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this paper or of the other papers of the project
(not in /home/claude/zeta or any other clone, not in this repository's other folders, not on the web). Read only this
brief and the files in `sources/` of this folder:

- `sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter). Excerpt page → paper page:
  1 → 1 (abstract); 2–4 → 9–11 (index of notation); 5–17 → 12–24 (Preliminaries, Sections 1–4: lattices, problems
  and Gaussian masses; circuits, unitary implementations, coherent calls, decoders and the quantum step; LWE and
  Kannan's embedding; reductions from worst-case lattice problems); 18 → 25 (Theorem A and the paragraph before it);
  19–20 → 53–54 (Theorems B and C).
- `sources/excerpt.txt`: a plain-text extraction of the same pages, for searching only. **It garbles exponents, roots,
  fractions and subscripts**; every formula you state must be read from the PDF.

No other file of this repository except Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for
names; no web. Search Mathlib with the Grep tool, not with Bash `grep`.

The claims are about quantum algorithms (classical algorithms that generate quantum circuits, run them and read the
outcomes, Section 2.1 of the paper) that are given a distinguisher or solver *as a circuit without quantum advice* and
may use it *coherently* (Definition 2.1), and about classical algorithms; and about their success probability, number
of calls and running time. Mathlib has matrices, unitary groups and Turing machines but no quantum circuit model, no
lattice problems (SIVP, LWE) and no discrete Gaussians. Define what you need yourself, and say exactly what each choice
changes. A model in which something is unrealistically strong (a gate set that is not finite, exact arbitrary
unitaries for free, measurement outcomes that can be post-selected, a call to the given circuit that reveals more than
the circuit computes, a time measure that ignores circuit size or bit lengths, quantum advice) could make a claim
easier, and must be excluded. A model so weak that a claim becomes false for reasons the paper does not intend is a
reading error too: say why yours is neither.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T0028Z/A/lat3/<your letter>/reading.lean`, inside
`namespace ReaderLat3<your letter>`, with every definition the claims need, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_thm_A`: Theorem A (short dual vectors from a distinguisher: the norm bound, the probability 1/2, the bound
   on the number of coherent calls and on the running time, and that both bounds hold for every distinguisher with p
   bits of precision, whatever its advantage).
2. `reading_thm_B`: Theorem B (quantum reduction from approximate SIVP to LWE), for both a δ-solver and a
   δ-distinguisher; the hypotheses αq ≥ Q and the bound on the rank n as printed; probability 1 − 2^{−n}; the
   approximation factor; the running time for fixed ξ.
3. `reading_thm_C`: Theorem C (reduction from search LWE to approximate SIVP with the solution of SIVP_γ as a
   trapdoor): every hypothesis as printed (including the truncation of the b_i and the conditional independence), and
   the failure probability ε + 2^{−N/8}.

Definitions you must fix and justify:
- Lattices L = BZⁿ with B ∈ ℚ^{n×n} invertible, the dual L*, norms; the q-ary lattice Λ⊥(A); SIVP_γ in rank n (what an
  instance and a solution are, and what "solves with probability at least …" means: for every instance?).
- Gaussian noise of width τ modulo L, a distinguisher with p bits of precision and its advantage at width τ (Theorem A
  and the text before it); δ-solvers and δ-distinguishers for LWE_{k,m,q,α} (Sections 3–4); the LWE distribution and
  its error distribution as the paper defines it; an instance "with an arbitrary secret"; truncation of b_i to binary
  digits.
- The circuit model of Section 2.1: gate set, size, input and output registers, measurements, D° (D without its
  measurements), unitary implementation, coherent call; what a quantum algorithm is and how its running time and its
  number of calls are counted; how the algorithm is "given" the circuit (as a description it can copy and invert).
- Running time "polynomial in n, m, 1/δ, ℓ_q, the size of the circuit and the bit lengths of …": which polynomial,
  chosen before or after the instance; "for fixed ξ".
- The order of quantifiers in every claim: what C may depend on (the text says which), whether one algorithm serves
  all inputs, where the distinguisher and the instance are quantified relative to the probability.
- Real and natural-number details: logarithms (base 2 or e, as printed), √, ℓ_δ = ln(nm/δ), q = 2^{ℓ_q}, the bound on n
  with ξ, `⌊·⌋`, the condition "conditionally independent of the errors given A". Junk values: log of 0 or 1, ℕ
  subtraction, division by 0, `Real.sqrt` of a negative number: say where each could arise and why it cannot make a
  claim easier.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the circuit model, coherent calls, probabilities,
time and the input encoding are built.
