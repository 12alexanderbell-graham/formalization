# Blind reading brief: "Galactic quasi-polynomial quantum algorithms for integral and module lattices" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 1), Part 1 headline claims

Committed before any reader runs (run 2026-12-11T0028Z, auditor). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this paper or of the other papers of the project
(not in /home/claude/zeta or any other clone, not in this repository's other folders, not on the web). Read only this
brief and the files in `sources/` of this folder:

- `sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter). Excerpt page → paper page:
  1 → 1 (abstract); 2–4 → 3–5 (Overview: summary, conventions); 5–8 → 14–17 (Section 1.1: the function T(m, β),
  Theorem 1.1, Definitions 1.2 and 1.3, Theorem 1.4, Corollary 1.5, Remark 1.6); 9 → 247 (Appendix A.1, the
  representation of lattices); 10–12 → 250–252 (Appendix A.3: Definition A.8, circuits, algorithms, steps, qubits,
  Las Vegas algorithms; Fact A.10).
- `sources/excerpt.txt`: a plain-text extraction of the same pages, for searching only. **It garbles exponents,
  fractions and subscripts** (for example the exponent of T(m, β) and the fraction in "norm at most ½m"); every
  formula you state must be read from the PDF.

No other file of this repository except Mathlib's source (`/home/claude/formalization/.lake/packages/mathlib`) for
names; no web. Search Mathlib with the Grep tool, not with Bash `grep`.

The claims are about quantum algorithms whose steps are bit operations, quantum gates and measurements (Definition
A.8), their expected number of steps (Las Vegas) or their worst-case number of steps, their number of qubits, and the
distributions of their outputs, on lattices with rational (here integral) forms given by Gram matrices. Mathlib has
matrices, `Matrix.PosDef`, `GL`, Turing machines and measure-theoretic probability but no quantum algorithm model and
no discrete Gaussians. Define what you need yourself, and say exactly what each choice changes. A model in which
something is unrealistically strong (a gate set that is not finite, exact arbitrary unitaries or real numbers for
free, post-selection, quantum random access to memory, which Appendix A.3 excludes, a step count that ignores bit
operations, an "expected" count that is really a best case) could make a claim easier, and must be excluded. A model
so weak that a claim becomes false for reasons the paper does not intend is a reading error too: say why yours is
neither.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T0028Z/A/lat1/<your letter>/reading.lean`, inside
`namespace ReaderLat1<your letter>`, with every definition the claims need, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_thm_1_1`: Theorem 1.1 (rotations of Zᵐ: U ∈ GL_m(ℤ) with UᵀGU = I; Las Vegas; expected steps and
   qubits at most T(m, β)).
2. `reading_thm_1_4a`: Theorem 1.4(a) (short dual vectors: a full-rank set in Λ♯ of norm at most the printed bound).
3. `reading_thm_1_4b`: Theorem 1.4(b) (decoding up to the printed distance, probability at least 1 − ε, 'none').
4. `reading_thm_1_4c`: Theorem 1.4(c) (Gaussian sampling within statistical distance ε of D_{Λ♯,√Σ,c} under
   (Width)).
5. `reading_thm_1_4d`: Theorem 1.4(d) (unimodular summands).
6. `reading_cor_1_5`: Corollary 1.5, both parts, including "conditionally on χ and on all previous executions of A₁".

Definitions you must fix and justify:
- Lattices, forms, Gram matrices, the dual Λ♯, integral and unimodular lattices, full-rank sets and their norm,
  orthogonal and unimodular summands, indecomposability (Definition 1.2); how a lattice and vectors of ΛQ and of Λ♯
  are given to and returned by an algorithm (Appendix A.1; Corollary 1.5(b) says how y is represented).
- Discrete Gaussians D_{Λ♯,√Σ,c} (Definition 1.3), Tr Σ⁻¹, ‖Σ⁻¹‖, condition (Width), statistical distance.
- The algorithm model (Definition A.8): gate set, measurements, classical control, steps, qubits, the expected
  number of steps of a Las Vegas algorithm (over what randomness; what a Las Vegas algorithm may output when it
  fails), worst-case step bounds "in at most T steps".
- T(m, β) (equation (1.1)) and the constant C_T: "a fixed absolute constant" — where is it quantified? β as an upper
  bound for the bit length of the input: is the claim for every β ≥ 2 that bounds it?
- The order of quantifiers in every claim: one algorithm for all m, β, Λ, ε, Σ, c? Where is the input quantified
  relative to the probability and the expectation?
- Real and natural-number details: log = log₂ and ln as the paper fixes them, m^{4 log m + 4 log log 4m}, ½m, the
  norm of a vector as b(y, y)^{1/2}, rational ε ∈ (0, ½]. Junk values: m = 1 (log 1 = 0, log log 4 = 1), `Real.log`
  of values ≤ 1, ℕ subtraction, division by 0, `Real.sqrt` of a negative number: say where each could arise and why
  it cannot make a claim easier.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the algorithm model, steps and qubits, the
expectation, the probabilities and the input encoding are built.
