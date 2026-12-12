# Blind reading brief, reader G: Theorem C of "A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 3)

Committed before the reader runs (run 2026-12-11T2228Z; the reader E brief of run 2026-12-11T1828Z with paths and letter changed). Why a seventh reader: of the four earlier readings of this
claim, reader C's was settled in Lean as defective in run 2026-12-11T0228Z, a referee judged readers A and B
defective, and reader D's leaves its machine undefined and reader E did not finish (run 2026-12-11T1828Z); one reading (reader F, run 2026-12-11T2228Z) is weight-bearing and a second, independent one from another model is wanted. You are reader G, alone. You have NOT
seen, and must not look for, any Lean formalization of this paper or of the other papers of the project, nor any
earlier reading or referee report of it (not in /home/claude/zeta or any other clone, not in this repository's other
folders — in particular not `runs/2026-12-11T0028Z/A/lat3/{A,B,C}/`, not `runs/2026-12-11T1028Z/`, not
`runs/2026-12-11T1828Z/A/lat3/C3/`, not `runs/2026-12-11T1828Z/A/lat3/readerD/` except this brief's sibling you are not given — not on the web). Read only this brief and the source files:

- `runs/2026-12-11T0028Z/A/lat3/sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter).
  Excerpt page → paper page: 1 → 1 (abstract); 2–4 → 9–11 (index of notation); 5–17 → 12–24 (Preliminaries, Sections
  1–4: conventions, lattices, problems and Gaussian masses; circuits and algorithms; LWE; reductions); 19–20 → 53–54
  (Theorems B and C).
- `runs/2026-12-11T0028Z/A/lat3/sources/excerpt.txt`: plain-text extraction for searching only; it garbles exponents,
  roots, fractions and subscripts. Every formula you state must be read from the PDF.

No other file of this repository; Mathlib's source for names (`/home/claude/pin-lat/.lake/packages/mathlib`), searched
with the Grep tool. No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T2228Z/A/lat3/readerG/reading.lean`, inside
`namespace ReaderLat3G`, with every definition the claim needs and the claim as `theorem reading_thm_C : … := sorry`
(Theorem C: every hypothesis as printed, including the truncation of the b_i and the conditional independence; the
algorithm, its running time, and the failure probability ε + 2^{−N/8}), as literally as possible.

Definitions you must fix and justify: the q-ary lattice Λ⊥(A) and SIVP_γ (what a solution is); the LWE instance with
an arbitrary secret and its error distribution as the paper defines it; truncation of the b_i to binary digits; what
"the algorithm is given the instance and z_1, …, z_N" means, and the input it receives; a classical polynomial-time
algorithm (a finite object fixed before the input; its time measured how, and polynomial in what, according to the
paper's conventions); "except with probability … over the instance and z_1, …, z_N" (over what space, with what joint
law, and what "conditionally independent of the errors given A" means); the order of quantifiers (what C may depend
on, whether one algorithm serves all inputs).

Model hygiene (each of these has made an earlier reading of some claim in this project vacuous or false): an algorithm
must be a finite object fixed before the input, not an arbitrary function of it; an encoding must be self-delimiting
where inputs are concatenated; a hypothesis must be satisfiable by some honest object: for each hypothesis of the
claim, say in a comment which object satisfies it. A model so weak that the claim becomes false for reasons the paper
does not intend is a reading error too, and so is a model or encoding that makes the claim stronger than printed.

Every object of the claim is defined in the file: no `opaque`, no `axiom`, no `constant`. The machine is a concrete,
defined model of computation (yours to choose and justify), so that the claim has one meaning. Sizes and running time
are measured on the input as the paper's own conventions write it: find the convention on bit lengths in the
Preliminaries and quote it (page) in your comments.

Junk values (log of 0 or 1, ℕ subtraction, division by 0, `Real.sqrt` of a negative number, `sInf` of an empty set,
rpow at 0): say where each could arise and why it cannot make the claim easier.

In a comment block below the code: every ambiguity and your choice.

Check the file compiles: `cd /home/claude/pin-lat && PATH=$HOME/.elan/bin:$PATH flock /tmp/readerG3.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem; allow at least 10 minutes). Reply with the file path, one line for the theorem, and
one line each on how the algorithm model, probabilities, time and the input encoding are built.
