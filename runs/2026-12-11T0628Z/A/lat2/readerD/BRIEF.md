# Blind reading brief, reader D: Corollary 18.2 of "Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP" (Anthropic, November 2026; formal-math repository, project `lattices`, paper 2)

Committed before the reader runs (run 2026-12-11T0628Z, auditor). Why a fourth reader: of the three earlier readings
of this claim, two are settled in Lean as defective, so the claim had one weight-bearing reading. You are reader D,
alone. You have NOT seen, and must not look for, any Lean formalization of this paper or of the other papers of the
project, nor any earlier reading of it (not in /home/claude/ext, /home/claude/zeta or any other clone, not in this
repository's other folders — in particular not `runs/2026-12-11T0028Z/A/lat2/{A,B,C}/` and not
`runs/2026-12-11T0628Z/A/lat2/bridge/` — not on the web). Read only this brief and the source files:

- `runs/2026-12-11T0028Z/A/lat2/sources/excerpt.pdf` (authoritative; open it with the Read tool, `pages` parameter).
  Excerpt page → paper page: 1 → 1 (abstract); 2–3 → 13–14 (Section 1.1: oracles, solvers, the worst-case problems,
  Definition 1.2); 4–5 → 19–20 (Section 2.1: conventions, bit lengths); 8–9 → 76–77 (Theorem C, Corollary 18.2);
  10–11 → 80–81 (Section 19.1: circuits, Definition 19.1). Pages 6–7 and 12 are not needed but you may read them.
- `runs/2026-12-11T0028Z/A/lat2/sources/excerpt.txt`: plain-text extraction for searching only; it garbles exponents,
  roots, fractions and subscripts. Every formula you state must be read from the PDF.

No other file of this repository; Mathlib's source for names (`/home/claude/pin-lat/.lake/packages/mathlib`), searched
with the Grep tool. No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-11T0628Z/A/lat2/readerD/reading.lean`, inside
`namespace ReaderLat2D`, with every definition the claim needs and the claim as `theorem reading_cor_18_2 : … := sorry`
(Corollary 18.2 with its polynomial, the hypotheses on m and γ′, the probability, the time, and its "in particular"
sentence), as literally as possible.

Definitions you must fix and justify: lattices L = BZⁿ for nonsingular rational B, successive minima, approximating the
filtration by minima within a factor (Definition 1.2); GapSVP_γ "in rank n" as Section 1.1 defines it, including what a
correct answer is on every input (read the promise convention exactly as printed); what it means that a circuit solves
GapSVP on the instances of bounded bit length and with what probability; the circuit model of Section 19.1 and
Definition 19.1, advice, and what it means that the algorithm is given the solver "as a circuit"; the algorithm model
(a classical program fixed before the input that may build and run circuits; its time "polynomial in …": which
polynomial, chosen before or after the input), "with probability at least 1 − 2^{−n}" (over what), and the order of
quantifiers (what the constants and the polynomial may depend on).

Model hygiene (each of these has made an earlier reading of some claim in this project vacuous or false, settled in
Lean): an algorithm must be a finite object fixed before the input, not an arbitrary function of it; an encoding must
be self-delimiting where inputs are concatenated; a hypothesis must be satisfiable by some honest object (if no
circuit could ever meet your "solves" condition, the claim says nothing): for each hypothesis of the claim, say in a
comment which object satisfies it. A model so weak that the claim becomes false for reasons the paper does not
intend is a reading error too.

Junk values (log of 0 or 1, ℕ subtraction, division by 0, `Real.sqrt` of a negative number, `sInf` of an empty set,
rpow at 0): say where each could arise and why it cannot make the claim easier.

In a comment block below the code: every ambiguity and your choice.

Check the file compiles: `cd /home/claude/pin-lat && PATH=$HOME/.elan/bin:$PATH flock /tmp/bridge1_slot1.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem; allow at least 10 minutes). Reply with the file path, one line for the theorem,
and one line each on how the algorithm model, circuits and advice, probabilities, time and the input encoding are built.
