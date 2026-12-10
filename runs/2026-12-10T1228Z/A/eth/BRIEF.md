# Blind reading brief: Anthropic's "A 2^{o(n)} time algorithm for 3-SAT" (formal-math repository, project eth)

Committed before any reader runs (run 2026-12-10T1228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
/home/claude/zeta23, /home/claude/openai-math or any other clone, not on the web). Read only this brief and
`sources/excerpts.txt` in this folder (text of the abstract, the introduction's statement of ETH and Theorem 1, and
Section 2's notation and Theorem 2; formulas are flattened by the text extraction: display (1) is
2^{O(min{k²·n·log log n/√(log n), k·m/√(log m)})}, the square roots over log n and log m). No other file of this
repository except Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`) for names; no web.

This is complexity theory: the claim is about algorithms and running time. The paper measures time "in the word RAM
model". Mathlib has Turing machine models (`Mathlib/Computability/TuringMachine.lean`, `TMComputable.lean`: `Turing.TM0`,
`TM1`, `TM2`, `Turing.FinTM2`, `Turing.TM2ComputableInTime`, …) and no word RAM. State the claims with the model of
computation you judge most faithful (you may define a machine model yourself, or use Mathlib's), and say exactly what
your choice changes: a model in which some operation is unrealistically strong (unbounded arithmetic in one step, an
infinite alphabet or state set, reading the whole input in one step, a step that runs an unbounded loop) could make
"runs in time T" easier, and must be excluded.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-10T1228Z/A/eth/<your letter>/reading.lean`, inside
`namespace ReaderETH<your letter>`, with every definition the claims need, and each claim as `theorem … : … := sorry`,
as literally as possible:

1. `reading_eth_false`: the negation of ETH as the introduction states it ("there is a constant δ > 0 such that 3-SAT
   cannot be solved in O(2^{δn}) time"). Write ETH as a `def` (a `Prop`) and the claim as its negation.
2. `reading_thm_2`: Theorem 2 (for every δ > 0 a deterministic algorithm counts the satisfying assignments of a 3-CNF
   on n variables, with any number of clauses, in time O(2^{δn})).
3. `reading_thm_1`: Theorem 1 (one deterministic algorithm, given a k-CNF with m clauses in which n variables occur,
   counts the satisfying assignments of these n variables in time (1), the O(·) an absolute constant).

Definitions you must fix and justify: literal, clause, k-CNF (a SET of clauses: no clause repeated; clauses of at most
k literals), "a formula on n variables" vs "in which n variables occur"; satisfying assignment and the count; how a
formula is given to the machine (the input encoding and its length, which can be up to polynomial in n for fixed k);
deterministic algorithm, time, "O(2^{δn})" (for all n, or all large n; constants depending on δ and k?), and the
output (a decision for ETH; a number, in which representation, for Theorems 1 and 2); the order of quantifiers (one
algorithm for all k in Theorem 1? the constant before k?). Junk values: log₂ of 0 and 1, √ of 0, division by 0, ℕ
subtraction, `⌊·⌋₊` of negatives: say where each could arise and why it cannot make a claim easier (e.g. a bound that
becomes 0 or 1 steps for small n or m).

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; timeout of at least 10 minutes). Reply
with the file path, one line per theorem, and one line saying how the machine model, time, the encoding and the output
are built.
