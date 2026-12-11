NO DEFECT FOUND (reader D, Corollary 18.2, `reading.lean` as compiled into `Readings/Lat2D`; identical by `diff`).

Referee: hostile, about 30 minutes. Paper excerpt pages 2-5 and 8-11 read from the PDF. All line numbers refer to
`runs/2026-12-11T0628Z/A/lat2/readerD/reading.lean`. Lean scratch: `RefDN.lean`, saved next to this report. It
compiles (`compile1.sh Scratch.RefDN`, exit 0) with no `sorry`; every theorem uses only the standard axioms.

## 1. Vacuity: each hypothesis of `reading_cor_18_2` (l.383-399)

* **`Hyp` (l.355-357): satisfiable, proved in Lean.** `RefDN.hyp_2_50_1 : Hyp 2 50 1`. Exact argument:
  `0.2·√50 = √2`, `(7·50^{3/2})^{2/50} = (1750√2)^{1/25}`, and `1750√2 ≤ √2^25 = 4096√2`. Numerically, for
  γ′ = 1 the least admissible m is 50, 58, 67, 76, 85, … for n = 2, 3, 4, 5, 6, …, so the hypothesis holds for every
  n ≥ 2 (m ≈ 8n). For the "in particular" clause (l.392-394), m = Kc·n with Kc = max(25, 4c+20) satisfies Hyp for
  γ′ ≤ n^c (checked for c ∈ {0, 1, 5, 10}, n up to 10^5; the asymptotics need Kc > 2c+3). So that clause is not
  vacuous and does not ask for something impossible. `0.2` and `1.1` are exact rationals in ℝ (OfScientific).
* **`SolvesGapSVP` (l.226-232): not vacuous.** The earlier defect is absent. `GapSVPCorrect` (l.70-71) makes
  YES correct iff λ₁ ≤ γd and NO correct iff d < λ₁, which is Section 1.1 as printed (p.13).
  - `RefDN.gap_both_correct`: on a gap instance (d < λ₁ ≤ γd) both answers are correct.
  - `RefDN.honest_answer_correct`: for γ ≥ 1 and d > 0, the answer `decide (λ₁ ≤ d)` is always correct.

  The requirement is that the probability mass on correct answers is at least 2/3. The reader's honest witness
  (l.505-509) works. `encInstance` is prefix-free (l.18-38, 75), so padded inputs on an input register of length
  b are distinct. A lookup circuit of NOT/CNOT/Toffoli gates qualifies: copy input bits by CNOT with the input as
  control, then apply NOT to the ancilla only, so `IsControl` holds for the input qubits (CNOT position 0, Toffoli
  positions 0 and 1). It has no measurements, one output qubit and is correct with probability 1. `outReg.length = 1`
  rules out the "no output qubits" junk. `lam1` (l.54-58) is the true λ₁ for nonsingular B: the set is upward
  closed, nonempty, contains λ₁ itself and is bounded below by 0.
* **`C.WellFormed` (l.158-165): Hadamard-compatible, no trap.** The control condition only constrains gates that
  touch input qubits or already-measured qubits. A Hadamard on an ancilla is unconstrained. The extra bans (no
  measuring an input qubit, no second measurement of a qubit, l.164-165) remove only measurements that do nothing:
  input and measured qubits are afterwards only controls, so their measurement outcome is fixed. Removing those
  measurements preserves the output distribution and lowers `size`, so no solver is lost.
* **`GateSetOK` (l.345-349): satisfiable by `[H, NOT, CNOT, Toffoli, T, T†]`.**
  - Inverse closure (l.348) needs `⟨arity, matᴴ⟩` to be literally a member. Proved in Lean for the four required
    gates: `RefDN.hadamard_selfadj`, `not_selfadj`, `cnot_selfadj` and `toffoli_selfadj` give `⟨g.arity,
    g.matᴴ⟩ = g` as `Gate` terms. For T, take T† := ⟨1, T.matᴴ⟩; then `(T†)ᴴ = T` by `conjTranspose_conjTranspose`.
  - `Universal` (l.324-329): the phase `c` is chosen before `∀ x y`, which is correct. The approximation is
    entrywise; with H, T and CNOT on k = 2 it reduces to the standard density of Clifford+T in U(4) up to phase.
    Not proved in Lean, but it is a classical theorem and no Lean-level quirk interferes: a malformed op is the
    identity, and the qubits used are those below k.
  - `EntriesComputable` (l.334-341): a time bound polynomial in j alone is enough. The g, x and y in the input
    range over a fixed finite set, and j is given in binary. The output pair `encRat a ++ encRat b` (lowest
    terms) can be produced from dyadic approximations of 1/√2 by a 2-stack machine in poly(j) time.
  - No junk `∀ br ∈ []`: `RefDN.runProg_ne_nil` proves that the branch list is never empty. So neither the
    `∀ br ∈ runProg …` clause in `EntriesComputable` nor `HaltsWithin` can hold vacuously.
* **`B.det ≠ 0`**: B = 1 satisfies it.
* **The bit bound `φ.eval (m + |γ′|)` (l.387)**: φ is existential. A larger φ only strengthens the hypothesis
  on C, so it cannot make the claim easier.

## 2. Is the claim false for reasons the paper does not intend?

* **Time counts C only through `C.size` (l.390, 153), but the algorithm reads `encCircuit C` (l.239-240).**
  Harmless, because `WellFormed` bounds the encoding:
  - every qubit index is below `nq` (l.159-161, 165), and `inReg` and `outReg` have no duplicates, so each has
    at most `nq` entries;
  - every gate index g satisfies `G[g]? = some _`, so g < |G|, and arities are bounded by the fixed G.

  So |encCircuit C| = O(size·log size). Running C on fresh qubits addressed by stack heights (l.285-290) costs
  poly(size·#runs) steps, because each address costs O(index) moves.
* **Output must be exactly `encMat V` (l.366).** Achievable: `encRat` is canonical (lowest terms), and the
  algorithm pushes the bits in reverse onto stack 1.
* **`HaltsWithin` (l.309-310)** excludes branches with zero state (`br.2 ≠ 0`), so probability-zero branches
  are not required to halt. The reading is strict: every run of positive probability must halt within the bound.
  This matches the paper's per-run notion of time (§19.1 p.81 "in its running time…", Fact 19.2 "in every run …
  takes at most t₀ steps"). Algorithms with only an expected-time bound (unbounded rejection loops) would need
  truncation. I do not count this as a defect.
* **Probability taken at exactly time T (l.303-306).** Harmless: halted branches stay unchanged (`stepBranch`
  `none => [br]`, l.278), so the sum at time T counts every run that halted by T.
* **Model strength.** A finite program over stacks (two or more stacks simulate a TM) plus gates of G, Hadamard
  and measurement is enough. Exactly uniform random bits come from a Hadamard and a measurement. M is chosen
  after G, so it can hard-code the inverse table and a Solovay–Kitaev net. The paper's coherent calls (D° and its
  inverse) are buildable from `encCircuit C` together with inverse closure. I found nothing the paper's algorithm
  needs that the model forbids.
* **`GoodOutput` / `ApproxFiltration` (l.62-65, 365-366)** follow Definition 1.2 exactly. They are monotone in
  γ, so the "in particular" clause follows from the main clause plus arithmetic:
  √(m log m) ≤ C·√(n log n) when m ≤ Kc·n.

## 3. Agreement with the paper (p.77)

* **Quantifier order.** `∀ G, GateSetOK G → ∃ φ M p K, ∀ n m γ′, Hyp → ∀ C, Solves → ∀ B, …` (l.384-391).
  "There are a polynomial φ and a quantum algorithm" comes first, and the time polynomial and the O-constant
  come with the algorithm, before the input. Correct. φ, M, p and K may depend on the gate set. The paper fixes
  the gate set once (§19.1), so that is legitimate.
* **"In particular".** The order is `∀ c, ∃ Kc Kc′, ∀ n γ′, γ′ ≤ n^c → ∃ m ≤ Kc·n, Hyp ∧ …`, with the same
  φ, M and p and the factor `Kc′ n^{3/2} √(log n) γ′`. This is a faithful reading of "one can take m = O_c(n)".
  Letting m depend on γ′ is slightly weaker than a uniform m(n, c) and matches "one can take".
* **Advice.** The solver is read as a circuit without quantum advice. This is supported by the text:
  - Corollary 18.2 says only "as a circuit", while Theorem C on the same page says "as a circuit, copies of its
    advice";
  - the corollary's time bound mentions no number of copies;
  - classical advice can be written into the circuit (§19.1).

  This reading admits fewer solvers, so the claim is weaker, never falsely stronger.
* **Other matches.** m ≥ max{n, 50}, γ′ ≥ 1 rational, γ′ ≤ 1.1^m, (7γ′m^{3/2})^{n/m} ≤ 0.2√m, rank m+1
  (nonsingular (m+1)×(m+1) rational matrices), probability ≥ 2/3 for the solver (p.14), 1 − 2^{−n} for the
  algorithm, and the factor O(n√(m log m) γ′) with log = log₂ (§2.1): all match the PDF.

## Minor remarks (not defects)

* `IsUnitaryImplementation` and `CircuitWithAdvice` are defined but not used by the claim. The reader says so
  (l.200, l.454).
* Universality is stated entrywise rather than in operator norm. The two are equivalent in finite dimension.
* The time polynomial is one-variable, evaluated at the sum of the four parameters. That gives the same class
  as polynomials in four variables.

## Lean file

`runs/2026-12-11T0628Z/A/lat2/readerD/RefDN.lean` (module `Scratch.RefDN`, imports `Readings.Lat2D`). Theorems:

| Theorem | Statement |
|---|---|
| `hyp_2_50_1` | `Hyp 2 50 1` |
| `honest_answer_correct` | for γ ≥ 1 and d > 0, answering `decide (λ₁ ≤ d)` is correct |
| `gap_both_correct` | on a gap instance both answers are correct |
| `not_selfadj`, `cnot_selfadj`, `toffoli_selfadj`, `hadamard_selfadj` | inverse closure holds literally for the four required gates |
| `stepBranch_ne_nil`, `iter_ne_nil`, `runProg_ne_nil` | branch lists are never empty, so no junk `∀ br ∈ []` |

All axioms are `[propext, Classical.choice, Quot.sound]`.
