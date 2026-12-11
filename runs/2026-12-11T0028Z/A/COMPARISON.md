# A5 (`lattices`): readings committed, frozen statements read against the print, open closures

Run 2026-12-11T0028Z (auditor). Written after the readings were committed (paper 4: f32c3d34, paper 3: fab681da,
paper 1 Part 1: 110545ab), each brief committed before its readers ran (7164e4e5, 5e54acdb, 9dbac11c). The frozen
statements were opened only after that, at Anthropic's pin 6bb031d7 (`lattices/PaperDefs/P01/PartOne.lean`,
`P03.lean`, `P04.lean`, `Common/*`, `docs/departures.md`).

**Status of every link below: judgment (one hand reading by this run), except where a Lean file is named.** No closure
`frozen ⇒ reading` exists yet; A5 stays NOT DONE.

## 1. The readings (14 claims × 3 readers = 42 readings, all compile with `import Mathlib` only, `sorry` only in claims)

| paper | claims | A (Opus) | B (Sonnet) | C (Haiku) |
|---|---|---|---|---|
| 4 (PKE from GapSVP) | Thm 1.2, 1.3, Cor 1.4(a), 1.4(b), Cor 8.3 | finite-state probabilistic oracle TM | finite-state probabilistic oracle TM, tree semantics | **non-uniform**: `OMachine.prog : List Bool → Comp`, any computation tree per input |
| 3 (converse of the dual attack) | Thm A, B, C | finite-program stack machine emitting circuits over a fixed 6-gate set, coherent `call` | finite-control TM over any admissible gate set, coherent `call` | step function `TM2ComputableInPolyTime`, but the decoder from its output to an action is an arbitrary function (reader-declared) |
| 1, Part 1 (quasi-polynomial quantum algorithms) | Thm 1.1, 1.4(a)–(d), Cor 1.5 | bit-RAM emitting circuits, Markov-kernel semantics | log-cost RAM with circuits, branch semantics | **non-uniform**: `QAlg I O := I → PMF (Ex O)`, step and qubit counts written into the record |

**Reader C defects (all three papers):** reader C's machine is not a finite object fixed before the input. Lean fact:
`A/lat1/referee/CRef1.lean` proves reader C's `reading_thm_1_1` outright (`readerC_thm_1_1_proved`, standard axioms
only) with an "algorithm" that returns V⁻¹ in zero steps on zero qubits. The same witness pattern applies to every
reader-C claim of paper 1 whose valid outputs exist, and to paper 4 (a tree per input, so the root can be the answer;
there, collisions of reader C's encoding, which is not self-delimiting, would need handling) and paper 3 (through the
unrestricted decoder). These readings constrain nothing about algorithms; the readings that carry weight are A's and
B's. As for earlier vacuous readings (BRef2, run 2026-12-09T1628Z), the gate's count records them; the closure is
the outright proof.

**Agreement on content (A vs B vs C, judgment):** every reader states the same printed hypotheses and bounds for all
14 claims; the differences are in modelling (machine, encoding, where the polynomial is quantified) and in two
quantifier choices:
- Paper 4, Cor 1.4: A and B put ∃ C before the adversary ("C depends on c and on k or c₀ only"); C puts it after
  (weaker). Cor 1.4 (b) and 8.3: A and B take k = the largest k with ⌈log₂ n⌉^k ≤ n^{c₀}, as printed.
- Paper 4, Thm 1.2/1.3 off the promise: B requires only "yes" when both alternatives hold (C < 1 cases); A and C
  require the correct answer on each alternative separately. The frozen requires both (so frozen ⇒ each reading).
- Paper 3, Thm B time: A states the time bound only for genuine δ-solvers/distinguishers ("the paper does not say
  regardless"); B states it for every run under the hypotheses. Paper 3, gate set: A fixes one gate set
  ({H, X, CNOT, Toffoli, T, T†}), B and C quantify over admissible gate sets.

## 2. Frozen statements against the print (judgment, this run, one reader)

No undisclosed mismatch found in the 14 frozen headline statements read (P04 `Theorem_1_2`, `Theorem_1_3`,
`Corollary_1_4a`, `Corollary_1_4b`, `Corollary_8_3`, `Abstract_polynomialModuli`; P03 `Theorem_A`, `Theorem_B`,
`Theorem_C`; P01 `Theorem_1_1`, `Theorem_1_4a`–`d`, `Corollary_1_5`). Points checked, each as printed:
- P04: T₀ = ln n + √(k ln ln n) (1.2) and ln n + √(k ln n) (1.3); factor C √n · √(kn) T₀ (T₀/α)^{1/k} = C √k n T₀ (…);
  α given by rational α², 2^{n/2} ≤ αq, k, m, p, 1/α ≤ n^c; the test is any function from m samples to `PMF Bool`
  and its advantage is against `lweRounded` (uniform secret, ⌊e + ½⌋ of a Gaussian of width αq, density ∝
  exp(−πx²/s²): `gaussianReal 0 (s²/2π)`); time (64κ + u + 2)^E with u = n⌈log₂ n⌉^k, which is
  (n (ln n)^k)^{O(1)} · poly(κ) both ways (for n ≥ 3, ln n ≤ ⌈log₂ n⌉ ≤ 2.4 ln n and 2.4 ≤ (ln 3)^{10} ≤ (ln n)^{10}, so ⌈log₂ n⌉^k ≤ (ln n)^{11k}); Regev's scheme as
  Definition 8.1 (subset sums, µ⌊q/2⌋, decryption by `valMinAbs`, ties to 1); Cor 1.4's C before the adversary;
  "for all but finitely many of these n" as `∀ᶠ n, Wins n → Solves`; Cor 8.3's `[∀ n, NeZero (q n)]` is harmless
  (a sequence that vanishes at finitely many n can be changed there without changing FP or any large-n condition).
  Extra conjuncts (stronger than printed): the decryption-error bound of the sentence after Cor 1.4, one uniform
  reduction with the adversary as oracle, the Θ(ln n/ln ln n) growth of k.
- P03: `log` in the bounds of Theorem A is `Real.log` where the print's `log` is log₂ (a constant factor, absorbed by
  ∃ C); the bound on n uses `logb 2 (Q/α)` as printed; `log q ≤ 2^N` (Theorem C; the PDF reads 2^N, checked on the
  rendered page); Theorem C's z has a law that depends on A only, for each fixed secret, which is the printed
  conditional independence; extra: at most (nm/δ)^C coherent calls in Theorem B. **Disclosed departures**
  (`docs/departures.md`, not findings): Theorem A's time on the machine has an extra polylog(|D|) factor; Theorem B's
  time is that of the program that writes the circuits, a call counting one step; the reduction is told p and the
  bit `solver`.
- P01: (Width) as (Tr Σ⁻¹)^{1/2} + (4 ln(8/ε)‖Σ⁻¹‖)^{1/2} ≤ (2π)^{1/2} with ‖·‖ the largest eigenvalue and Σ
  b-symmetric positive definite (`(G Σ).PosDef`); the norm bound 12m (squared: (12m)²); decoding distance < ½
  (squared < ¼) with 'none'; Theorem 1.4(d)'s "list consists of all indecomposable unimodular summands" as an iff
  over sublattices; Corollary 1.5's A₁ works with every short dual set (stronger than "conditionally on χ"); β = 64κ
  with κ quantified over every word count that holds the input; T(1, β) has m^{0} = 1 (no junk value).

## 3. Why no closure this run, and what a closure needs

- **Local build of the outside project refused.** `lake exe cache get && lake build PaperDefs` inside the clone of
  `anthropics/zeta-23-lean/lattices` was refused by this session's permission classifier. Not retried and not worked
  around (PROMPT instruction 7). Closures must be compiled where the pin build is allowed (a lock holder's pin env,
  `scripts/external/pin_env.sh`) or by the replay (`external.yml`).
- **The gap every closure must cross is the machine.** Frozen: Anthropic's word machine (`Crypto.Prog`, 64-bit words,
  coin, oracle and qubits, `PolyOracleProgram` with exponents). Readings A and B: Turing machines, RAMs and
  stack machines with their own encodings. The frozen `Challenge/Machine.lean` (A-lat-machine, PASSED) ties
  oracle-free classical programs to `Turing.TM2ComputableAux` (`turing_simulates_machine`, T·S³ time); classical
  oracle programs are tied only in `proof/QL/Consistency/` (not in a comparator config), quantum programs and
  coherent calls only on the machine. So, as for A3/A4, each reader needs a compiler from Anthropic's machine into
  the reader's machine with a simulation proof; coins and oracle queries add one case each (paper 4), circuits and
  coherent calls (papers 1, 3) a larger one. Order by cost: paper 4 (classical) first; the definitional bridges
  (λ₁, ndmin, the LWE law, Regev's scheme, the discrete Gaussian, (Width)) can be proved before any machine work and
  are where meaning gaps would show.
