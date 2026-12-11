Verdict: no defect. All 34 bridges are true for real reasons, and they say what they are meant to say. A closure still has 5 small gaps (G1-G5), all proved or easy to prove. It also has 1 large gap outside the scope of the bridges (G6: the gate sets).

Referee of the paper 3 bridges (run 2026-12-11T1028Z). Witness file: `REFEREE_witness.lean` in this folder. It compiled as `Scratch.Ref1` (copy in /tmp/claude-0/ref3/Ref1.lean): exit 0, 6 theorems, standard axioms only.

What I checked first:
- The compiled copies in /home/claude/lat-work are byte-identical to this folder, to both readings, and to P03.lean and Common/*.
- Bridge3Final.log has 34 `#print axioms` lines, all [propext, Classical.choice, Quot.sound]. No file has sorry, axiom, native_decide or implemented_by.
- I extracted every statement in Bridge3Final and Bridge3Iface with a script. They are identical, whitespace aside.

## 1. Junk and weak statements

No bridge holds for a junk reason.
- Measure.map. In this Mathlib, the map of a non-AEMeasurable function is a Dirac mass, not 0. The maps in `noiseModLattice` and `floorLaw` are measurable. In any case, adv_A, adv_B, lweAt_A and lweAt_B equate them with Gaussian measures of sets, which a Dirac mass would not match.
- PMF.weighted in `condLawB`. It falls back to `pure 0` only when the total weight is 0 or ∞. Under hae, the total is P(a = a0) = q^(-kN), which is positive and finite. So the fallback is never used. condSIVP_B could not be proved if it were, because the zero vectors are not an SIVP solution.
- toReal. It is applied only to PMF values and to probability measures (nuN for τ > 0, nu1 for α > 0), so never to ∞.
- n = 0. succMin holds for every subgroup and every n (both sides are sInf of the same kind of set, so 0 when the set is empty). adv_A holds at n = 0.
- Vacuity. Reader B's hypotheses ha, he, hz, hae, hci can all hold together: witness W4 `readerB_hyps_satisfiable` (uniform ⊗ ν_α^N, z constant). So failC_B and condSIVP_B are not vacuous. I did not prove in Lean that reader B's hs can hold as well. It can on paper: Λ⊥(A) has full rank, so for γ ≥ 1 SIVP has a solution for every A, and a takes finitely many values.

Statements that are one-sided, and why that is enough:
- boundsA, second part: frozen ⌊calls⌋ ≤ reader's bound. That is the direction frozen ⇒ reading needs. The first part is an equality.
- kernel_integral: one-sided. Frozen ⇒ reading does not need it.
- condSIVP_B: reader's hypothesis ⇒ frozen hypothesis. That is the direction needed, because the reader's hypothesis has to be turned into the frozen one.
- digits_A: only for pos < n·p. At other positions reader A gives false, and the frozen circuitAnswer never reads them.
- No bridge has an existential, so no choice is hidden.

The rfl lemmas in Bridge3Defs compile. Each one plugs in the reader's own circuit quantity:
- advA_eq: `accept D (gridInput …)`.
- advB_eq: `D.probOut (gridBits …) [true]`.
- solverSuccessA_eq: Σ over outputs o with outIsSecret of outProb.
- acceptA_eq: `accept W (lweInput …)`.
- solverSuccessB_eq and accB_eq: `ofReal (D.probOut (encInst …) …)`.
- failA_eq: `1 - successProb M none (inputC …) (outputIsSecret k q s)`.

Reader B's Theorem C is inline, with no definition to plug into. failC_B copies its event, with `sampleB` holding exactly the reader's `lweTrunc` value.

The frozen-side arguments match what the frozen theorems use:
- adv_A and adv_B, with τ := √τ2 and f := circuitAnswer D (digits p), give `circuitAdvantage D (digits p) (noiseModLattice B p √τ2) (uniformLaw _)`.
- finds_A and finds_B have the form of `AttacksLWE`, with W := asOracle V.law reading, `lweTorusAt (k := k) m q p ↑α` and q = 2^l.
- advLWE_A and advLWE_B have the form `testAdvantage T (lweTorus k m q p α) (uniformLaw _)`, with T := (asOracle … head?).test.
- failC_A has the form of Theorem_C with Z := ZofA κ. Here `ZofA κ x.1ᵀ = (κ (rows of x.1)).map cast`, and colsOf(x.1ᵀ) i r = (x.1 i r).val, which are reader A's a_i.
- failC_B: put Z A := (condLawB P a z (fun i r => A r i)).map cast and g (x, t) := secret (x, cast t). Then `(Z x.1ᵀ).map (secret (x, ·))` is the bridge's right-hand side, by PMF.map_comp and eta. This is glue G5.

## 2. Where each non-definitional hypothesis comes from

| bridge | hypothesis | frozen side | reader A | reader B |
|---|---|---|---|---|
| gauss_A, adv_A | 0 < τ | τ = √τ2, 0 < τ2 (Thm A) | τ = √τsq, 0 < τsq | — |
| gauss_B, adv_B | 0 ≤ τ2, 0 < τ2 | 0 < τ2 | — | 0 < τ2 |
| boundsA | 1 ≤ n, 0 < δ, δ ≤ 1 | all three are frozen hypotheses | 0 < δ ≤ 1 yes; **1 ≤ n missing** (G1) | all three |
| lweAt_A, finds_A, advLWE_A | 0 < α | AttacksLWE | 0 < α (Thm B) | — |
| failC_A | 0 < α | Theorem_C | 0 < α (Thm C) | — |
| kernel_A, sivpKernel_A, failC_A | NeZero q | Theorem_C instance | from 2 ≤ q | — |
| finds_B, advLWE_B, lweAt_B, unif_B | NeZero q | q = 2^l | — | instance for 2^ℓq |
| failC_B | ha he hz hae hci | — | — | verbatim reader B Thm C hypotheses |
| condSIVP_B | ha hz hae hs | — | — | verbatim reader B Thm C hypotheses |
| digits_A | pos < n·p | — | gives p ≥ 1 | — |

No hypothesis is missing a source, except 1 ≤ n for reader A (G1).

## 3. Coverage

Theorem A (frozen `Theorem_A`, reading_thm_A of each reader):

| object | status |
|---|---|
| HasIndependentColumns B vs det B ≠ 0 | indep_det |
| 0 < τ2, 0 < δ ≤ 1 | identical text |
| frozen 1 ≤ n; reader A has no 1 ≤ n, only 1 ≤ p; reader B has 1 ≤ n and 1 ≤ p | NOT covered for reader A at n = 0 (G1). Frozen p = 0 is extra (frozen is stronger) |
| L, L*, ShortDual, ‖·‖ | lattice_A/B, dual_A/B, shortDual_A/B |
| norm bound C√n ln(2n/δ)/√τ2 vs C√n log₂(2n/δ)/τ | boundsA (reader constant C ln 2) |
| C : ℕ (may be 0) vs C : ℝ, 0 < C | NOT covered: G4. Bump the constant, using monotonicity (W5) |
| call bound ⌊C n⁷/δ ln³⌋ vs C n⁷ δ⁻¹ log₂³, same C as the norm | boundsA |
| `finds 0` (bounds for every distinguisher) vs readers' bounds without the advantage hypothesis | same scope; the bounds themselves are machine |
| advantage, ν_τ, rounding mod L | gauss_A/B, adv_A/B |
| distinguisher input bits | digits_B (same order); digits_A (reader A puts the highest digit first: relabel the input wires) |
| time bound | machine. Frozen P-form allows an extra (log₂|D|)^e factor; readers allow none (risk R1) |
| IsDistinguisher, circuit law vs reader's accept or probOut | machine |
| probability 1/2 of a good output; encoding of d | machine, encodings |
| quantifier order: ∃C ∀𝒢 ∃A(e) (frozen); ∃C M cP eP, one gate set (A); ∀GS ∃C M c (B) | frozen is at least as strong. Gate sets: G6 |

Theorem B:

| object | status |
|---|---|
| ξ ∈ [1,2); C ≥ 1 (ℕ) vs C > 0 (ℝ) | take the reader's C := frozen C; all formulas are then identical |
| q = 2^l; ℓ = ln(nm/δ); Q; Q ≤ αq; n ≤ ξ(kl/log₂(Q/α) − C√n); γ = C n^(5/4) √ℓ α^(−1/2) | identical text (−1/2 = −(1/2)) |
| 2 ≤ n, 1 ≤ k, 1 ≤ m, 0 < α < 1, 0 < δ ≤ 1 | identical (in frozen, inside AttacksLWE) |
| 2 ≤ q | reader B: from 1 ≤ ℓq. Reader A: NOT stated. It follows from the bound on n (G2, W2) |
| δ-solver | finds_A, finds_B (+ lweAt, unif) |
| δ-distinguisher | advLWE_A, advLWE_B |
| solver bit, digit count p/t/d | encodings (given in each input) |
| LWE circuit input/output format; frozen Enc (ZMod q) writes q; solver's leading 1 | encodings and machine |
| B nonsingular, SIVP_γ, λ_n | indep_det, sivp_A/B (succMin_A/B) |
| 1 − 2^(−n) | probB |
| frozen call bound (nm/δ)^C; readers have none | frozen is stronger: no harm |
| time poly(n, m, 1/δ, ℓq, \|W\|, bit lengths) | machine |

Theorem C:

| object | status |
|---|---|
| C : ℝ, no sign (frozen) vs 0 < C (readers) | NOT covered: G3. Take C' = max \|C\| 1 (W3, all four hypotheses with C) |
| C ≤ N, 1 ≤ k ≤ 3N/4, 2 ≤ q, C√N ≤ q^(k/N), log₂ q ≤ 2^N, 0 < α, 1 ≤ γ, 0 < ε < 1, Cγ√(N ln(N/ε)) q^(k/N) ≤ 1/α, log₂(CN/α) ≤ p | identical text (real division, ln and log₂ as in both readings) |
| s: ZMod q vs Fin q (A) | toZMod (bijective) |
| Z vs κ (A) | ZofA. Support hypothesis: sivpKernel_A + PMF.support_map (G5) |
| Z vs a probability space (B) | condLawB. Support: condSIVP_B + sivpKernel_B + support_map (G5) |
| Λ⊥(A), with A's columns the a_i | kernel_A/B; z integral: kernel_integral |
| failure ε + 2^(−N/8) | failC_A, failC_B (equalities; ofReal is monotone) |
| `secret` (an FP function on N, k, q ≥ 1) vs reader A's classical machine (time bound on every input) and reader B's TM2ComputableInPolyTime f | machine. Both readers are deterministic, like `secret`. failC_* take any deterministic g |

Gaps a closure must still cross:
- G1. Reader A, Theorem A, n = 0. The frozen theorem gives nothing here. The reader's advantage is 0 (W1 `advA_zero`), so the success clause is vacuous. The call bound is 0 (W1 `callBound_zero`), so the machine must halt with no call when n = 0.
- G2. Reader A, Theorem B, 2 ≤ q. It follows from C > 0, ξ ≥ 1, n ≥ 2 and the bound on n (W2 `readerA_q_two`).
- G3. Theorem C constant: see the table (W3 `thmC_const`). The log₂ step uses log|x| = log x when C < 0.
- G4. Theorem A constant: boundsA gives C ln 2, which is 0 when the frozen C = 0. Use (C+1) ln 2 and W5 `shortDual_mono`. The call bound is monotone too.
- G5. Glue: PMF.support_map, PMF.map_comp, transpose/eta, ofReal monotonicity.
- G6. Gate sets (outside the bridges, but deep). Reader A fixes {H, X, CNOT, Toffoli, T, T†}. To apply the frozen theorems, a closure must prove this set is `Standard`. That includes `Universal`: density of products of the gates in U(2^l) up to phase (Circuits.lean:105). This is a real theorem (Clifford+T universality), not glue. Reader B quantifies over its `Admissible` sets. Each must be shown `Standard`; Computed needs one FP function built from finitely many TM2 machines.
- R1 (risk, machine). The P-form time bound in Theorem A is ⌈1/δ⌉(|D|+1)(|x| + log₂(|D|+1) + 2)^e. The log|D| factor cannot be absorbed by the readers' δ⁻¹|D|·poly(n, p, bit lengths), because |D| is unbounded in those numbers. A closure must take the reader's time from the R-form instead: ⌊Q⌋ calls, each costing |D|+1, plus templates of size ⌈1/δ⌉(|x|+2)^e.

## 4. Differences in meaning, with which side is stronger

1. Theorem A, n = 0 (reader A). The reading is stronger: it adds the case n = 0. The frozen statement cannot supply it. The math is trivial (W1). The machine must handle n = 0 separately.
2. Theorem A, p = 0. The frozen statement is stronger (it allows p = 0; both readers need 1 ≤ p). No harm.
3. Theorem A time. The frozen P-form is weaker by a factor (log|D|)^e. It hurts only if the closure uses the P-form (R1).
4. Theorem A constant. Frozen: one C : ℕ with ln. Readers: one C : ℝ > 0 with log₂. Equivalent (boundsA, G4).
5. Theorem A input order. Reader A feeds the highest digit first; frozen and reader B feed the lowest first (digits_A, digits_B). Same object, relabelled wires.
6. Theorem B. The frozen statement is stronger: it adds a call bound, and C is chosen before the gate set. Reader A drops 2 ≤ q, but it is implied (G2). Every other condition is the same text.
7. Theorem C constant. The frozen C has no sign. The frozen statement is then at least as strong (W3).
8. Theorem C, z. Frozen: rational z, Z given A. Reader A: integer z, κ given the a_i. Reader B: a probability space with conditional independence and "almost surely" a solution. Same object (failC_A, failC_B, condSIVP_B, kernel_integral).
9. Gate sets. Frozen: every Standard set. Reader A: one fixed set. Reader B: every Admissible set. Frozen ⇒ reading needs "the reader's set is Standard" (G6).

No difference makes the frozen statement weaker than a reading on an object the bridges compare.
