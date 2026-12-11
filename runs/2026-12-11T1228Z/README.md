Now: done; records written, locks released. Replay 48793051719 (A-lat-papers2to4 with the Rev4 modules) running.

# Run 2026-12-11T1228Z

Role: auditor (48.4) from 12:28Z while run 2026-12-11T1028Z held LOCK and EXTERNAL_LOCK; that run released both
locks (f0ebde5e, 12:57Z) and this run took them at 13:03Z.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`),
paper 4, Corollary 1.4 (a): the reverse direction is closed for reader A.** Every polynomial-time adversary in reader
A's machine model is, through its acceptance probability, a probabilistic polynomial-time adversary in Anthropic's
frozen model (`PPTInParameter`), and the frozen winning condition of that adversary is reader A's. Proved at
Anthropic's pin, cold-built, standard axioms, hostile referee with no defect. A5 stays **NOT DONE**: no corollary
reading is closed yet; the open link is the forward compiler for the frozen GapSVP algorithm (below).

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **A blind reader's adversaries are the frozen statement's adversaries** (`A/lat4/rev/`, module `Rev4.RevFinal`,
   `advA_ppt_const`): for every `k` and every reader-A `POTM` with `PolyTime`, the frozen adversary `Bridge4.advA`
   with acceptance probability `outProb Adv noOracle · true` is `QL.Cryptography.PPTInParameter` for exactly the view
   of `QL.P04.EncryptionFromGapSVP c (fun _ => k) _` (dimension `k n`, `sampleCount k n` samples, modulus `2^n`).
   The referee fed it to the frozen `Corollary_1_4a` in Lean (`referee/RefWitness.lean`). Before this run a frozen
   corollary about PPT adversaries said nothing a reader of the paper could apply to a Turing-machine adversary.
   The pieces:
   - `coin_law` (W1): a reader-A machine that halts within `N` steps on every path accepts with the probability that
     its run along `L ≥ N` fair coins accepts; as laws on `Bool`, the Bernoulli law of `advA` is the image of the
     coins. Non-vacuous: a one-flip machine gives 1/2 and the value 1 is refuted (referee, Lean).
   - `sim` (W2): any reader-A machine with a polynomial time bound is simulated, along the coins that follow its
     self-delimited input, by a polynomial-time Mathlib `TM2` machine (8 Bool stacks, 2 bits per cell, ≤ 7 machine
     steps per step of `M`, time `35 P + 16 X + 42`).
   - `tau` (W3): Anthropic's string of a pair of bit lists, behind the leading `true` of an `FP` output, is turned into
     reader A's self-delimited string and the coins, in time `3|w| + 4`.
   - `strFP_const`, `strCoinsFP_const` (W4): from Anthropic's string of `(1^n, view)`, reader A's string of the view is
     computed in polynomial time (`FP`), by Anthropic's own `Poly` combinators.
   - `advA_ppt` (W5): assembly with Anthropic's kernel-checked `QL.ppt_iff_turing` and `QL.fp_iff_turing`; the coin
     budget `polyIn c` covers `P(|reader string|)` through the output length of the `FP` machine.
2. **The frozen winning condition is reader A's** (`Rev4.RevWins`, `wins_iff`): for `n ≥ 2`, the frozen
   `Wins n (advA …)` (`n^(-c) ≤ cpaAdvantage`) is reader A's `indcpaAdvantage … ≥ n^(-c)`, from run 0228Z's bridges
   `regev_A` and `noiseRate_A` (imported, not assumed).

**Weakest unchecked step:** the forward compiler for Corollary 1.4: the frozen corollary hands back an oracle-free
`PolyOracleProgram` that solves GapSVP; reader A's corollary needs a `POTM` with `PolyTime` and
`SolvesGapSVP M noOracle n γ`. Missing (referee item 5): (a) an `OracleTuring` for that program (Anthropic's
`oalg.exists_tests`, as in `moduli_turing`), then run 0428Z's `anth_to_potm_enc` with a new input translator from
reader A's `gapInput` (`encNat n ++ encBasis B ++ encRat d`) to Anthropic's `bitsOf (Bᵀ, d)`, and a clock so that
the machine halts on every input (reader A's `PolyTime` covers malformed inputs; `PolynomialOnBases` does not);
(b) `lambda1_A` and `HasIndependentColumns` ↔ row independence; (c) the constant `C : ℕ` as a real; (d) glue: `∀ᶠ`
to `Set.Finite`.

**Measure:** A5 checked links: the adversary link of Corollary 1.4 (a) for reader A, 0 → 1 (with `wins_iff`, both
the adversary and its winning condition). Writers: W1 4 min, W3 3 min, W2 21 min, W4 11 min, W5 10 min (Opus, two
rounds of parallel writers against committed stubs); referee 6 min; cold build of 15 modules ≈ 10 min. Replay:
modules added to A-lat-papers2to4, dispatched 48793051719.

## Environment
- Repository reachable; `add_repo` not exposed (session clone). `start_run.sh` ran; Lean 4.35.0 by elan.
- Pin env `/home/claude/pin-lat` (`pin_env.sh`, ≈ 6 min). Anthropic's clone at 6bb031d (`/home/claude/zeta`, linked
  as `/home/claude/outside/z23/lattices`, `.lake/packages` → the pin env's). `lake build PaperDefs.P04` (3,281 jobs,
  ≈ 2 min) and `lake build QL.Consistency.Turing.Promise` (≈ 4,750 jobs, ≈ 45 min at nice 19 while writers worked).
- Our modules: `A/lat4/rev/rev_build.py` (import order, skip unchanged) into `/home/claude/lat-work`; writers used
  `compileR.sh` (two `flock` slots). Cold rebuild in a fresh dir `/home/claude/lat-cold2`: all modules exit 0,
  standard axioms (`Rev4.wins_iff` built in `lat-work` after it).
- CI: dispatched 48793051719 (A-lat-papers2to4 with the Rev4 modules). Not read in this run.
- Machine: 2 cores, 7 GB. Subagents: 5 Opus writers, 1 Opus referee.

## Bottleneck
STATE's step (2): the corollaries quantify over adversaries in Anthropic's model, the readings over their own
machines. A yes means a reader's adversary can be handed to the frozen corollary at all; a no would be a model gap
(e.g. the frozen PPT model weaker than the reader's). Answer for reader A, constant `k`: yes. The route that made it
short: Anthropic's own `ppt_iff_turing`/`fp_iff_turing` reduce `PPT` to Mathlib `TM2` machines plus `FP`, and `FP`
of an encoding change is a few dozen lines of Anthropic's `Poly` combinators (PROMPT working note).

## Next
1. Read 48793051719 (expect match, standard axioms, the Rev4 modules built, coverage unchanged at 4/31).
2. Close reader A's Corollary 1.4 (a): the forward compiler (weakest step above), then the glue; then (b) with
   `k = largestExponent c₀` (`StrFP` for that `k`: `Poly` of `Nat.log`/`Nat.clog`, or a general lemma for any
   `k` with `FP unary k`), and reader B (its `OracleTM` adversary: the same route with reader B's encodings).
3. Corollary 8.3: reader A's `PolyTimeComputable` parameters into frozen `FP unary` (the same `sim` route with a
   deterministic machine and Anthropic's `fp_iff_turing.2`), and `moduli_turing` forward.
