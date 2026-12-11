Now: done; locks released. Replay 48820692745 PASSED (Cor 1.4 (a), (b) closures built, COVERAGE 6/31; leanchecker shards running); 48826315115 (+ Cor 8.3 closure) running; earlier dispatches 48814183103, 48818586935, 48820318326 cancelled (they would fail on an import clash, fixed; see Environment).

# Run 2026-12-11T1428Z

Role: scheduled, lock holder from 14:30Z (LOCK and EXTERNAL_LOCK free since a938ea63).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **A5 (Anthropic's `lattices`), paper 4:
all of blind reader A's readings now follow in Lean from Anthropic's statements: Corollaries 1.4 (a) and (b) from the
frozen corollaries, Corollary 8.3 from Anthropic's kernel-checked `moduli_turing`** (Theorems 1.2 and 1.3 were closed in
run 0428Z). Both chains are proved at Anthropic's pin with standard axioms. Both closures are in the replay manifest (48820692745). A5 stays **NOT DONE**: the replay has to count the closures, and reader B's corollaries and
Corollary 8.3 are open.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **The Corollary 1.4 (a) and (b) that a blind reader of the paper wrote down is implied by the statement Anthropic
   froze.** `Fwd4.cor14a_A` and `Fwd4.cor14b_A` (`A/lat4/fwd/Cor14aA.lean`, `Cor14bA.lean`) restate reader A's
   readings character for character (an `example … : type_of% (reading_cor_1_4a …)` checks this). They prove them from
   four inputs:
   - the frozen `QL.P04.Corollary_1_4a` (or `_1_4b`);
   - the exact type of Anthropic's public `exists_tests`;
   - `FP` of the constant 0;
   - run 1228Z's adversary link.

   The closure modules supply each input with the actual theorem. Reader A's `Set.Infinite` hypothesis is not needed.
2. **The forward compiler, which is new this run.** It takes the frozen algorithm, an oracle-free `PolyOracleProgram`
   that halts in time only on well-formed instances, and produces a reader-A machine with `PolyTime`, which halts on
   every string in polynomial time. It has four parts:
   - `turing_of_algorithm` (W3, `Frozen.lean`): Anthropic's own `exists_tests` turns the algorithm into an oracle
     Turing machine. Any short string oracle is admissible, because the test's query type is empty.
   - `inputGap'` (W2, `Gap*.lean`): a stack machine that is polynomial on every string. It turns reader A's
     `gapInput B d` (basis as rows) into Anthropic's string of `(Bᵀ, d)`. `bitsOf (Bᵀ, d) = true :: (matC B ++
     ratC d)` is proved.
   - `ntm_clock` (W1, `Clock*.lean`): a clocked multi-tape machine. Phase 1 builds a ruler of `|x|+1` marks and runs
     an odometer with `E` digits, writing `(|x|+2)^E − 1 ≥ A(|x|+1)^D` clock marks. Phase 2 simulates the machine one
     step at a time and rejects when the clock runs out. It halts on every input in polynomial time, and the law is
     unchanged wherever the machine halts in time.
   - `anth_to_potm_gap` (`Compose3.lean`): composes `stageA'`, `ztm_input'` with `inputGap'`, `ztm_to_ntm`,
     `ntm_clock` and `ntm_to_potm`. The clock's bound comes from `TuringHalts` at `τ = (|(Bᵀ, d)| + 2)^e` through the
     polynomial bounds of every stage.
4. **Corollary 8.3 for reader A** (round 2): `Fwd4.cor83_A` (W5, `Cor83*.lean`) from the type of Anthropic's
   `moduli_turing` (`Defs83.lean`). It uses `anth_to_potm_gapq` (`Compose4.lean`: `Compose3` plus run 0428Z's query
   stage, so reader A's oracle is asked reader A's encoding of the samples) and `fp_nat_of_ptc`/`fp_rat_of_ptc` (W4,
   `Ptc*.lean`). These turn reader A's "computed from `n` in polynomial time" into Anthropic's `FP unary`, through a
   clocked output simulator of reader A's machine and `fp_iff_turing`. Every one of reader A's conditions gives the
   frozen `Admissible` with the same strictness. A second hostile referee found no defect, with a Lean witness that the
   closure term elaborates against a verbatim stand-in for `moduli_turing`.
3. **The adversary link for (b)** (`StrFPb.lean`): reader A's string of a view is `FP` for `k = largestExponent c₀ =
   Nat.log (Nat.clog 2 n) (n^c₀)`. The proof uses Anthropic's `nat_log`, `nat_clog` and `nat_pow`, so run 1228Z's
   `advA_ppt` covers Corollary 1.4 (b).

**Weakest unchecked step:** Corollary 8.3's closure has not been replayed yet (48826315115). It builds Anthropic's
`moduli_turing` against our copy of its type, which a referee witness checked only against a verbatim stand-in. **The
Corollary 1.4 closures are replay-confirmed** (48820692745: match, standard axioms on both closures, nanoda OK, COVERAGE
6/31: `ReaderLat4A.reading_cor_1_4a` and `_1_4b` closed). Their leanchecker shards were still running.

Earlier state, kept for the record:
- The closures for (a) and (b) are in the manifest (replay 48820692745).
- It applies Anthropic's `exists_tests` to our copy of its type, and that application is checked only when the
  closure is built.
- A hostile referee found that the first closure term did not elaborate. The binder `told` was matched to the
  implicit argument `u`. It is fixed (`fun P => P.exists_tests`), and the fix is not yet built.
- Local check: `ClosureCheck.lean` compiled at the pin (exists_tests elaborates against our copy, `(QL.Poly.const 0).fp`,
  `advA_ppt_const k : AdvPPT k`, `advA_ppt _ (strFP_largest c₀) (strCoinsFP_largest c₀) : AdvPPTb c₀`). Not checked
  locally: the frozen `corollary_1_4a`/`_1_4b` (Anthropic's whole `QL.Papers.P04`) and the closures themselves.

**Measure:** A5 paper-4 readings closed in Lean against Anthropic's statements went from 4 of 10 to 7 of 10. All five
of reader A's readings are now closed; reader B has 2 of 5. This holds locally at the pin, and the closures are
pending replay. Round 2 took W5 4 min and W4 17 min, and the referee 4 min. The writers each proved their stub with no
remaining gap: W3 in 2 min, W2 in 10 min, W1 in 25 min (Opus, in parallel). I wrote the composition and the two
assemblies myself in about 30 min. The hostile referee (Opus, 4 min) found 1 defect (D1, above), now fixed; verdict:
the chain holds.

## Environment
- The repository was reachable, but `add_repo` was not exposed, so the run used the session clone. `start_run.sh`
  ran, and Lean 4.35.0 was installed by elan.
- Pin env `/home/claude/pin-lat` (`pin_env.sh`). Anthropic's clone is at 6bb031d (`/home/claude/zeta`, linked as
  `/home/claude/outside/z23/lattices`). Built there with `lake build`: `PaperDefs.P04`, `QLStatement.P04.Turing`,
  `QLStatement.Base.Tie.Run.NonAdaptive`, and in the background at nice 19 `QL.Consistency.Turing.Oracle` and
  `.Promise`.
- Our modules are compiled by `A/lat4/fwd/fwd_build.py` (import order, two flock slots), and writers used
  `compileF.sh`.
- CI:
  - 48772794568: A-lat-paper1 and A-lat-papers2to4 PASSED in full (leanchecker 4/4 each).
  - 48793051719: A-lat-papers2to4 replay PASSED with the Rev4 modules, COVERAGE 4/31 (as expected); its leanchecker
    shards were still running.
  - Dispatched 48814183103 (the (a) closure), 48818586935 (the (a) and (b) closures) and 48820318326 (a dispatch at a
    head without the fix: the commit hook had refused my commit); all three cancelled. The local check
    `A/lat4/fwd/ClosureCheck.lean` (every hypothesis of the two assemblies but the frozen corollaries, against Anthropic's
    `QL.Consistency.Turing.Oracle`/`.Promise`, built locally ≈ 45 min at nice 19) found that the closures could not
    import both chains: run 0428Z's `Machine4.OneTapeB` and run 1228Z's `Rev4.SimMachine` both said `deriving instance
    DecidableEq for Move`, each adding `ReaderLat4A.Move.ofNat`. Fixed in `Rev4.SimMachine` (named instance; the Rev4
    chain rebuilt, all OK) and, as an annex LIV gate, `check_manifest.py` now flags the same `deriving instance` in two
    extra files of one line (negative control: the old file fails it). ClosureCheck then compiled. Re-dispatched:
    48820692745.
- Machine: 2 cores, 7 GB. Subagents: 3 Opus writers and 1 Opus referee.

## Bottleneck
The open link of Corollary 1.4 was the forward compiler. Reader A's `PolyTime` requires halting on every string, while
the frozen `PolynomialOnBases` gives halting only on independent bases with `d > 0`. So a straight compilation could
not give `PolyTime`.
- A yes would mean the corollary readings can be closed.
- A no would be a model gap between "polynomial time" in the reading and in the frozen statement.

The answer is yes, by a clock. The machine model makes the clock necessary (Anthropic's `OracleTuring.play τ` is cut
off at τ, but the Turing machine that `exists_tests` produces does not know τ). The clock is not a weakening.

## Next
1. Read the leanchecker shards of 48820692745 (the replay itself PASSED, COVERAGE 6/31).
2. If a closure fails to elaborate, compile `A/lat4/fwd/ClosureCheck.lean` locally against Anthropic's
   `QL.Consistency.Turing.Oracle`/`.Promise` (it checks every hypothesis but the frozen corollaries) and fix.
3. Read 48826315115 (+ `A5Lat4ACor83.closure_A_cor_8_3`, expect COVERAGE 7/31). It builds Anthropic's
   `QL.Consistency.Turing.Papers`, which this run did not build locally.
4. Reader B's Corollaries 1.4 (a) and (b). Reader B's `GapSolverAt` asks for running time only on well-formed
   instances (`det ≠ 0`, `d > 0`), so no clock is needed. They need two things:
   - the reverse direction for reader B's `PPTAdversary`, `advB` into a frozen `PPTInParameter` (reader B's
     two-way `OracleTM` simulated by `TM2`, then `StrFP` of `encRegev`), as run 1228Z did for reader A;
   - run 0828Z's `anth_to_otmB_enc` with a translator from `encGap [n] [d] B` (reader B's columns are the basis, so no
     transpose).

   **Reader B's Corollary 8.3 misreads the dimension.** The reading has `n′ = (k + 3) n` (`(kmax c₀ n + 3) * n`,
   `runs/2026-12-11T0028Z/A/lat4/B/reading.lean:347` ff.). The paper prints `n′ = (kn + 3) n` (paper 4, Corollary 8.3,
   page text "let n′ = (kn + 3) n"; again in Section 1.1, "n′ = (kn + 3) n = Θ(n² log n/ log log n)"), and the frozen
   `dim c₀ n = (growing c₀ n * n + 3) * n` and reader A both have that. Under the protocol this is a Translation error
   of a single reader, settled by the source: Corollary 8.3 rests on reader A, now closed. Reader B's 8.3 reading is
   not expected to close.
