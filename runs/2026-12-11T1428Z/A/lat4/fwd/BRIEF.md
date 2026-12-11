# Writer brief (run 2026-12-11T1428Z, A5 paper 4, Corollary 1.4 (a), forward direction for reader A)

Goal of the whole step: close blind reader A's `reading_cor_1_4a` (`runs/2026-12-11T0028Z/A/lat4/A/reading.lean:414`)
from Anthropic's frozen `QL.P04.Corollary_1_4a` (`/home/claude/outside/z23/lattices/PaperDefs/P04.lean:227`). The
frozen corollary gives, for each polynomial-time adversary, an oracle-free `PolyOracleProgram` that solves GapSVP;
reader A wants a `ReaderLat4A.POTM` with `PolyTime` (halting on EVERY input string within a polynomial of its length)
that solves reader A's GapSVP on reader A's input `gapInput B d`. Chain: frozen algorithm → Anthropic oracle Turing
machine (W3, by Anthropic's `exists_tests`) → run 0428Z's compiler (`stageA'` → `ztm_input'` with a new input
translator (W2) → `ztm_to_ntm` → a clock (W1) → `ntm_to_potm`), composed by the orchestrator.

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b), Anthropic's clone `/home/claude/outside/z23/lattices`
  (read-only, built: `PaperDefs.P04`, `QLStatement.P04.Turing`, `QLStatement.Base.Tie.Run.NonAdaptive` and their
  imports). Compiled modules in `/home/claude/lat-work` (`Readings.Lat4A`, `Machine4.*` of run 0428Z as they get
  built, `Fwd4.*` stubs). Sources (read-only): reader A `runs/2026-12-11T0028Z/A/lat4/A/reading.lean`; run 0428Z's
  machine chain `runs/2026-12-11T0428Z/A/lat4/machine/` (`Model.lean`: `NTM`, `ZTM`; `DefsC.lean`: `Spec`;
  `InputXd*.lean`: the translator for Theorem 1.2's input; `OneTapeA.lean`: `ntm_hp_mono`, `ntm_hp_bounds`, …;
  `WRITERS.md`); your stub `runs/2026-12-11T1428Z/A/lat4/fwd/<X>Iface.lean`.
- Compile one module (from `/home/claude/formalization`): `runs/2026-12-11T1428Z/A/lat4/fwd/compileF.sh Fwd4.<Name>`
  (file `runs/2026-12-11T1428Z/A/lat4/fwd/<Name>.lean`; its imports must already be in `/home/claude/lat-work`).
  Machine4 modules are being compiled in the background (log
  `/tmp/claude-0/-home-claude-formalization/c1b95603-5873-5245-808f-32f49ca6f150/scratchpad/m4build.log`, order:
  InputXdA-F, InputXd, StageA chain, Input, Fold, OneTape chain); if you import one, wait until its `.olean` exists
  in `/home/claude/lat-work/Machine4/`. Never compile `Machine4.*` modules yourself and never edit files other than
  your own `Fwd4.<Name>*.lean`.
- Your module(s): `Fwd4.<Name>` (split into `Fwd4.<Name>A`, `Fwd4.<Name>B`, … as you like). Copy the stub's statement
  verbatim (same name, namespace `Fwd4`, same opens) into your final module; end it with `#print axioms <name>`.
  Helper definitions and lemmas are free.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`. Standard axioms only.
- If the statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can).
- The machine has 2 cores and 7 GB shared by three writers: the compile script allows two compiles at a time; no
  `lake build`. Each compile loads Mathlib (about a minute). Keep a compiling file; prove in stages.
- If time runs short (you have about 75 minutes), return the best compiling file with the remaining gaps as
  explicitly named `sorry` lemmas and say exactly which remain. Reply with: files, what is proved, remaining gaps,
  time taken.

Writers:
- **W1 `Fwd4.Clock`: `ntm_clock`** (stub `ClockIface.lean`). A clocked `NTM`: halts on every input within
  `b (|x|+1)^e` steps, same `outProb` as `M` on every input on which `M` halts (every path) within `A (|x|+1)^D`.
  Suggested design (yours to change): alphabet `Γ ⊕ Fin 2` (marks, a left-end marker); tapes: `M`'s `K` tapes, a
  clock tape, `D' := max D 1` digit tapes. Phase 1 (compute states only, input tape read left to right): write a
  ruler of `L := (A + 1)(|x| + 1)` marks on every digit tape (A + 1 marks per input cell, counted in the state; the
  left-end marker at cell 0), rewind, then run a `D'`-digit odometer over the rulers (digit = head position; carry =
  rewind to the marker and step the next digit) writing one clock mark per tick: `L^{D'} ≥ A (|x|+1)^D` marks.
  Phase 2: lockstep: each step of `M` (compute, flip or query, the same kind, the same input/query moves) also moves
  the clock head one cell toward the marker; at the marker: reject. Proof shape: phase 1 is `S` compute steps ending
  in a configuration `c₀` that is `M.initCfg` plus the clock (`haltProb M' (S + N) init = haltProb M' N c₀` by
  unfolding compute steps); a simulation relation between `M`'s configurations and phase-2 configurations with at
  least `t` clock marks left gives `haltProb` equal at budgets `N ≤ t` when `M` halts within `N`, hence `outProb`
  equal (`⨆` of a monotone sequence, `ntm_hp_mono`/`ntm_hp_bounds` in `Machine4.OneTapeA`); halting: phase 1 is
  polynomial, phase 2 at most `L^{D'} + 1` steps on every path.
- **W2 `Fwd4.Gap`: `inputGap'`** (stub `GapIface.lean`). A `Machine4.Spec` stack machine computing `g` with
  `g (gapInput B d) = QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d)`, polynomial time on every input
  (`Spec.Computes`, which asks for halting on every string). Start from run 0428Z's `Machine4.inputXd'`
  (`InputXd*.lean`, the same job for `thmInput n q k m p a² B d = encNat n ++ encNat q ++ … ++ encRat a² ++ encBasis
  B ++ encRat d` into `bitsOf ((n,q,k,m,p,a²), Bᵀ, d)`, with a clock `Spec.withClock`): read how its machine `R`
  parses and writes, and adapt it (copy what you need into your own modules, or import `Machine4.InputXd*` and reuse
  their lemmas). Check first, in Lean, how `QL.bitsOf` of a pair and of `RatMatrix n n` is laid out
  (`#eval`/`decide` on a 2×2 example), and how `inputXd'`'s `g` produces the pair `(Bᵀ, d)` inside its triple.
- **W3 `Fwd4.Frozen`: `turing_of_algorithm`** (stub `FrozenIface.lean`, definitions `FwdDefs.lean`). Anthropic
  side only. Apply `hex` (the exact type of Anthropic's `exists_tests`) to `algorithm` with `ι := Σ n, RatMatrix n n
  × ℚ`, `u := fun _ => 0`, `x := fun i => i.2`, `hfp`, as Anthropic's `moduli_turing` does
  (`proof/QL/Consistency/Turing/Papers.lean:212`). `TuringHalts` from the third conjunct and `hpoly`; the laws from
  the first conjunct: `SolvesGapSVP algorithm n γ (Query := Empty) nofun` is `DecidesWith … (asOracle nofun) …`, i.e.
  `algorithm.Runs 0 (basis, d) (asOracle nofun) ⊤ ⊤ Φ`; choose `𝒪 : RandomFunction Empty fun _ => Bool` with
  `𝒪.spec = asOracle nofun` (functions on `Empty`), then `M.Tests` → `M.Runs τ … 3 𝒪.spec Φ` → `output K obeys`:
  every short `K` obeys a class over the empty query type (the `law` field quantifies over `q : Empty`). Turn
  `Φ μ` (`2/3 ≤ μ.prob {some true}`, …) and `(M.law …).map (·.1) (some (bitsOf y)) = μ (some y)` into the stated
  `toReal` bounds (look up `PMF.prob` in Anthropic's sources). Definitions to read:
  `PaperDefs/P04.lean` (DecidesWith, SolvesGapSVP, PolynomialOnBases), `PaperDefs/Common/Programs.lean` (Runs, Halts,
  Outputs, Obeys, asOracle), `proof/QLStatement/Base/Model/Turing.lean` (Tests, Runs, Obeys, law),
  `proof/QLStatement/P04/Turing.lean` (TuringHalts).

## Round 2 (Corollary 8.3 for reader A)

Same common rules as above (time limit ~75 minutes each).
- **W4 `Fwd4.Ptc`: `fp_nat_of_ptc`, `fp_rat_of_ptc`** (stub `PtcIface.lean`). Reader A's `PolyTimeComputable`
  (a `POTM` that, given `encNat n` on its input tape, halts within `P(n)` steps on every path with the value's encoding
  on its work tape, `outputsWithin`) gives Anthropic's `QL.FP QL.unary _` (`PaperDefs/Common/Programs.lean:136`).
  Route: Anthropic's `QL.fp_iff_turing` (`proof/QL/Consistency/Turing/Basic.lean:89`; built:
  `QL.Consistency.Turing.Basic`) reduces `FP` to a Mathlib `TM2` machine (`TM2.PolyTimeStr`, polynomial on every
  string) that writes `true :: bitsOf (q n)` from `bitsOf (unary n)`. Pieces: (i) `unary n`'s string → `encNat n`;
  (ii) simulate reader A's machine (deterministic output: take the all-`false` coins, all paths give the same output)
  and leave its work-tape content; (iii) `encNat v` / `encRat r` → Anthropic's `bitsOf v` / `bitsOf r`; compose
  (`Rev4.Compose`'s `TM2Compose.Poly'.compPoly`, `runs/2026-12-04T0028Z/tm2/Compose.lean`). Run 1228Z's
  `runs/2026-12-11T1228Z/A/lat4/rev/Sim*.lean` simulates a reader-A `POTM` by a Bool `StackMachine` (acceptance only):
  adapt it to keep the work tape (or reuse its pieces). `Rev4.StrFP.lean` shows Anthropic's `Poly` combinators
  (`poly_encNat` etc.), which may give (i) and the encodings more cheaply than hand-built machines (e.g. `FP unary
  (fun n => encNat n)` by `Poly`, then a TM2 machine only for (ii)+(iii), and an `FP` composition lemma if Anthropic
  has one: search `proof/QL/Close/Short/`, `proof/QL/Poly/`). Rev4 modules are compiled in `/home/claude/lat-work`.
- **W5 `Fwd4.Cor83`: `cor83_A`** (stub `Cor83Iface.lean`). From `hmod` (the exact type of Anthropic's
  `moduli_turing`: `TuringModuli`, `proof/QLStatement/P04/Turing.lean:47`; `Admissible`, `dim`, `growing` in
  `proof/QLStatement/P04/Text/Moduli.lean:97-110`), `anth_to_potm_gapq` (`Compose4.lean`, compiled), `hN`, `hR`.
  Choose `C` from `hmod`; given `q' m' β β2`: frozen numbers `q n := max (q' n) 1` (NeZero for all `n`; equal to
  `q' n` eventually), `m'`, `b := β2`; `FP unary (fun n => (q n, m' n, β2 n))` from `hN`/`hR` and Anthropic's `Poly`
  pairing (`FP.poly`, `Poly.mk`, `Poly.fp`; `max` by a `Poly` combinator or `hN` applied to `fun n => max (q' n) 1`
  is NOT available, reader A computes `q'`, so use `Poly`). Then `TuringHalts` → `anth_to_potm_gapq` → `M'`. For large
  `n`: `Admissible` from reader A's conditions (`√(β2 n) = β n` since `β n > 0`; `dim c₀ n = (kOf c₀ n * n + 3) * n`
  by `Bridge4.largestExponent_A`); the frozen test from reader A's `O`: run 0428Z's `Thm12.lean` does exactly this for
  Theorem 1.2 (`obeysT`: `Kof (ocomp O f)` obeys the frozen test's class; `good_of_lweAdvantage` with `Bridge4.lwe_A`,
  `runs/2026-12-11T0228Z/A/lat4/bridge/Bridge4Lwe.lean:253`); `GapAnswered` + `Bridge4.lambda1_A` → reader A's
  `correctProb`, as in `Cor14aA.lean` (this run). If a reading condition does not give `Admissible` (e.g. a `≤` vs `<`),
  stop and report it with the Lean evidence.
