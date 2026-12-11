# Writers' brief: A5 paper 4, reader B's Corollary 1.4 (a) and (b) (run 2026-12-11T1828Z)

Committed before any writer ran.

## Why

Anthropic's frozen Corollary 1.4 (`/home/claude/zeta/lattices/PaperDefs/P04.lean`, `QL.P04.EncryptionFromGapSVP`,
`Corollary_1_4a`, `Corollary_1_4b`) quantifies over adversaries that are `QL.Cryptography.PPTInParameter` and hands back
an oracle-free `PolyOracleProgram`. Blind reader B (`runs/2026-12-11T0028Z/A/lat4/B/reading.lean`, `reading_cor_1_4a`,
`reading_cor_1_4b`) quantifies over its own adversaries (`ReaderLat4B.PPTAdversary`: an `OracleTM` with a clock
`a·|w|^e` on every word) and asks for its own `GapSolverAt` machine. Run 2026-12-11T1428Z closed reader A's version of
both corollaries; this round does reader B's. Two directions:

* reverse (adversary): a reader-B adversary becomes a frozen `PPTInParameter` adversary. Anthropic's kernel-checked
  `QL.ppt_iff_turing` reduces `PPT` to a Mathlib `TM2` machine that computes the output from the input and the coins,
  plus the coin law. Pieces W1, W2, W3. Run 1228Z did exactly this for reader A (`runs/2026-12-11T1228Z/A/lat4/rev/`):
  read its files first; yours are the same with reader B's machine and reader B's word.
* forward (algorithm): Anthropic's frozen algorithm becomes a reader-B `OracleTM`. Run 0828Z's chain
  (`Machine4.anth_to_otmB_enc`, `runs/2026-12-11T0828Z/A/lat4/machineB/BCompose.lean`) does it for Theorem 1.2's input
  word; Corollary 1.4's word is shorter (`encGap [n] [d] B`), so a new input translator is needed. Piece W4.

Shared definitions (compiled, do not change them): `Defs.lean` in this folder (`B4.symBits`, `wordBits`, `bitsWord`,
`bitsWord_wordBits`, `wordBits_length`, `detRunB`, `detAccB`, `simOutB`, `readerStrB`, `StrFPB`, `StrCoinsFPB`). The
statements to prove are in `Iface.lean` (stubs with `sorry`). Copy your statement(s) VERBATIM (same names, namespace
`B4`) into your own file(s).

## How to compile

Each file is a module `B4.<Name>` from `<this folder>/<Name>.lean`. Compile with
`python3 /home/claude/formalization/runs/2026-12-11T1828Z/A/lat4/B4/b4_build.py B4.<Name>` (it compiles the module and
anything it imports that changed, prints `OK`/`FAIL` with the errors; the full log is
`/home/claude/lat-work/B4/<Name>.log`). It uses one of two `flock` slots: the machine has 2 cores and 7 GB and other
writers compile at the same time, so a compile may wait. Keep files under about 400 lines each (split into modules
`B4.<Name>A`, `B4.<Name>B`, … and import them) so a single compile stays short. Toolchain: Lean 4.34.1, Mathlib
d13f23b. Imports available: Mathlib, Anthropic's `PaperDefs.*`, `CryptoDefs.*` and (once its background build finishes,
check `ls /home/claude/zeta/lattices/.lake/build/lib/lean/QL/Close/Short/FP.olean`) `QL.*`; every module of the replay
manifest (`Readings.Lat4A/B`, `Closure.Bridge4*`, `Machine4.*` of runs 0428Z and 0828Z, `Rev4.*`, `Fwd4.*`); b4_build
builds them on demand. Never run `lake build` yourself. End your file with `#print axioms` of each theorem you were
asked for; the result must show only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `axiom`, no
`native_decide`, no `implemented_by`. Write only in this folder, in your own file(s). Do not edit `Defs.lean`,
`Iface.lean`, or any earlier run's file. When done, report: module names, line counts, the axioms lines, minutes.

## W1: `pAcc_bounds`, `coin_lawB` (file `CoinLawB.lean`, module `B4.CoinLawB`, import `B4.Defs`)

Template: `runs/2026-12-11T1228Z/A/lat4/rev/CoinLaw.lean` (reader A). Plain words: `pAcc` is in `[0, 1]` when the oracle
is (induction on the fuel). A reader-B machine that halts within `N` steps on every branch (`RunsWithin M w N`, i.e.
`haltsBy M w N (initCfg M)`), run with `noOracle` (answer `true` with probability 0), accepts within fuel `N` with
probability equal to the fraction of coin strings of length `L ≥ N` along which `detRunB` accepts. Route: induction on
`N` generalizing the configuration and `L` (`haltsBy … N c`, `N ≤ L`); at `.coin g`, `coins (L'+1)` is a fair bit then
`coins L'` (see how `CoinLaw.lean` unfolds `QL.Cryptography.coins`); at `.det` and `.ask` the coins are untouched
(`noOracle u = 0`, so `pOut` at `.ask` is the `false` branch); `clampP` is the identity on `[0,1]`.

## W2: `simB` (files `SimB*.lean`, final module `B4.SimB`)

Template: run 1228Z's `Rev4.sim` (`Sim.lean`, `SimMachine.lean`, `SimStep.lean`, `RevDefs.lean`), which simulates
reader A's machine by a `Rev4.StackMachine.Spec` (finite states, Bool stacks, per step pop at most one symbol from one
stack, then halt or push constant lists) compiled by `StackMachine.computable` to `TM2ComputableInPolyTime id id f`.
Plain words: the machine reads `x`, splits reader A's self-delimited string `s` from the coins (`Rev4.splitSD`), decodes
`s` three bits a symbol (`bitsWord`) into reader B's word `w`, and simulates reader B's machine `M` on `w` along the
coins (a `flip` pops the next coin, `false` when none is left; an `ask` continues with answer `false`, after blanking the
query tape and putting its head at cell 0, as `ReaderLat4B.next` does), then writes `Rev4.outBits` of the accept bit
(`false` if `M` has not halted within `a·|w|^e` steps). Reader B's tapes are indexed by `ℤ`, blank outside a finite
set: keep each tape (input, work, query) as two stacks, the cells left of the head (nearest first) and the head cell and
cells right of it (nearest first), with an empty stack reading blank; a move pops from one stack and pushes onto the
other (push `blank` when the popped-from stack is empty); then no head position is stored. Encode a `Sym` on a stack by
its three bits `symBits`. Blanking the query tape empties its two stacks (pop until empty: the total cost is at most the
number of symbols written, so the time stays polynomial). Since `hM` bounds every branch by `a·|w|^e ≤ a·|x|^e`, you can
run `M` until it halts (no step counter needed) and prove the result equals `detAccB … (a * |w|^e) …`; the time bound
must hold for EVERY input `x` (any bits; `bitsWord` of any list is some word, possibly with blanks, and `hM` holds for
every word). Do not compute the query word (`wordFrom`): the answer is `false` regardless.

## W3: `strFPB_const`, `strCoinsFPB_const`, `strFPB_largest`, `strCoinsFPB_largest` (file `StrFPB.lean`)

Template: `runs/2026-12-11T1228Z/A/lat4/rev/StrFP.lean` (constant `k`) and
`runs/2026-12-11T1428Z/A/lat4/fwd/StrFPb.lean` (`k = largestExponent c₀`, by `nat_log`, `nat_clog`, `nat_pow`). Prove one
generic `poly_readerStrB` with `Poly Γ k` for the dimension factor, then the four. Reader B's word (`encRegev`) writes
naturals most significant bit first (`ReaderLat4B.encNat`: `(Nat.bits n).reverse`, `0` is `[zero]`), each followed by
`sep`, and `wordBits` turns each symbol into three bits; look in Anthropic's `QL/Data/` (`/home/claude/zeta/lattices/QL/`)
for the `Poly` combinators you need (`list_map`, `list_reverse`, `ite`, `nat_bits`, `list_flatMap`, …; grep for
`theorem Poly.` and `protected theorem`). The `QL.*` modules are built in the background; wait for
`QL/Close/Short/FP.olean` before your first compile (read the sources meanwhile).

## W4: `inputGapB'` (files `InpG*.lean`, final module `B4.InpG`)

Template: run 0828Z's writer IB (`runs/2026-12-11T0828Z/A/lat4/machineB/InpB.lean` … `InpB7.lean`, `Machine4.inputXdB'`),
a `Machine4.Spec` stack machine with `g (bEnc (encGap [n, k, m, p, q] [a2, d0] B)) = bitsOf ((n,q,k,m,p,a2), B, d0)`, and
run 1428Z's `Fwd4.inputGap'` (`runs/2026-12-11T1428Z/A/lat4/fwd/Gap*.lean`), which writes Anthropic's string of a pair
`(matrix, d)` for reader A's word. Yours: `g (bEnc (encGap [n] [d0] B)) = bitsOf ((B : RatMatrix n n), d0)`: reader B's
header is the one number `n` then the one rational `d0`, then the matrix row-major (reader B's columns are Anthropic's
columns: no transpose); the output is Anthropic's string of the pair `(B, d0)` (look at how `QL.bitsOf` of a pair, of a
`RatMatrix`, of a `ℚ` are defined, and at how InpB and Gap produce them). Reuse as much of InpB's parsing as fits (import
its modules; do not copy them). `T.Computes … g a d` is the polynomial-time halting on EVERY input (see `Machine4.Spec`,
`Computes` in `runs/2026-12-11T0428Z/A/lat4/machine/DefsC.lean`).
