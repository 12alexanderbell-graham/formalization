# Writers' brief: A5 paper 4, reverse direction for reader A (run 2026-12-11T1228Z, auditor)

Committed before any writer ran.

## Why

Anthropic's frozen Corollary 1.4 (`PaperDefs/P04.lean`, `QL.P04.EncryptionFromGapSVP`) quantifies over adversaries that
are `QL.Cryptography.PPTInParameter`: Anthropic's word machine reading a random tape. Reader A
(`runs/2026-12-11T0028Z/A/lat4/A/reading.lean`) quantifies over its own probabilistic oracle Turing machines
(`ReaderLat4A.POTM` with `PolyTime`). To derive reader A's corollary from the frozen one, a reader-A adversary must
become a frozen adversary. Anthropic's kernel-checked `QL.ppt_iff_turing` (`proof/QL/Consistency/Turing/Promise.lean`)
says `PPT x K` iff a Mathlib `TM2` machine in polynomial time writes `true :: bitsOf (f i r)` from `bitsOf (x i, r)`
and `K i` is the image of `polyIn c (x i)` fair coins under `f i`. The frozen adversary with reader A's acceptance
function is `Bridge4.advA` (run 0228Z). This round proves the two machine-independent pieces and one translator.

Shared definitions (compiled at Anthropic's pin, do not change them): `RevDefs.lean` in this folder (`Rev4.detRun`,
`detAcc`, `splitSD`, `outBits`, `simOut`, `splitSD_selfDelim`, `outBits_eq`). The statements to prove are in
`RevIface.lean` (stubs with `sorry`); copy each statement verbatim into your own file.

## How to compile

Each file is a module `Rev4.<Name>` from `<this folder>/<Name>.lean`. Compile ONE module with
`/home/claude/formalization/runs/2026-12-11T1228Z/A/lat4/rev/compileR.sh Rev4.<Name> <absolute path>`; it holds one
of two `flock` slots (two compiles at a time on this 2-core, 7 GB machine), prints errors and the axioms lines, and
writes the olean into `/home/claude/lat-work`, where `Rev4.RevDefs`, `Rev4.StackMachine`, `Rev4.Compose`,
`Readings.Lat4A`, `Readings.Lat4B` and `Closure.Bridge4Defs` are already built. Imports available: Mathlib (rev
d13f23b, Lean 4.34.1), Anthropic's `PaperDefs.*`, `CryptoDefs.*` (built), the modules just named. Do not import any
other Anthropic module (not built). Never compile with `lake build` in the outside clone. End your file with
`#print axioms` of each theorem you were asked for; the result must show only `propext`, `Classical.choice`,
`Quot.sound`. No `sorry`, no `axiom`, no `native_decide`. Write only in this folder, in your own file(s).

Tips from earlier runs: `ContDiff`-free here. In this Mathlib `Finset.sum_*`, `PMF.bind_apply`, `PMF.map_apply`,
`tsum_fintype` work as usual. For machines, `runs/2026-12-04T0228Z/tm2/StackMachine.lean` (module
`Rev4.StackMachine`) compiles a pure step function (`StackMachine.Spec`: finite states, Bool stacks, per step pop at
most one symbol from one stack, then halt or push constant lists) to `TM2ComputableInPolyTime id id f`
(`StackMachine.computable`); prove loops by evaluating `StackMachine.step` (`step_run`, `Runs.trans`, `Runs.single`).
Examples of complete machines built this way: `runs/2026-12-04T0228Z/tm2/Machines.lean`, `Machines2.lean`,
`Machines3.lean`, `runs/2026-12-04T0228Z/O/indepsets/TransC.lean`. The states of a `Spec` must form a `Fintype`
(`StackMachine.tm` needs `[Fintype Q]`); define them as an inductive type with `deriving Fintype` where possible
(enum-like inductives with arguments of finite types; if `deriving Fintype` fails, give an `Equiv` to a sum/product of
finite types and use `Fintype.ofEquiv`).

## W1: `coin_law` (file `CoinLaw.lean`, module `Rev4.CoinLaw`, import `Rev4.RevDefs`)

```
theorem coin_law (M : POTM) (x : List Bool) (N L : ℕ) (hN : haltsWithin M x N (initCfg M)) (hL : N ≤ L) :
    PMF.bernoulli (Bridge4.clampP (outProb M noOracle x true)) (Bridge4.clampP_le_one _) =
      (QL.Cryptography.coins L).map (detAcc M x N)
```
Plain words: a reader-A machine that halts within `N` steps on every path, run with the oracle that rejects every
query (`noOracle`, acceptance probability 0, so every query is answered `false` with probability 1), accepts with
probability equal to the fraction of coin strings of length `L ≥ N` along which `detRun` accepts. Suggested route:
(1) `haltProb` is monotone in the step count and constant from `N` on when `haltsWithin N` (so `outProb` = `haltProb …
N (initCfg M)`, via `ciSup` of an eventually constant monotone sequence, or `le_antisymm` with `ciSup_le`/`le_ciSup`
and boundedness `haltProb ≤ 1`); (2) by induction on `N` generalizing `c` and `L`: for `haltsWithin M x N c` and
`N ≤ L`, `(coins L).map (fun r => (detRun M x N r c).getD false)` is the Bernoulli law of `haltProb M noOracle x true
N c` (at a `flip`, `coins (L'+1) = fair.bind fun b => (coins L').map (b :: ·)`, and `detRun` reads `b` and continues on
`L'` coins; at a `compute` or `query` step the coins are untouched and `L` stays ≥ `N`: use that `detRun` with a longer
coin list beyond what is read... careful: at `compute`/`query` steps `L` does not shrink while `N` does, so state the
induction with `N ≤ L`, not `N = L`); (3) `haltProb … true` is in `[0, 1]` so `clampP` is the identity on it. Also
prove and export the helper `haltProb_le_one`/`haltProb_nonneg` if you need them. Expected size: 150-300 lines.

## W2: `sim` (files `Sim*.lean`, final module `Rev4.Sim` importing `Rev4.RevDefs` and `Rev4.StackMachine`)

```
theorem sim (M : POTM) (P : Polynomial ℕ) (hP : ∀ x, haltsWithin M x (P.eval x.length) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (simOut M P))
```
Plain words: a stack machine (Bool stacks) that, on input `w`, reads reader A's self-delimited string `x`
(`splitSD w`), keeps the coins that follow on the input stack, simulates reader A's machine `M` (three tapes: the
read-only two-way input tape holding `x`, the work tape, the query tape; `flip` pops the next coin from the input
stack, `false` when it is empty; `query` continues with the answer `false`; `accept`/`reject` stop), then empties
every stack except the output stack and leaves `outBits b` on it, `b` the accept bit. It must halt on EVERY input `w`
(also malformed ones: `splitSD` defines what is read) within a polynomial in `|w|`: the machine `M` halts within
`P.eval |x|` steps on every path (`hP`), each step of `M` costs a constant number of stack-machine steps, and
`P.eval |x| ≤ P.eval |w|` (`|x| ≤ |w|`, `P` has natural coefficients, so it is monotone: `Polynomial.eval_mono`-type
lemmas or induction on the polynomial). The output must equal `simOut M P w`, which runs `detRun` with fuel
`P.eval |x|`; since `M` halts within that fuel on the path of these coins, the machine's halting state gives the same
bit (prove `detRun` with more fuel gives the same answer once it is `some`, or relate directly).
Suggested representation: each tape as two stacks (cells left of the head, nearest on top; the head cell and those to
its right, head on top; an empty right stack reads blank), a cell `Sym = Option Bool` as two bits on the stack
(`none` ↦ `false, false`; `some b` ↦ `true, b`); simulation invariant: for every cell index `i`, the represented
tape reads `readT t i` (reader A's tape is a `List Sym` padded with blanks; relate through `readT` only, not list
equality, since writes extend with blanks); the input tape holds `x` (cells `some x[i]`, blank beyond). Moving left
at cell 0 stays (`Move.apply`). Structure the proof by phases (parse `x` onto a temporary stack and transfer it to
the input tape; simulate; clear the stacks and write `outBits`), each phase a `Runs` lemma with an explicit step
count, then assemble with `StackMachine.computable`. Split into several files if a file gets long (`SimMachine`,
`SimStep`, `SimRun`, `Sim`), compiled in order. Expected size: 600-1200 lines; work steadily, compile often.

## W3: the prefix-code translator (file `Tau.lean`, module `Rev4.Tau`, import `Rev4.RevDefs`, `Rev4.StackMachine`)

Define `tau : List Bool → List Bool` (total; any value on malformed input) and prove
```
theorem tau_spec (s r junk : List Bool) : tau (true :: QL.bitsOf (s, r) ++ junk) = ReaderLat4A.selfDelim s ++ r
theorem tau_poly : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) tau)
```
Plain words: Anthropic writes a pair as a tree node of its two components and a list of bits as the right comb of the
bit trees (`PaperDefs/Common/Encodings.lean` in `/home/claude/outside/z23/lattices`: `BinaryTree.prefixCode`,
`bit`, `list`, `Enc (α × β)`, `Enc (List α)`, `Enc Bool`), so `QL.bitsOf (s, r) = true :: (code s ++ code r)` with
`code [] = [false]`, `code (b :: l) = true :: (bitCode b ++ code l)`, `bitCode false = [false]`,
`bitCode true = [true, false, false]` (check this by `rfl`/`simp` lemmas first). The machine reads the leading `true`,
the pair's `true`, then `s` and `r` bit by bit, writes `true, b` for each bit of `s`, then `false, false`, then the
bits of `r`, ignores (and pops away) whatever follows, and halts in time linear in `|w|`. The output stack must hold
the output with its first bit on top, so write to a temporary stack and move it over at the end, or push in the
right order. Every stack other than the output stack must be empty at the halt (`StackMachine.computable`).
Expected size: 250-500 lines.

## Round 2 (after W1-W3 finished, all proved)

Shared: `RevDefs2.lean` (`View k n`, `readerStr`, `StrFP k`, `StrCoinsFP k`); stub `RevAssembly.lean`. Anthropic's
proof modules in the import closure of `QL.Consistency.Turing.Promise` (1003 modules, incl. `QL.Close.Short.FP`, the
`Poly` library it uses, `QL.Consistency.Turing.Basic` with `fp_iff_turing`) are now built in the outside clone and may
be imported. Another Anthropic module may be built with
`cd /home/claude/outside/z23/lattices && nice -n 19 lake build <Module>` (one at a time; it can take long).

### W5: `advA_ppt` (file `RevAssembly.lean`, module `Rev4.RevAssembly`; replace the `sorry`)
Statement as in the stub: given `StrFP k`, `StrCoinsFP k` and a polynomial-time reader-A adversary, the frozen
adversary `Bridge4.advA (outProb Adv noOracle · true)` is `PPTInParameter`. Route: `QL.ppt_iff_turing.2` with
`g := simOut Adv P ∘ tau ∘ g₁` (`g₁` from `QL.fp_iff_turing.1 h2`; compose `TM2ComputableInPolyTime`s with
`TM2Compose.Poly'.compPoly` from `Rev4.Compose`), `f ⟨n, v⟩ r := detAcc Adv (readerStr v) (P.eval |readerStr v|) r`,
law by `coin_law` with `L = polyIn c (unary n, v) ≥ P.eval |readerStr v|`. That needs a `c`: `|readerStr v|` is
polynomial in `|bitsOf (unary n, v)|` because the `TM2` machine of `QL.fp_iff_turing.1 h1` writes `true :: bitsOf
(readerStr v)` in polynomial time and a machine's output is at most a constant times its time longer than nothing
(`TM2Compose.output_length_le` in `Rev4.Compose`), and `|s| ≤ |bitsOf s|` for a list of bits. Mind that
`PolyTime Adv` gives `haltsWithin` at `P.eval x.length` for reader A's `Polynomial ℕ`; `polyIn c x = (|bitsOf x| +
1)^c`. Expected size: 150-350 lines.

### W4: `StrFP` and `StrCoinsFP` for constant `k` (file `StrFP.lean`, module `Rev4.StrFP`)
```
theorem strFP_const (k : ℕ) : StrFP (fun _ => k)
theorem strCoinsFP_const (k : ℕ) : StrCoinsFP (fun _ => k)
```
Plain words: from Anthropic's string of `1^n` and a view of Regev's scheme, a polynomial-time program writes reader
A's string of the view (numbers in reader A's self-delimited binary, `ReaderLat4A.encNat`; the view's entries as their
representatives `ZMod.val`). Route: Anthropic's `Poly` library (`QL.Poly.exists_fp`/`Poly.fp` in
`proof/QL/Close/Short/FP.lean`: `Poly (.given x) f → FP x f`; combinators in `proof/QL/Poly/**`, e.g. `Poly.given`,
`Poly.head`, tuples in `QL/Poly/Given/Tuple.lean`; look for existing `Poly` proofs about `Nat.bits`, lists, `List.ofFn`,
`ZMod.val`, appends, maps, and the `poly` tactic). Or `QL.fp_iff_turing.2` with a stack machine of your own if that is
shorter. First find how Anthropic proves `FP`/`Poly` of similar encoding functions (grep `Poly (.given` in
`proof/QL`), report the plan in your first compile of a small lemma, then build up. If one of the two is out of reach
in the time, prove the other and report exactly what blocks.
