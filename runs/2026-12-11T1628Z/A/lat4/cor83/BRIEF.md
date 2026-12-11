# Writers' brief: A5 paper 4, Corollary 8.3 for reader A, the parameters (run 2026-12-11T1628Z, auditor)

Committed before any writer ran.

## Why

Reader A's Corollary 8.3 (`runs/2026-12-11T0028Z/A/lat4/A/reading.lean`, `ReaderLat4A.reading_cor_8_3`) assumes that
`q'`, `m'`, `β²` are computed from `n` in polynomial time by a reader-A machine (`PolyTimeComputable`: on input
`encNat n` the machine writes `encNat (q' n)` (resp. `encNat (m' n)`, `encRat (β2 n)`) on its work tape within
`P(n)` steps, on every path). Anthropic's kernel-checked `QL.P04.End.moduli_turing` (Corollary 8.3 on oracle Turing
machines) assumes `QL.FP QL.unary fun n => (q n, m n, b n)` with `q n ≠ 0` for all `n`. To derive reader A's
corollary from Anthropic's, a reader-A parameter machine must become an `FP` witness. Anthropic's kernel-checked
`QL.fp_iff_turing` (`proof/QL/Consistency/Turing/Basic.lean:89`) reduces `FP` to a Mathlib `TM2` machine. The
assembly is already checked against the stubs (`FPCheck.lean` in this folder, compiled): `sim_out` gives
`FP unary fun n => encNat (q' n)` (and the same for `m'`, `β²`), and `params_fp_of` turns these into the numbers.

Shared definitions (compiled, do not change them): `Defs.lean` (`Cor83.detCfg`, `Cor83.runOut`). The statements to
prove are in `Iface.lean` (stubs with `sorry`); copy your statement verbatim into your own file.

## How to compile

Each file is a module `Cor83.<Name>` from `<this folder>/<Name>.lean`. Compile ONE module with
`/home/claude/formalization/runs/2026-12-11T1628Z/A/lat4/cor83/compile.sh Cor83.<Name> <absolute path>`; it holds one
of two `flock` slots (two compiles at a time on this 2-core, 7 GB machine: never run `lean` or `lake` another way),
prints errors and the axioms lines, and writes the olean into `/home/claude/lat-work`. Imports available: Mathlib (rev
d13f23b, Lean 4.34.1), every module of Anthropic's `lattices` project (built: `PaperDefs.*`, `QL.*`, `QLStatement.*`,
…; source in `/home/claude/zeta/lattices/proof/` and `/home/claude/zeta/lattices/PaperDefs/`), `Readings.Lat4A`,
`Rev4.StackMachine`, `Rev4.Tau`, `Rev4.RevDefs`, `Rev4.CoinLaw`, `Cor83.Defs`, `Cor83.Iface`.
**Do not import `Rev4.SimMachine`, `Rev4.SimStep`, `Rev4.Sim` or anything importing them** (their built copies are
stale), **and never write `deriving instance … for` any `ReaderLat4A` type** (`Move`, `Kind`, `Sym`, …): a global
instance on a reader type clashes with run 0428Z's `Machine4` modules, which the closure imports too (run 1428Z lost
three CI round trips to this). Copying code from `runs/2026-12-11T1228Z/A/lat4/rev/Sim*.lean` into your own files under
your own namespace is fine and expected. End your file with `#print axioms` of each theorem you were asked for; the
result must show only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `axiom`, no `native_decide`. Write
only in this folder, in your own file(s) (`SimOut*.lean` for S, `Params*.lean` for D).

## S: `sim_out` (files `SimOut*.lean`, final module `Cor83.SimOut`)

```
theorem sim_out (M : POTM) (P : Polynomial ℕ) (hP : ∀ n : ℕ, haltsWithin M (encNat n) (P.eval n) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runOut M P))
```
Plain words: a stack machine (Bool stacks) that, on input `w`, (1) computes `n` = the number of `true`s in `w` and
lays out reader A's input `x = encNat n = selfDelim (Nat.bits n)` (least significant bit first; `selfDelim l` is each
bit `b` as `true, b`, then `false, false`) as the simulated read-only input tape (a binary counter incremented once per
`true` of `w` is one way); (2) simulates reader A's machine `M` (three tapes: the read-only two-way input tape holding
`x`, the work tape, the query tape; a `flip` state continues with the bit `false`; a `query` state continues with the
answer `false`; `accept`/`reject` stop; no step budget is needed: see below) exactly as `detCfg` does; (3) at the halt
writes `true` followed by `Rev4.TauM.code (tapeContent work)` (`code [] = [false]`, `code (b :: l) = true :: (bitCode
b ++ code l)`, `bitCode false = [false]`, `bitCode true = [true, false, false]`; `tapeContent` = the cells from 0 up to
the first blank) on the output stack, every other stack emptied. Running time: `M` halts within `P(n)` steps on every
path (`hP`), in particular on the path `detCfg` follows, so `detCfg M x (P.eval n) (initCfg M)` is a halted
configuration and the simulation stops after at most `P(n)` simulated steps with the same configuration (prove that
`detCfg` stays put once halted, and that `detCfg` with more fuel gives the same configuration once halted); each
simulated step costs a constant (or `O(size)`) number of stack-machine steps; `n ≤ |w|`, and `P` has natural
coefficients, so `P.eval n ≤ P.eval |w|` (copy `Rev4.eval_mono_nat`). The output must equal `runOut M P w`.

Tools: `runs/2026-12-04T0228Z/tm2/StackMachine.lean` (module `Rev4.StackMachine`) compiles a pure step function
(`StackMachine.Spec`: finite states, Bool stacks, per step pop at most one symbol from one stack, then halt or push
constant lists) to `TM2ComputableInPolyTime id id f` (`StackMachine.computable`); prove loops by evaluating
`StackMachine.step` (`step_run`, `Runs.trans`, `Runs.single`). The closest model is run 1228Z's simulator of a reader-A
machine (`runs/2026-12-11T1228Z/A/lat4/rev/SimMachine.lean`, `SimStep.lean`, `Sim.lean`: input tape as stacks,
`encL`/`lftL` representation, cleanup phase, size bounds `csize`, `runs_size`): it reads `x` from a self-delimited
prefix of the input and the coins after it and writes the accept bit; you change the front end (count to `encNat n`),
the coins (always `false`) and the back end (the work tape's content). The states of a `Spec` must form a `Fintype`
(`deriving Fintype` on your own inductive, or an `Equiv` to a sum/product of finite types and `Fintype.ofEquiv`; see
`SQ.toSum` in `SimMachine.lean`). Expected size: 600-1000 lines; split into several modules (`SimOutMachine`,
`SimOutStep`, …) and compile each as you go.

## D: `params_fp_of` (files `Params*.lean`, final module `Cor83.Params`)

```
theorem params_fp_of (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ)
    (hq : QL.FP QL.unary fun n => encNat (q' n))
    (hm : QL.FP QL.unary fun n => encNat (m' n))
    (hb : QL.FP QL.unary fun n => encRat (β2 n)) :
    QL.FP QL.unary fun n => (if q' n = 0 then 1 else q' n, m' n, β2 n)
```
Plain words: `FP` of reader A's strings of the three numbers gives `FP` of the numbers. Route: Anthropic's `Poly`
combinators. `QL.FP.poly` (`proof/QL/Close/Short/ToPoly.lean:98`) turns `FP x f` into `Poly (.given x) f`, and
`QL.Poly.fp` (`proof/QL/Close/Short/FP.lean:38`) turns `Poly (.given x) f` back into `FP x f`. Prove decoders:
from `Poly Γ fun i => encNat (a i)` get `Poly Γ a`, and from `Poly Γ fun i => encRat (r i)` get `Poly Γ r`
(`encNat a = selfDelim (Nat.bits a)`, `encInt z = selfDelim (decide (z < 0) :: Nat.bits z.natAbs)`,
`encRat r = encInt r.num ++ encNat r.den`; define a reader of a self-delimited prefix (pairs `true, b` give the bits,
the first `false` ends it, the rest is left over: compare `Rev4.splitSD` in `runs/2026-12-11T1228Z/A/lat4/rev/RevDefs.lean`)
and prove it inverts `selfDelim` on `selfDelim l ++ rest`). Useful combinators (search
`/home/claude/zeta/lattices/proof/QL/Data/` and `proof/QL/Poly/`): list folds and recursion
(`Data/Basic/Loop.lean`: `foldr'`, `listRec_*`, `foldl_*`), lists (`Data/Basic/List.lean`), `nat_ofBits` (used in
`Data/Read/Decode.lean:54`), `Poly.ite'` (`Poly/Basic.lean:46`), pairs (`Poly.mk`, `.fst`, `.snd`), integers and
rationals (`Data/Number/Int.lean`, `Rat.lean`). Run 1228Z's `runs/2026-12-11T1228Z/A/lat4/rev/StrFP.lean` is a worked
example of this DSL in the other direction (`poly_selfDelim`, `poly_encNat`, `.fp`). Expected size: 150-400 lines.
