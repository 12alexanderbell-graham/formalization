# Writers' brief: A5 paper 3, Theorem C for blind reader A (run 2026-12-11T1828Z, second round)

Committed before any writer ran.

## Why

Paper 3's Theorem C (search LWE from approximate SIVP) is classical, so it needs no quantum machine. Anthropic's frozen
`QL.P03.Theorem_C` (`/home/claude/zeta/lattices/PaperDefs/P03.lean:370`, kernel-checked as `QL.P03.theorem_C`) gives a
decoder `secret` that is `FP` and finds the secret with the stated probability. Blind reader A
(`runs/2026-12-11T0028Z/A/lat3/A/reading.lean:676`, `reading_thm_C`) asks for its own classical stack machine
(`ReaderLat3A.Machine`: Bool stacks, `push`/`pop` with a three-way branch/`run`/`halt`, `IsClassical`, `TimeBound` on
every input, `successProb`) that, on reader A's string `inputC k N q t a j z`, writes the secret as `outC`. Run 1028Z
proved the probability bridges (`Bridge3.failA_eq`, `Bridge3Final.failC_A`, `sivpKernel_A`; folder
`runs/2026-12-11T1028Z/A/lat3/bridge/`). Missing: the machine. Shared definitions: `Defs.lean` here (`C3.InputC`,
`SecretFn`, `SecretFP`, `outC`); statements: `Iface.lean` (stubs). Copy yours VERBATIM (same name, namespace `C3`).

## How to compile

Module `C3.<Name>` from `<this folder>/<Name>.lean`:
`python3 /home/claude/formalization/runs/2026-12-11T1828Z/A/lat3/C3/c3_build.py C3.<Name>` (OK/FAIL and errors; log in
`/home/claude/lat-work/C3/<Name>.log`). Two compile slots on a 2-core, 7 GB machine shared with other writers: keep
files under about 400 lines (split into `C3.<Name>A`, `…B`, and import them). Lean 4.34.1, Mathlib d13f23b. Imports
available: Mathlib, Anthropic's `PaperDefs.*`, `CryptoDefs.*`, `ConsistencyDefs.*` and the `QL.*` modules already built
at the pin (`ls /home/claude/zeta/lattices/.lake/build/lib/lean/QL/...`; `QL.Consistency.Turing.Basic`, `.Oracle`,
`.Promise`, `QL.Data.*`, `QL.Close.*` are built; if you need another `QL` module that is not built, say so in your
report instead of building it), and every module of the replay manifest (`Readings.Lat3A`, `Closure.Bridge3*`,
`Rev4.*` incl. `Rev4.StackMachine`, `Rev4.Compose`, `Rev4.Tau`, `Machine4.*`, `Fwd4.*`, `B4.*`). Never run `lake`.
End with `#print axioms` of your theorem: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom`,
`native_decide`, `implemented_by`. Write only your own files in this folder. Report: modules, lines, the axioms line,
minutes, and whether your stub is false (say exactly why; never weaken it).

## X1 `machine_of_polyTimeStr` (final module `C3.Compile`)

Compile a polynomial-time Mathlib `TM2` machine (`Turing.TM2ComputableInPolyTime id id F` with Bool input and output,
as `Crypto.Complexity.TM2.PolyTimeStr F` unfolds; see `ConsistencyDefs/Turing.lean` and Mathlib
`Mathlib/Computability/TMComputable.lean`, `TuringMachine.lean` `TM2`) into reader A's `Machine`: each `TM2` stack of
`Γ k` symbols becomes a reader-A Bool stack with a fixed-width code per symbol (plus stack 0 = input, stack 1 = output:
copy the input onto the `TM2` input stack's encoding, and at the end decode the output stack onto stack 1); the
`TM2` label × statement position × local state `σ` (all finite) becomes the program counter (build the program on a
`Fintype` of labels and move it to `Fin (S + 1)` by `Fintype.equivFin`). Each `TM2` step is a bounded number of
reader-A instructions, so `TimeBound` is polynomial; the machine is deterministic, so `reach` is a point mass and
`successProb` is 1 when the halted output satisfies `good`. Mind `TimeBound` quantifies over all reachable
configurations of all steps (after `halt` the configuration repeats with no new time). Useful prior art:
`runs/2026-12-04T0028Z/tm2/Compose.lean` (`TM2Compose`, how this repository reasons about `TM2` runs) and
`runs/2026-12-04T0228Z/tm2/StackMachine.lean` (the reverse direction, a stack machine compiled to `TM2`).

## X2 `polyTimeStr_of_fp` (final module `C3.FPStr`)

`QL.fp_iff_turing` (`proof/QL/Consistency/Turing/Basic.lean:89`) gives `g` with `PolyTimeStr g` and
`true :: bitsOf (F s) <+: g (bitsOf s)`. Compose (`TM2Compose.Poly'.compPoly`, run 2026-12-04T0028Z) an encoder
`s ↦ bitsOf s` before `g` and a decoder after it that reads `true :: bitsOf l ++ junk` and returns `l` (any output on
other strings, but polynomial time on every string). Run 1228Z's `Rev4.Tau` (`runs/2026-12-11T1228Z/A/lat4/rev/Tau.lean`:
`code`, `prefixCode_enc_list`, `bitsOf_pair`, the `transducer` framework, `tau_poly`) does exactly this kind of
encoding and decoding for pairs: reuse it.

## X3 `fp_readerC` (final module `C3.Parse`)

Write `F` in Anthropic's `Poly` language (`/home/claude/zeta/lattices/QL/Data/`, `QL/Close/`; examples:
`runs/2026-12-11T1228Z/A/lat4/rev/StrFP.lean`, run 1828Z's `runs/2026-12-11T1828Z/A/lat4/B4/StrFPB.lean`, and the
decoders `rdB`, `decRatB` of `runs/2026-12-11T1628Z/A/gates/GatesBComputed.lean`): parse reader A's `encNat` (unary
length, `false`, binary msb first: `natBits`) and `encInt` fields of `inputC` into `(N, k, q, t, samples, z)`, compose
with the frozen `secret` through `hsec` (look for how `Poly` composes with an `FP` hypothesis), and write `outC`. Only
the values on strings `inputC …` with `1 ≤ k, 1 ≤ N, 1 ≤ q` are specified; elsewhere any value, but `F` must be one
`FP` function of the whole string (so a malformed string must still be handled in polynomial time). The sample is
`Bridge3.toSamplesC a j` (entries as `ZMod q`, `ZMod (2^t)`), the SIVP solution `fun i l => (z i l : ℚ)`.
