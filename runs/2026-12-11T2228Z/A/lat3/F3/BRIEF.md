# Writers' brief: blind reader F's Theorem C (paper 3) from Anthropic's frozen `Theorem_C` (run 2026-12-11T2228Z, A5)

Committed with the stubs before the writers run.

## Goal

`F3.thmC_F (hC : QL.P03.Theorem_C) : type_of% @ReaderLat3F.reading_thm_C` (file `Assembly.lean`): the blind reading
`runs/2026-12-11T2228Z/A/lat3/readerF/reading.lean` (module `Readings.Lat3F`) follows in Lean from Anthropic's frozen
statement (`/home/claude/outside/z23/lattices/PaperDefs/P03.lean`, `Theorem_C`, line 370). Readers A and B of this
claim failed because they wrote the truncated `b_i` unpadded; reader F writes exactly `t` digits each, so the frozen
decoder (polynomial in its own input, which carries `t` bits per `b_i`) is polynomial in reader F's word too.

## Pieces (statements fixed; prove them, do not change them)

| writer | file (module `F3.<File>`) | theorem(s) | ingredients |
|---|---|---|---|
| R1 | `Parse.lean` | `fp_readerF` | a parser of reader F's `inputWord` into the frozen decoder's input, in Anthropic's `Poly` language, then the frozen `secret` (any `FP` one) and reader F's `encSecret`. Model: run 1828Z's parser for reader A, `runs/2026-12-11T1828Z/A/lat3/C3/Parse*.lean` (read it first; its `fp_readerC_short` needed `t ≤ |input|`, which reader F's word gives for free: each `b_i` is `t` digits). Imports of Anthropic proof modules (`QL.Close.Short.FP`, `QL.Data.*`, ...) are being built; see "Builds" |
| R2 | `Machine.lean` | `machineF`, `outputs_unique` | a polynomial-time Mathlib `TM2` machine (`Crypto.Complexity.TM2.PolyTimeStr F`, i.e. `TM2ComputableInPolyTime id id F`) as reader F's `Machine`: one extra stack for the coins (never read), and **finite alphabets on every stack** (reader F demands `Fintype (Γ k)` for all `k`; Mathlib's `FinTM2` only for the input stack). Route 1: restrict each `Γ k` to the finite set of symbols the program can push (finitely many labels, states, and statements; `push k f` only pushes `f s`, `s : σ` finite) plus the input symbols, and simulate step by step. Route 2: run 1828Z's `C3.machine_of_polyTimeStr` (`runs/2026-12-11T1828Z/A/lat3/C3/Compile*.lean`) already compiles any such machine to reader A's binary stack machine; see how it handled the alphabets. Your choice |
| R3 | `Prob.lean` | `contGauss_eq`, `hyps_B`, `sivp_B` | reader F's probability space and SIVP condition in blind reader B's form, so that run 1028Z's `Bridge3.failC_B` and `Bridge3.condSIVP_B` (`runs/2026-12-11T1028Z/A/lat3/bridge/Bridge3CondB.lean`, module `Closure.Bridge3Final`) apply: `ν_α` as `gaussianReal 0 (α²/2π)`; measurability of the discrete `A`, `Z` from their measurable fibres; conditional independence from singletons `Z₀` to sets `T` (countable sums); reader F's `λ_N` (integer vectors) equals reader B's (real vectors of the lattice) |
| R4 | `Assembly.lean` | `thmC_F` | from the three pieces (their stubs) and run 1828Z's `C3.polyTimeStr_of_fp`, `C3.thmC_const` (constant `max |C| 1`), run 1028Z's `failC_B`, `condSIVP_B`, `sivpKernel_B`; model: run 1828Z's `C3.thmC_A` (`runs/2026-12-11T1828Z/A/lat3/C3/ThmCA.lean`), which did the same glue for reader A. Left to you: `failFrac` of a machine that ignores its coins is `0` or `1` (`outputs_unique`); the failure sum over words is `P {F word ≠ encSecret s}` (measurable fibres of the word: `A`, `Z` discrete, the digits a measurable function of `e`); `truncDigits t (bVal …) = digitsOf t (lweTrunc t …)`; `encSecret` injective; `samplesF t A j = Bridge3.sampleB t s (colsF ∘ A) e` |

Checked by the orchestrator before dispatch (each is true): `contGauss α = gaussianReal 0 (α²/(2π))` for `α > 0`
(`√(2π·α²/2π) = α`); `hyps_B` (fibres of `colsF ∘ A` are fibres of `A`; `(q^(kN))⁻¹ = ((q^k)^N)⁻¹`); `sivp_B` (same
vectors, same `λ_N`); `outputs_unique` (a halted configuration steps to `none`); `fp_readerF` (the frozen input is
polynomial in reader F's word: `N k log q ≤ (|w|)²`, `t ≤ |w|`); `thmC_F`.

If you find a statement false, stop and report a counterexample instead of changing it.

## Builds (2 cores, 7 GB, shared)

- Compile your file with `./qcheck.sh <File>.lean` in this folder (against `/home/claude/lat-work`, which holds the
  committed stubs and is not rebuilt during the round). Never `lake build`; never write into `/home/claude/lat-work`.
- Anthropic's proof modules are building in the background (`/home/claude/zeta/lattices`). R1's imports need the
  `QL.Close.*`, `QL.Data.*` modules: wait until the file
  `/tmp/claude-0/-home-claude-formalization/c869bfc9-3f59-5b73-a461-67f03b193e9a/scratchpad/latbuild3.log` contains
  `BUILD3 DONE`. R2 needs `ConsistencyDefs.Turing` (built early in that build: wait until
  `/home/claude/zeta/lattices/.lake/build/lib/lean/ConsistencyDefs/Turing.olean` exists). R4 needs `C3.ThmCA` and the
  `F3.Machine` stub in lat-work: wait until `.../scratchpad/build4.log` contains `BUILD4 DONE`. Until then, read and
  write; check `sleep 120` loops, not busy loops.

## Rules

- Edit only your own file. Helpers in your file, namespace `F3`, prefixed with your writer letter (`r2_…`).
- No `axiom`, `opaque`, `native_decide`, `implemented_by`; no `sorry` at the end; `#print axioms` each main theorem:
  only `propext`, `Classical.choice`, `Quot.sound`.
- Read only: this brief, `Defs.lean`, the stubs, the reading `runs/2026-12-11T2228Z/A/lat3/readerF/reading.lean`, the
  run 1828Z `C3/` folder, the run 1028Z `bridge/` folder, reader B's reading `runs/2026-12-11T0028Z/A/lat3/B/reading.lean`
  (for the names `failC_B` uses), Anthropic's sources and Mathlib.
- Reply with: theorems proved, line count, the last line of `qcheck.sh`, anything false (with the reason).
