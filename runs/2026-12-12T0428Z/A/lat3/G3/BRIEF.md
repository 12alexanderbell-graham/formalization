# Writers' brief: blind reader G's Theorem C (paper 3) from Anthropic's frozen `Theorem_C_detailed` (run 2026-12-12T0428Z, A5)

Committed with the stubs before the writers run.

## Goal

`G3.thmC_G (hC : QL.P03.Theorem_C_detailed) : type_of% @ReaderLat3G.reading_thm_C` (`Assembly.lean`, written by the
orchestrator against your stubs): blind reader G's reading `runs/2026-12-11T2228Z/A/lat3/readerG/reading.lean` (module
`Readings.Lat3G`) follows from Anthropic's frozen detailed statement (`/home/claude/outside/z23/lattices/PaperDetails/P03.lean`,
`Theorem_C_detailed`, line 400). Reader G gives the algorithm the truncated `b_i` as reduced rationals, without the
number `d` of digits; the detailed statement's decoder `M.inversion` (`PaperDetails/P03/Inversion.lean`) reads the `b_i`
only as rationals (`fracVec`), so the closure runs it with `P = |w|` digits (`samplesG`, `Defs.lean`).

## Pieces (statements fixed; prove them, do not change them)

| writer | file (module `G3.<File>`) | theorem | ingredients |
|---|---|---|---|
| P | `Parse.lean` | `fp_readerG` | a parser of reader G's word into the frozen decoder's input `⟨N, k, q, |w|, samplesG |w| A b, zQ z⟩` (clamped on other words) in Anthropic's `Poly` language, then the frozen `secret` (any `FP` one) and `encSecretZ`. Model: run 2226Z's `runs/2026-12-11T2228Z/A/lat3/F3/Parse.lean` (`fp_readerF`, reader F's word; read it first) and run 1828Z's `runs/2026-12-11T1828Z/A/lat3/C3/Parse*.lean`. Differences: reader G's `encNat` (2 bits per little-endian digit, separator `1,0`), signed integers, rationals as numerator then denominator, the header `k, N, q`, the matrix row by row; the residue `⌊b_i 2^P⌋` is `num · 2^P / den` for `num ≥ 0`, with `P` the length of the word. Clamp `N, k ≤ |w|` (and `1 ≤ N, k, q`) so the parsed input stays polynomial on every word, as `F3.r1_parse` does |
| Q | `Prob.lean` | `failProb_eq` | reader G's `failProb` = `Bridge3.failA` (run 1028Z, `runs/2026-12-11T1028Z/A/lat3/bridge/Bridge3Defs.lean`, module `Closure.Bridge3Defs`): reindex the matrix (`rowsG`, a bijection), `(Fintype.card …)⁻¹ = ((q:ℝ≥0∞)^(k*N))⁻¹`, `ReaderLat3G.nu α = ReaderLat3A.nu1 α` for `α > 0` (Mathlib `gaussianReal`, `gaussianPDF`; compare run 2228Z's `F3/Prob.lean` `contGauss_eq`), `bVal d A s e i = ⌊fract (innerModQ (a i) s + e i) 2^d⌋₊ / 2^d`, and the measure of the failure set as a finite sum over `j : Fin N → Fin (2^d)` of boxes (`Measure.pi_pi`, measurable sets of `ℝ`), then exchange `∑'` over `z` with the finite sums |
| S | `Sivp.lean` | `sivp_G` | reader G's SIVP solution gives reader A's (`ReaderLat3A.IsSIVPSolution (qaryPerp (colsOf A')) γ`, `runs/2026-12-11T0028Z/A/lat3/A/reading.lean` lines 456-482), then `Bridge3Final.sivpKernel_A` (`runs/2026-12-11T1028Z/A/lat3/bridge/Bridge3Final.lean:132`, module `Closure.Bridge3Final`). `colsOf (Matrix.of fun r i => ((A r i : ℕ) : ZMod q)) = fun i r => A r i`; `lambdaLast` is an `sInf` over a set that contains `z`'s own bound (nonempty), every real family in `qaryPerp` is a family of integer casts, reader G's `vecNorm` is reader A's `eNorm` on casts; `le_csInf`, `γ ≥ 1 > 0` |

Checked by the orchestrator before dispatch (each is true): `fp_readerG` (the frozen input written with `P = |w|` has
size polynomial in `|w|`: `N` residues of `|w|` bits, `N, k, log q ≤ |w|`); `failProb_eq` (both are the same sum: `A`
uniform, `z ∼ κ A`, `e` product Gaussian, the event depends on `e` only through the truncated integers); `sivp_G`
(`IsSIVP` ↔ reader A's form is proved; reader G's `∀ r` condition over integer families gives `‖z_i‖ ≤ γ λ_N`).

If you find a statement false, stop and report a counterexample instead of changing it.

## Builds (2 cores, 7 GB, shared)

- Compile your file with `./qcheck.sh <File>.lean` in this folder (against `/home/claude/lat-work`, which holds the
  committed stubs and is not rebuilt during the round). Never `lake build`; never write into `/home/claude/lat-work`
  or `/home/claude/outside`.
- Wait until `/tmp/claude-0/-home-claude-formalization/49177fb2-dccf-57bf-af30-2655a19bc5f4/scratchpad/g3build.log`
  contains `G3BUILD DONE` before the first `qcheck.sh` (`sleep 120` loops, not busy loops); read and write meanwhile.

## Rules

- Edit only your own file. Helpers in your file, namespace `G3`, prefixed with your writer letter (`p_…`, `q_…`, `s_…`).
- No `axiom`, `opaque`, `native_decide`, `implemented_by`; no `sorry` at the end; `#print axioms` of the main theorem:
  only `propext`, `Classical.choice`, `Quot.sound`.
- Read only: this brief, `Defs.lean`, the stubs, reader G's reading, the files named above, Anthropic's sources under
  `/home/claude/outside/z23/lattices`, Mathlib (`/home/claude/pin-lat/.lake/packages/mathlib`).
- Reply with: theorem proved, line count, the last line of `qcheck.sh`, anything false (with the reason).
