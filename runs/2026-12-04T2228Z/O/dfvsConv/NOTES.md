# DFVS output converter (O155 reader B): state at the end of run 2026-12-04T2228Z's fork

Continues `runs/2026-12-04T2028Z/O/dfvsConv/NOTES.md` (items 1–3 of its list are now done). All modules below
compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b) as one clean chain (`compile_closure.sh` with `PIN`), no
`sorry`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `DCellA.lean` (`Closure.DFConvCellA`, imports `Closure.DFConvSkip`): `rep_cons`; `aE_run` (drain `I` into `T`,
  `eq := eq && (i = 0)`), `aM_run` (`T` back onto `I`, then `bS`), `aT_run` (the `aT`/`aR` loop: `eq && (a'+1 = i')`,
  record bits onto `E'`), **`aPart`** (from `aS fd`, record `ur a` on stack 0, `I = true^i`, `T = []`: reach
  `bS fd (decide (a = i))`, record reversed onto `E'`, `I`, `T` restored).
- `DCellB.lean` (`Closure.DFConvCellB`): the same for the second endpoint against `J` (stack 9): `bE_run`, `bM_run`
  (ends in `aS (fd || eq)`), `bT_run`, **`bPart`** (`aS (fd || (eq && decide (b = j)))`).
- `DCell.lean` (`Closure.DFConvCell`): `arcsW as = as.flatMap (ur e.1 ++ ur e.2)`; `recPart` (one arc record),
  `arcLoop` (all records: `ce (fd || decide ((i, j) ∈ as))`, stack 0 empty, records reversed on `E'`), `ce_run`
  (restore stack 0, push the bit on `O`, `J += 1`), **`cell_run`** (NOTES item 1: `colS` → `colS`, one column
  consumed, `decide ((i, j) ∈ as)` pushed on `O`, `J = true^(j+1)`).
- `DRows.lean` (`Closure.DFConvRows`): `rowBits as i j c` (columns `j … j+c-1` of row `i`), `colLoop`, `jC_run`,
  `cp1_run`, `cp2_run`, `colS_end`, **`row_run`**, `tableBits as n i R`, **`rowLoop`** (NOTES item 2: `rowS` with
  `Rr = true^R`, `Cn = true^n`, `I = true^i` → `fin`, rows `i … i+R-1` pushed reversed on `O`, `Rr` empty,
  `I = true^(i+R)`).
- `DValid.lean` (`Closure.DFConvValid`, also imports `ComparatorChallenges.DirectedFeedback`): `tableF G` (the
  frozen digraph's full table over `Fin n`, row-major), `out wk I = encN n ++ tableF G ++ (if wk then encN k else [])`,
  `arcsN`, `tableBits_eq` (`tableBits (arcsN G) n 0 n = tableF G`), `bits_eq` (`GapInstance.bits I` split into
  `ur k`, `ur n`, the names, `ur m`, `arcsW (arcsN G)`), `dr_run`, `drain_aux`, `drain`, `fl_run`, `fin_step`,
  **`run_valid wk I : Reach wk (init I.bits) (.done (Function.update (fun _ => []) 13 (out wk I)))`** (NOTES item 3).
  Note `encN` is reader B's `encNat` by definition and `tableF (G)` is reader B's table of `toD G` up to
  `List.finRange` (`toD G`'s `adj i j = decide ((i, j) ∈ G.arcs)`), so `out true I = encDigraph (toD I.graph) ++
  encNat I.k` and `out false I = encDigraph (toD I.graph)` should be `rfl` or one `simp [ReaderB.encDigraph, toD]`.

Chain (dependency order): `Closure.StackMachine`, `Closure.DFConvMachine`, `Closure.DFConvRunA`, `Closure.DFConvHalve`,
`Closure.DFConvSkip` (run 2028Z), then `Closure.DFConvCellA`, `Closure.DFConvCellB`, `Closure.DFConvCell`,
`Closure.DFConvRows`, `Closure.DFConvValid` (this run); `ComparatorChallenges.DirectedFeedback` before `DFConvValid`.

Remaining, in order:
4. Halting within a polynomial on EVERY word, every stack but 13 empty at the end. Not started. Two routes:
   (a) a potential as in `runs/2026-12-04T2028Z/O/vcB/CVHalt*.lean`/`CVInv.lean` (`halts_of_potential_inv`). Sizes:
   only stacks 0 (input) and 11 (`E'`) carry arbitrary bits; 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 only ever receive `true`
   (pushes `P 3 [true]`, `P4`, `P 2 [true]`, `P 8 [true]`, `P2 9 [true]`, and moves from true-only stacks), 12 gets
   output bits. `A = |S0| + |S11|` never increases (cells move 0 → 11 → 0). `|S4| + |S8|` never increases (rowS pops
   4, jC pushes 8). Within a row `|S7| + |S9|` is constant (colS pops 7, ce pushes 9) and cp2 sets `|S7| = |S5|` once
   per row. A cell costs at most `(A + 1) (2 (|S8| + |S9| + |S10|) + 12) + |S11|` steps; a row
   `|S5| · cell + 3 |S5| + |S9| + O(1)`; the table `|S4| · row`. With `t` a fixed size bound proved as an invariant
   (`A, |S4| + |S8|, |S5| + |S10|, |S7| + |S9| ≤ t`, `t = |w|` at `init w`), weights:
   row level `R(t) · (|S4|)`, column level `Cc(t) · |S7|`, cell level from the record count left on stack 0, local
   counters per state (as `H` in `CVHalt.lean`); input phase `≤ c · t²` (halving: each pass halves `S1`/`S3`).
   Total `O((|w| + 1)^4)`.
   (b) compositional: redo the run lemmas for ARBITRARY stack contents with explicit step counts (all counters are
   `true^x` on every word, so `aPart`, `bPart`, `cell_run`, `row_run` generalize with stack 0 arbitrary: a malformed
   record ends the scan through `aR`/`bR none`; `arcLoop` for an arbitrary list `l` on stack 0 ends in `ce` with
   `E' = l.reverse`), then the input phase for an arbitrary word (each of `kR`, `nR`, `skS`, `mS` stops at the first
   `false` or at the end, then `dr 0`). Probably shorter than (a) here because the loops are already proved.
   Then `InvD`-style: the drain leaves only stack 13 (`runs/2026-12-04T2028Z/O/vcB/CVInv.lean`, `invD_step`); note
   `fin` has `rd = none` (the `rd_some` lemma of `CVHaltB.lean` fails for it; handle `fin` separately).
5. `outF`, `computable` (`StackMachine.computable (spec wk) .kR 0 13 …`), `ConvG` (`wk = false`), `ConvGK`
   (`wk = true`) as in `runs/2026-12-04T2028Z/O/vcB/CV.lean`, `spec` from `run_valid` and the `encDigraph` identity
   above; then `BindD.lean`: `DFVSB.reading_B_dfvs_main_of ⟨convGK⟩`, `DFVSB.reading_B_dfvs_approx_of ⟨convG⟩`
   (`runs/2026-12-04T2028Z/O/dfvsB/FinalD.lean`), and the O-dfvs-b line extended with the ten modules above (plus
   `ComparatorChallenges.DirectedFeedback` is the line's own challenge, already built first by `replay.sh`).
