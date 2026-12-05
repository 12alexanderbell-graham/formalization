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

**Second fork session (same run): items 4 and 5 done; reader B's two DFVS readings closed.** Compositional route
(4b). All compiled at the pin as one clean chain in the order of `MANIFEST_LINE.txt` (fresh scratch dir), no `sorry`,
standard axioms for every program module:

- `DBound.lean` (`Closure.DFConvBound`): `RN wk c c' n` (reach within `n` steps), `RN.single/trans/mono/of_eq/step`;
  `aE_runN`, `aM_runN`, `aT_runN`, `aT_endN` (input ends inside a record), `aPartN`.
- `DBoundB.lean` (`Closure.DFConvBoundB`): the same against `J`, `bPartN`, `bEmptyN`.
- `DBoundCell.lean` (`Closure.DFConvBoundCell`): `decomp` (every word is `true^a ++ false :: r` or `true^a`),
  **`scanN`**: the arc scan halts on ANY stack-0 content within `(|l|+1)(2i+2j+20)` steps.
- `DBoundRows.lean` (`Closure.DFConvBoundRows`): `ce_runN`, `cellN`, `colLoopN`, `jC_runN`, `cp1_runN`, `cp2_runN`,
  `colS_endN`, `rowN`, `rowC`, **`rowLoopN`** (the table on any stack 0, with the pushed bits' length).
- `DBoundEnd.lean` (`Closure.DFConvBoundEnd`): `Ends wk c B` (halts within `B` with every stack but 13 empty),
  `dr_runN`, `drain_auxN`, `fl_runN`, **`finishN`**.
- `DBoundHalve.lean` (`Closure.DFConvBoundHalve`): bounded copies of run 2028Z's halving (`halve_runN`, `6x + 12`).
- `DBoundInput.lean` (`Closure.DFConvBoundInput`): `kR_runN`, `nR_runN`, `skR_runN`, `mS_runN` and the early ends
  `kR_endN`, `nR_endN`, `skR_endN`, `mS_endN`.
- `DBoundHalts.lean` (`Closure.DFConvBoundHalts`): `encN_len`, backward through the phases `E_fin`, `E_table`, `E_mS`,
  `E_skS`, `E_hS`, `E_nR`, **`E_init wk w : Ends wk (init w) (EI |w|)`**: halting on EVERY word.
- `DConv.lean` (`Closure.DFConv`): `doneUnique`, `outF`, `outF_spec`, `outF_eq`, `EI_le` (`EI L ≤ 1000 (L+3)^4`),
  `computable`, `computable_finite`, `out_true`/`out_false` (`out` is reader B's `encDigraph (toD G)` (`++ encNat k`)),
  **`convGK : DFVSB.ConvGK`**, **`convG : DFVSB.ConvG`**.
- `BindD.lean` (`Closure.DFVSBBind`): **`DFVSBBind.closure_B_reading_dfvs_main : type_of% @ReaderB.reading_dfvs_main`**,
  **`DFVSBBind.closure_B_reading_dfvs_approx : type_of% @ReaderB.reading_dfvs_approx`**; axioms propext, sorryAx,
  Classical.choice, Quot.sound locally, `sorryAx` from the frozen challenge `OAI.DirectedFeedback.main` (whose stub
  shows the same set); `convGK`, `convG`, `E_init`, `run_valid`: standard three.

Replacement manifest line for `O-dfvs-b`: `runs/2026-12-04T2228Z/O/dfvsConv/MANIFEST_LINE.txt` (the current line plus
run 2028Z's four converter modules and this run's fifteen, in dependency order; `check_manifest.py` OK).

Remaining: apply the line and replay O-dfvs-b (match, per-declaration axioms, nanoda, leanchecker); then reader B's UG
readings and `reading_maxcut_gap`, readers A and C of O155.
