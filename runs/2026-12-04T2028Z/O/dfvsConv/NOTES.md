# DFVS output converter (O155 reader B): state at the end of run 2026-12-04T2028Z's fork

Compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), no `sorry`, standard axioms:
- `DMachine.lean` (`Closure.DFConvMachine`): the machine `DFConv.spec wk` (14 stacks; `wk = true` appends `encNat k`
  for `ConvGK`, `false` for `ConvG`), `init`. Imports `Closure.StackMachine` only.
- `DRunA.lean` (`Closure.DFConvRunA`): `Reach`, `encN` (= reader B's `encNat`, by definition), `kR_run` (frame of `k`,
  kept on stack 3 iff `wk`), `nR_run` (frame of `n` onto stacks 1, 4, 5, 6: `addN`).
- `DHalve.lean` (`Closure.DFConvHalve`): `encN_succ`, `pass_run`, `hm_run`, **`halve_run`** (`true^x` on `src p`,
  `Nh` empty ⇒ `after p` with `(encN x).reverse` pushed on `O`).
- `DSkip.lean` (`Closure.DFConvSkip`): `ur a = true^a ++ [false]`, `skR_run`, `skS_run` (skip `|rs|` records),
  `mS_run` (skip the frame of `m`).

Remaining, in order (valid-run part, then halting, then the binding):
1. Cell lemma: with `S 0 = arcsW ++ []` (`arcsW = arcs.flatMap (fun e => ur e.1 ++ ur e.2)`), `S 8 = true^i`,
   `S 9 = true^j`, `S 10 = S 11 = []`: `Reach (run (aS false) S) (run colS S')` with `S'` = `S` except
   `O := decide ((i, j) ∈ arcs) :: O`, `J := true^(j+1)`. Sub-lemmas: one record `ur a` against `I` (`aS/aR/aT/aE/aM`:
   eq becomes `eq && decide (a = i)`, `I` restored, the record moved to `E'` reversed), same for `b` with `J`, the
   arc loop (fd := fd || (a = i ∧ b = j)), and `ce` (restore stack 0 from `E'`).
2. Column loop (`colS` with `Cc = true^c`), row end (`jC`), row loop (`rowS`, `cp1`, `cp2`: `Cn` copied to `Cc`
   through `T`), giving the table `(List.finRange n).flatMap fun i => (List.finRange n).map fun j => decide ((i, j) ∈ arcs)`
   reversed on `O`.
3. `fin`, `halve_run` with `p = true` when `wk`, drain `dr 0 … dr 11`, flip `fl`; then `run_valid wk I` from
   `init (I.bits)` to `done (update 0 13 (out wk I))` with `out false I = encDigraph (toD I.graph)` and
   `out true I = … ++ encNat I.k`, using `GapInstance.bits = natBits k ++ Digraph.bits G`
   (`natBits x = ur x`; `Digraph.bits` = `([n] ++ List.range n ++ [m] ++ arcs.flatMap …).flatMap natBits`).
4. Halting within a polynomial on EVERY word with all stacks but 13 empty (as `runs/2026-12-04T2028Z/O/vcB/CVHalt*.lean`,
   `CVInv.lean`: a potential decreasing on an invariant, `halts_of_potential_inv`; `T` and `E'` empty outside the
   cell, `Nh` empty outside the halving). The total of stacks 0, 1, 2, 3, 6 never increases; rows ≤ `|w|`, columns ≤ `|w|`,
   a cell costs `O(|w|²)`; so `O((|w|+1)^4)` steps.
5. `outF`, `computable`, `ConvG`/`ConvGK` instances (copy `runs/2026-12-04T2028Z/O/vcB/CV.lean`), then `BindD.lean`:
   `DFVSB.reading_B_dfvs_main_of ⟨convGK⟩`, `DFVSB.reading_B_dfvs_approx_of ⟨convG⟩`.
