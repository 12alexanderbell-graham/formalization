# A4 (3sum-apsp), reader C closure: plan (run 2026-12-10T2228Z)

Frozen: `EndStatement.Theorem_19`, `Theorem_22_3SUM`, `Theorem_22_MinPlus`, `Theorem_22_APSP`,
`Corollary_39_ZeroWeight` (Anthropic's word RAM: cells named by integers, `BitVec W` words, ops one/add/sub/mul/
load/store/bltz/accept/reject; `∀ κ, ∃ P b T, BigO T r ∧ …` at every `W ≥ b (log₂ n + 1)`).
Reading C (`runs/2026-12-10T1628Z/A/3sum/C/reading.lean`, namespace `Reader3SC`): registers, read-only input tape,
memory `ℕ → ℕ` addressed by words, output tape, word size `c ⌈log₂ (n+2)⌉`, `∀ᶠ n`.

Closure: compile Anthropic's program into reader C's machine at the same word size (`A4CProg.prog`), one block of
10 instructions per instruction; Anthropic's cell `a` ↦ reader cell `a mod 2^W`. Checked on small cases by
`closure/A4CTest.lean` (`#eval`: bltz both ways, indirect store through a negative cell, APSP's fix pass).

Modules (at the pin, Lean 4.33.1 / Mathlib 0df444a, `/home/claude/pin-eth`; built into `/home/claude/a4chain`):
- `Closure.A4CProg` (holder): definitions.
- `Closure.A4CIface` (holder): every interface statement as a stub, for parallel writers; not in the final chain.
- `Closure.A4CCore` (writer 1): `reach_trans`, `reach_runs`, `core`.
- `Closure.A4CFrame` (writer 2): `solve` (setup, fix pass, exits; uses `core`).
- `Closure.A4CTime` (writer 3): `bigO_real`, `log2_le_clog`, `eventually_size`, `namesOK_eventually`,
  `decodeInt_toNat`, `natAbs_le_ceil`, `pow_le_rpow`.
- `Closure.A4CGlueDec` (writer 4): `C_thm19_of`, `C_thm22_3sum_of`, `C_cor39_zero_of`.
- `Closure.A4CGlueOut` (writer 5): `C_thm22_minplus_of`, `C_thm22_apsp_of`.
- `Closure.A4CFinal` (holder): `closure_C_*` from `ThreeSumApsp.endStatement_*`.

Readers A and B (memory-only machines with the input in memory, no registers) need a bootstrap that frees
scratch cells first (reader A: cell 0 holds n; square it in place, double past L, store cell 1 there, and so
on; recover n by a counting loop). Next run.

## Result of this run (reader C)
Five closures compiled, cold-built at the pin; referee: no defect; replay 48673250721 dispatched. Two interface errors
of the holder's stubs were caught by the writers, each with a proof (see the run README, Annex LIV): the fix loop
tests the wrapped presence word (repaired by `hpres`), and an `overhead` with an n² term for every shape could not
meet 3SUM's exponent 1.9992 (repaired: n² only with the fix pass).

## Readers A and B: design for the next run (holder's analysis, not yet built)
Both readers put the input in memory and have no registers: every scratch value lives in a memory cell named by a
program constant, and for large n every such cell is an input cell. Neither reading is false for that reason; a
program first frees scratch cells.
- **Reader B** (`[0, n] ++ input` from cell 0; cell 0 is free): `jeq 1 0` tests n = 0 first (answer "no"/nothing).
  Otherwise cell 0 := n·n (`op mul 0 1 1`), doubled j times (2^j > k² + 8) to A > every input and output cell; save
  cells 2…15 at A…A+13 (`store 0 2`, `const 2 1`, `op add 0 0 2`, `store 0 3`, …). Cells 3…15 are now registers.
  Reader word w = 2W (c = 2c', c' ≥ b); compute H = 2^W at run time (count the bits of n, double); Anthropic's
  cell u lives at reader cell H + u; every add/sub/mul is reduced by `band` with H − 1; bltz by `jlt` against H/2.
  Copy the input (from A… for cells 2…15) reduced mod 2^W into H + 1 + i. Outputs (B's cells 2 + 2n² + …,
  two's complement in 2W bits: sign-extend) are written last with only cells 0 and 1 as registers when n ≤ 2 would
  overlap the scratch: stage value at X², next destination at X² + X, loop `mul 1 0 0; jeq 0 1 end; load 1 1;
  store 0 1; mul 1 0 0; add 1 1 0; load 0 1; jmp` (X² = Y² + Y has no solution with X, Y ≥ 1). B's clique input
  holds only the blocks p < q (Anthropic's: all k², zeros allowed); B's 3SUM asks i < j < k (equivalent).
  B requires correctness at every n, so `c` must make the names and sizes fit for all n (W ≥ c).
- **Reader A** (`n` in cell 0, input from cell 1; no free cell): `mul 0 0 0` then doublings (cell 0 = 2^j n² > L),
  `store 0 1` saves cell 1 there, `const 1 1`, `add 0 0 1`, `store 0 2`, … frees cells 1…S; recover n by a counting
  loop (m·m·2^j = A − offset, O(n) steps); n = 0 by `jlt` against a zeroed scratch cell. Outputs land on cells
  1 + (i n + j), over the scratch: write from the top down, registers in cells 0 and 1, then cell 1 by
  `load 1 1` with its own value's address.

## Reader B, started this run (00:00Z)
`closureB/A4BProg.lean` (compiler, as designed above; register cells 2–15 after the bootstrap; exit registers in
{0,1,2,3,6,7,8,9}, never output cells) passed its `#eval` tests (`closureB/A4BTest.lean`: n = 0, n = 1, n = 20 with
saved and unsaved input cells, (min,+) output with sign extension, APSP with the fix pass and the group layout).
Stubs `closureB/A4BIface.lean`, checked at the extremes before briefing (3SUM overhead O(n + log n); masked tests on
0/1 flags; inputs of any size, since the mask reduces mod 2^W). Not covered by this compiler: reader B's clique
input holds only the blocks p < q (Anthropic's holds all k²), so Corollary 39 needs a layout-expanding copy loop.
