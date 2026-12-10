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
