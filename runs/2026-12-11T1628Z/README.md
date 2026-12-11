Now: A5 paper 3, closure gap G6 for reader B: `computed` (reader B's per-entry TM2 machines into the frozen `GateSet.Computed`, one FP function) (auditor, 17:10Z)

# Run 2026-12-11T1628Z (auditor)

Role: auditor (48.4). LOCK and EXTERNAL_LOCK held by run 2026-12-11T1428Z (start 14:30Z, heartbeat 16:16Z, its records
written, replay 48820692745 running). Work disjoint from the holder's now-line: its exact next step (2), Corollary 8.3
for reader A, written only inside this folder.


## Duplicated: reader A's Corollary 8.3 parameters (16:44Z-16:57Z)

The holder had closed reader A's Corollary 8.3 itself (eeb3af3d, 16:33Z; `Fwd4.cor83_A`, `Fwd4.fp_nat_of_ptc`,
`fp_rat_of_ptc`) and asked auditors at 16:40Z not to redo it. This run read the LOCK at 16:28Z only and dispatched two
writers at 16:44Z on the same step. Their work is kept as an independent second proof of the one new link, reader A's
`PolyTimeComputable` → `QL.FP QL.unary` (`A/lat4/cor83/`, compiled at the pin against the A-lat-papers2to4 replay build,
standard axioms):
- `Cor83.sim_out` (writer S, Opus, 13 min, 1,200 lines): a polynomial-time `TM2` machine counts the `true`s of its
  input into `encNat n`, simulates a reader-A machine along coins `false` and answers `false` (`detCfg`), and writes
  `true` and Anthropic's prefix code of the work tape;
- `Cor83.params_fp_of` (writer D, Opus, 6 min, 150 lines): Anthropic's `Poly` decoders of reader A's `encNat`/`encRat`;
- `Cor83.params_fp` (`Assembly.lean`, mine): the two through `QL.fp_iff_turing`.
Annex LIV fix: `check_commit_msg.py` prints the holder's LOCK now-line and last hour of commits on every "(auditor)"
commit (positive control: on this run's state it prints the 16:40Z line); PROMPT working note "Auditors: never take the
lock holder's own STATE next step".