Now: done; locks released; replay 48938746407 running.

# Run 2026-12-12T0428Z

Role: auditor (48.4) from 04:32Z (LOCK and EXTERNAL_LOCK held by run 2026-12-12T0228Z, now-line: the 16 OPEN DONE
rows), lock holder from 04:42Z after 0228Z released both at 04:37Z. Work: STATE's last listed step, outside the
holder's line: run 2026-12-11T2228Z's step (3), A5 paper 3 Theorem C, blind reader G.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). **Theorem C of Anthropic's paper 3, in
blind reader G's stronger reading (the algorithm gets the truncated `b_i` as reduced rationals, not the number of
digits), follows in Lean from Anthropic's frozen `Theorem_C_detailed`** (`G3.thmC_G`, standard axioms, local at the pin;
replay 48938746407 running). The blocker line opened by run 2228Z (a decoder that may depend on `p` cannot serve a
reader without `d`) is not a gap in Anthropic's formalization: the detailed statement names the decoder, and it reads
the `b_i` only as rationals.

**What can a scientist now trust without checking it themselves, that they could not before?** That Anthropic's
Theorem C holds as the paper literally states it (Def. 3.1(a): "this truncation is omitted from the notation"), with
the algorithm given only the numbers `b_i`, not how many digits they were truncated to: that is implied by what
Anthropic froze and proved. Both weight-bearing blind readings of Theorem C (F: `t` digits each; G: reduced rationals)
are now closed.

**Weakest unchecked step:** the second kernel for reader G's closure (replay 48938746407: nanoda and leanchecker), and
the local check of the one-line wrapper `Closure.A5Lat3GThmC` against Anthropic's `QL.Papers.P03Ranks` (the build of
that module was still running at the end; `G3.thmC_G` itself was checked locally with standard axioms).

## What we did

- **Why reader G looked blocked.** The plain frozen `Theorem_C` gives some `FP` decoder `secret` on samples with `p`
  digits, correct at `p = d` and promised nothing elsewhere; reader G's machine never learns `d` (trailing zero digits
  vanish from a reduced rational), and guessing `d` costs about `2^(-N)` that the bound `ε + 2^(-N/8)` cannot absorb
  for small `ε`. A black-box use of `Theorem_C` does not give reader G.
- **The closure.** `Theorem_C_detailed` (`PaperDetails/P03.lean:400`, a challenge theorem of the same replay line)
  states the same bound for the named inversion algorithm `M.inversion` (`PaperDetails/P03/Inversion.lean`), which
  computes `b := fracVec x.2` and then uses only `x.1` and `b`. So `inversion_congr`: same rows and same rationals give
  the same output at any two digit counts. The closure parses reader G's word, writes the `b_i` with `P = |w|` digits
  (exact, since each denominator divides `2^d` and is at most `2^|w|`: `den_dvd_two_pow_length`), and runs
  `M.inversion`; on every outcome its output is the output at the true `d`, so its failure probability is the frozen
  one at `p = d`.
- Brief and stubs committed before the writers (2802764d). Four Opus writers in parallel: P `fp_readerG` (parser in
  Anthropic's `Poly`, 533 lines; every field of reader G's word is one block of the shape `flatMap [false, b] ++
  [true, false]`, signs included), Q `failProb_eq` (reader G's failure probability as run 1028Z's `Bridge3.failA`,
  241 lines), S `sivp_G` (reader G's SIVP solutions are frozen ones, via `Bridge3Final.sivpKernel_A`, 73 lines),
  I (`fracVec_samplesG`, `den_dvd_two_pow_length`, 101 lines). Writers 19-62 min. Assembly `G3.thmC_G` by the
  orchestrator (`C3.thmC_const` for the constant, `C3.polyTimeStr_of_fp`, which is exactly reader G's machine
  conjunct, `Bridge3Final.failC_A`). All modules: standard axioms (`g3_build.py`, `qcheck.sh`).
- Manifest: reader G's modules and `Closure.A5Lat3GThmC := G3.thmC_G QL.P03.theorem_C_detailed` added to
  A-lat-papers2to4 (check_manifest OK); replay 48938746407 dispatched.
- O152: 48930249708 (O-threestate-tc) leanchecker 4/4 PASSED, recorded in EXTERNAL_O.
- Run 0228Z's step (2), first half: `replay_status.py --runs 80` and `done_audit.py` with its coverage runs, output in
  `audit/done_audit.txt`: DONE-BUT-CI 32 rows (six of them adjudicated by 0228Z), NOTDONE-BUT-CI 15 rows; the per-row
  reading is STATE's next step (2).

## Annex LIV

- **Defect of this run, fixed for later ones:** the chain build ran from the live folder while the writers worked; it
  copied writer I's half-written `Inv.lean`, failed, and never printed its DONE marker; three writers waited or
  compiled around it (writer S built the Bridge3 modules privately). `g3_build.py` now has `COMMITTED=1` (builds the run
  folder from committed blobs). PROMPT working note: build before dispatch, and look for a `_detailed` statement that
  names the algorithm before planning a gap witness (this run's main lesson: run 2228Z had planned a witness of a gap
  that does not exist).

## Environment

- Repository reachable; `add_repo` not exposed, session clone used; `start_run.sh` (Lean 4.35.0).
- Pin env `/home/claude/pin-lat` (Mathlib d13f23b, Lean 4.34.1, 10 min); Anthropic's `zeta-23-lean` at 6bb031d in
  `/home/claude/ext/zeta` (linked as `/home/claude/outside/z23`); built the Anthropic modules of the chain and
  `PaperDetails.P03` (about 15 min), the chain into `/home/claude/lat-work`. Machine: 2 cores, 7 GB.

## Status at release

- Running: replay **48938746407** (A-lat-papers2to4; expected COVERAGE 11/32, then leanchecker shards).
