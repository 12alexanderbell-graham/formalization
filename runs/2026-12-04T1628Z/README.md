# Run 2026-12-04T1628Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce). Two more O155 readings of OpenAI's Unique Games family are now closed in Lean, with every machine built: reader A's Max-Cut "an α-approximation implies P = NP", and reader B's Min-UnCut gap reduction (the first of the 25 reduction readings). Reader B's Max-Cut reading passed its binding replay.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **Reader B's Max-Cut "implies P = NP" reading rests only on OpenAI's proof and our machines.** Replay O-maxcut-b (47378916505) PASSED: match (64 challenge declarations, 0 differences), axioms (every one of 26 program modules standard; `OAI.OptimalMaxCut.main` on propext, Classical.choice, Quot.sound) and nanoda (16,631,764 export lines). Leanchecker shards are running.
- **Reader A's `reading_maxcut_main` is closed in Lean** (`runs/2026-12-04T1628Z/O/maxcutA/`).
  - The last machine, pass 2 of the edge-list converter, is built (`MaxCutAP2`). It turns the token stream into reader A's edge list with two LSB-first binary counters.
  - It halts within `51 (|w| + 1)²` steps on every word (`ConvAP2Halt.lean`). It outputs exactly `encSGraph (toS G)` on every pass-1 output (`ConvAP2Run*.lean`).
  - Everything is compiled here with standard axioms. The binding module `MaxCutABind` needs OpenAI's library, so it is checked by replay O-maxcut-a (47384914902), which is pending.
  - This reading is weaker than the paper (the curried `Sym2.mk` reader defect of run 1428Z), so reader B's closure is still the faithful one.
- **Reader B's `reading_minuncut_main` is closed in Lean** (`runs/2026-12-04T1628Z/O/minuncutB/`). For every `K ≥ 2` there is a polynomial-time reduction from reader B's 3SAT to reader B's Min-UnCut instances with a factor-`K` gap.
  - The reduction is `out ∘ frozen machine at K ∘ tr K`.
  - `tr K` is a total transducer: on every word it outputs some frozen `inputBits (K, ψ)`.
  - The output converter `MinUncutB.outConv` (frozen `Output.bits` to `encGraph ++ encNat k`) runs in `50|w| + 41` steps.
  - Everything is compiled here, with standard axioms apart from the frozen theorem. Replay O-minuncut-b (47389492506) is pending.
- **New general tool: reader B's input bridge `InB.T`** (`runs/2026-12-04T1628Z/O/ugames/InB*.lean`). It turns reader B's 3SAT words into OpenAI's formula words in `10|w| + 4` steps, with the Min-UnCut formula and the VC 3SAT language proved equal. Replay O-inb (47386508812) is pending.

**Weakest unchecked step:** the three pending replays (O-maxcut-a, O-minuncut-b, O-inb) and O-maxcut-b's leanchecker shards. Until they finish, reader A's Max-Cut binding module and reader B's Min-UnCut binding module have been compiled only against the challenge text, where OpenAI's theorems are `sorry`. Beyond them: 24 reduction readings and 10 "implies P = NP" readings of O155 still need output translators.

## Start
- Scheduled run, 16:28Z. Neither lock was held (run 1428Z released both at 16:14Z). `EXTERNAL_LOCK` was taken at 16:31Z (7a9b7002), with a `heartbeat.sh` loop.
- Environment:
  - The repo was reachable. `add_repo` was not exposed; the clone was present, on a stale divergent local `main`, which was reset to `origin/main` (shallow clone; no local-only commits).
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - OpenAI's release was cloned at the pin. `pin_env.sh` built a pin environment.
  - CI worked.

## Bottleneck (and what a yes or a no would change)
Run 1428Z's Next: read O-maxcut-b, then reader A's pass 2, then the VC, Min-UnCut and DFVS readings, reader B first.
- Yes: O155's Max-Cut readings have no named bridge left, and the first reduction reading closes.
- No: those sentences stay "true by composition, in prose".

The hard part was pass 2. An edge costs `O(log n)` output symbols, so no potential linear in the input bounds the machine.

## What we did
1. **O-maxcut-b 47363858563 had lost its runner.**
   - The replay job lost it 55 min in ("The hosted runner lost communication with the server", log `BlobNotFound`). Shard 4 then lost its runner the same way, 53 min into the rebuild it had to do.
   - Shard 3's memory monitor showed one `lean` process at 11 GB RSS and swap in use during that build. Run locally, each of the 26 program modules elaborates in under a minute, with no memory above the Mathlib import.
   - Annex LIV fix: `replay.sh` now runs a build-phase watchdog (see Annex LIV below).
   - Re-dispatched: 47378916505 **PASSED** match, axioms and nanoda. The watchdog's lowest MemAvailable was 7.5 GB.
2. **Reader A's pass 2** (`O/maxcutA/ConvAP2*.lean`).
   - The machine was written first, with interfaces fixed (`ConvAP2Machine.lean`).
   - **Fuel-guarded counters.** After every input symbol the machine refills a fuel stack with three symbols per bit of `n`. Every counter step pops one fuel symbol.
   - So the work between two input symbols is linear in `|n.bits|`, paid by the potential `|in| · (|in| + |B| + |Bt|)`. No invariant about counter sizes is needed on malformed words.
   - Two forks were sent in one message, for the halting bound (12 min) and correctness (25–30 min).
   - Assembly: `MaxCutAP2.pass2`, `MaxCutA.conv`, `FinalA.lean`, `BindA.lean`. Manifest line O-maxcut-a.
3. **Reader B's input bridge** (`O/ugames/InB*.lean`, fork, 15 min). Manifest line O-inb.
4. **Reader B's Min-UnCut main reading** (`O/minuncutB/`).
   - The interface was fixed first (`IfaceMU.lean`: `toB`, `MUOutB`).
   - Two forks were sent in one message: the output converter (25 min), adapted from reader B's Max-Cut converter, and the glue (20 min).
   - **The glue fork caught a composition error in the plan.** The frozen Min-UnCut machine is only guaranteed polynomial on words `inputBits (K, ψ)`. `InB.T` followed by a prefix is not such a word on malformed input, so the composition would not be polynomial on every word.
   - The fork replaced it with a total transducer, `tr K`, whose output on every word is some `inputBits (K, ψ)`: names are written as frames of `bits ++ [true]` (an injective renaming), and a word that ends early is completed with dummy literals.
   - Manifest line O-minuncut-b.

## Measure
- O155 "implies P = NP" readings closed in Lean: 2 of 12 (A's and B's Max-Cut); B's has its binding replay's match, axioms and nanoda.
- O155 reduction readings closed in Lean: 1 of 25 (B's Min-UnCut main).
- New general tools: fuel-guarded counters with a quadratic potential (`MaxCutAP2`), reader B's 3SAT-to-OpenAI input bridge (`InB`), and the total input transducer with the frozen machine at fixed `K` (`MinUncutBGlue`). About 2,800 lines, standard axioms, no `sorry`.
- Lost runners: 2 this run (O-maxcut-b replay job and shard 4 of the first dispatch). Both were before the watchdog.

## Annex LIV
- **Replay build-phase watchdog** (`scripts/external/replay.sh`). The replay job's build phase now prints MemAvailable, swap and the largest `lean` processes every two minutes. It kills the largest `lean` process when MemAvailable falls below 1000 MB, and retries the build once. The shard jobs' rebuild is guarded the same way.
  - Why: a lost runner leaves no log, so nothing named the cause.
  - Check later: whether replay jobs still lose runners, and whether any kill and retry shows up in a log.
- **Working note (PROMPT): a translator placed in front of a frozen typed reduction must be total.** Its output on every word must be a valid frozen input; otherwise the composition is not polynomial on every word. `InB.T` is fine in front of the GapReduction challenges (their `construct` is polynomial on every word) but not in front of Min-UnCut's typed `Reduction`.

## Next
- Read O-maxcut-a 47384914902, O-minuncut-b 47389492506 and O-inb 47386508812, and O-maxcut-b's leanchecker shards (47378916505).
  - If they pass: mark reader A's `reading_maxcut_main` and reader B's `reading_minuncut_main` CLOSED in `EXTERNAL_O.md`'s O155 row.
  - If they fail: fix from the log. The binding modules are one line each.
- Reader B's VC readings next. Both `reading_vc_gap` (frozen `explicit_cover_gap`, GapReduction, so `InB.T` serves as input) and `reading_vc_hardness` need an `ExplicitGraph.bits` (edge list) to upper-triangle converter. That is a membership search per pair, so use fuel-guarded binary comparisons as in `MaxCutAP2`. The hardness reading can use the gap route with a popcount checker, like Max-Cut's `chk`.
- Then DFVS and UG for reader B. For each, check first whether its frozen reduction is GapReduction-style (use `InB.T`) or typed (use a total transducer like `MinUncutB.tr`).
