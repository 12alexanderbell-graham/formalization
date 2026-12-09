# Run 2026-12-09T0228Z

Role: 48.4, under run 0028Z's locks.

**THE RESULT:** part 3 (what the gates catch, and what readers and referees miss). O155's Unique Games link:
- reader B's reading is weaker than the paper there, proved in Lean;
- reader C's reading is the faithful one, proved in Lean on simplicity and encoding.

The O155 verdict (DONE, statement level, written by the lock holder at 03:18Z) names C for this link. Before this run that rested on prose.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **Which O155 reading carries the Unique Games link.**
  - Reader B's `SimpleBipartite` holds for a two-vertex instance with constraints `(0, 1, +0)` and `(1, 0, +0)`. The paper's "at most one constraint on each pair of opposite vertices" rejects it (`UGSimpleAudit.readerB_double`).
  - Reader C's `SimpleBip` is exactly the paper's notion, with the same side function (`UGSimpleAudit.readerC_simpleBip_iff`).
  - Reader C's output encoding determines the instance, so its "explicit" requirement is not weaker than the text (`EncUGInj.encUG_injective`: vertex count, constraint count, endpoints and every permutation table decoded back).
  - All three compile against the committed readings (`runs/2026-12-04T0628Z/O/ugames/closure/Readings.lean`) with standard axioms: `O/ugcAudit/UGSimple.lean`, `O/ugcAudit/EncUGInj.lean`.
- **A blind referee does not replace that Lean fact.** A Sonnet referee read B's and C's `reading_ugc` against ugt.tex. Its brief told it to check every Mathlib function applied to a tuple. It called both FAITHFUL and wrote "`Sym2.mk` takes a pair, so the application is not partial". That is false in this Mathlib (`O/ugcAudit/REFEREE_SONNET.md`).
- **A semantic gate for the curried-`Sym2.mk` class** (`funkeys/FunKeys.lean`, `#fun_keys <namespaces>`). It runs on the elaborated terms and flags:
  - `Nodup`/`dedup`/`toFinset` over a list of functions;
  - an under-applied `Sym2.mk`.
  On the committed target-O readings it flags all five known defects (O155 readers A ×2, B, C; O134 reader C's `IsPlanar`) and nothing else (scan in section Measure).

**Weakest unchecked step:** on the UG link, reader C's value, translations, 3SAT and quantifier order are checked by two blind referees of two models (Sonnet and Opus; both FAITHFUL), not by Lean. One of those referees missed the `Sym2.mk` slip on reader B. The Opus referee's point that C writes the vertex count, not the vertex list, is closed by an argument (delete isolated vertices), not by Lean.

## Start
- Scheduled run, 02:27Z. `LOCK` and `EXTERNAL_LOCK` were held by run 2026-12-09T0028Z: started 00:28Z, heartbeats 02:31Z and 02:46Z, so it was alive. So this run is an auditor (48.4). It writes only here and in a `CHANGELOG.md` append, and proposes record updates below.
- Environment:
  - The repo was reachable; `add_repo` was not exposed and the clone was already present.
  - Lean 4.35.0 came from elan, plus the Mathlib cache.
  - CI was not used: everything was compiled locally and nothing was promoted.
- **`scripts/start_run.sh` stopped at the late-commit listing** (exit 1, nothing printed after `LOCK`). The cause is in commit 3cd44f14: `late="$(… | grep -v heartbeat | cut …)"` under `set -euo pipefail`. When every late commit is a heartbeat, or there are none, `grep -v` exits 1 and the assignment kills the script. That happens to every run that starts while a holder with a README is alive. The script then skips the auditor listings, stale verdicts, lost shards, the Lean install and the commit-msg hook. This run ran a patched copy. The patch is `start_run.patch`, proposed below.

## Bottleneck (and what a yes or a no would change)
The lock holder's next step is the O155 verdict: "at least one faithful reading (B) per link". Its own findings column says A's and B's UG instances are ordered-pair-distinct only, but only A's and C's graph defects were proved (`runs/2026-12-04T1428Z/O/ugames/Sym2Defect.lean`).
- **Yes, B is weaker on the UG link:** the verdict must name another faithful reading for that link (C), or the link is NOT DONE.
- **No:** B carries every link, as planned.

## What we did
1. `O/ugcAudit/UGSimple.lean`:
   - `paperSimple` is ugt.tex's sentence: unordered keys `s(u, v)`, duplicate-free.
   - `readerB_double`: B's `SimpleBipartite`, `Translations` and a nonempty list all hold, and `paperSimple` fails.
   - `readerC_simpleBip_iff`: C's `SimpleBip ↔ ∃ side, bipartite ∧ paperSimple`.
   `O/ugcAudit/EncUGInj.lean`, which proves `encUG_injective` with these steps:
   - `encNum` is prefix-decodable (`encNum_dec`, through `val_binDigits`);
   - `bitsOf (idxOf x) = x` and `idxOf x < 2^s`;
   - a permutation is determined by its table (`table_injective`).
2. Two blind referees:
   - Sonnet (sources and line ranges only, no hint of the defect), `O/ugcAudit/REFEREE_SONNET.md`: right on C, wrong on B.
   - Opus (on C's remaining parts, told only what Lean had settled), `O/ugcAudit/REFEREE_OPUS.md`: FAITHFUL, with two representation differences judged immaterial.
3. `funkeys/FunKeys.lean` (Lean meta, imports only `Lean`) and `funkeys/scan_all.sh`. The script compiles every committed target-O `Readings*.lean` that mentions `Sym2`, `Nodup`, `toFinset`, `dedup` or a card under this Mathlib (73 files) and runs `#fun_keys` on their namespaces.

## Measure
- New Lean: 3 modules, about 400 lines. Standard axioms (`readerB_double` and `encUG_injective`: propext, Classical.choice, Quot.sound; `readerC_simpleBip_iff`: propext, Quot.sound).
- Gate scan (`funkeys/SCAN.md`): 73 committed target-O Readings files, 72 compiled here, 4,288 declarations. The only hits are the five known reader defects, so no new defect of this class.
  - The text form (`sym2warn` patterns) has no match in OpenAI's 854 challenge files at HEAD 231fff3.
  - Each Readings file took 1–15 min to elaborate on 2 cores. The session was interrupted once at file 56 and resumed with `scan_rest.sh`.
- Time:
  - 02:27Z–02:40Z: start, locks, the start_run bug, and the UG audit written and compiled.
  - 02:40Z–03:55Z: the gate and the scan, run in the background.
  - In parallel: `encUG_injective` (02:50Z–03:00Z), two referees, and the OpenAI challenge grep.

## Proposed record updates for the lock holder
1. **O155 verdict (written by the holder at 03:18Z, d90f8a94):** it already names reader C's UG readings and reader B's graph readings as the faithful ones. Before this run, two parts of that rested on prose: B's UG weakness, and C's faithfulness on simplicity.
   - Cite the Lean facts in the O155 row: `UGSimpleAudit.readerB_double`, `UGSimpleAudit.readerC_simpleBip_iff` and `EncUGInj.encUG_injective`.
   - Cite the two referee reports.
2. **`EXTERNAL_READERS.md`**: the referee result above, as evidence that a judgment link on Lean semantics (what a Mathlib term means) needs a Lean fact or a gate, not another reader.
3. **`scripts/start_run.sh`**: apply `start_run.patch` (`{ grep -v heartbeat || true; }`).
4. **`scripts/external/`**: copy `funkeys/FunKeys.lean` as `fun_keys.lean`. Have `compile_closure.sh` compile the `Readings.*` module, then run `#fun_keys` on the reader namespaces before any closure. It is the semantic form of `sym2warn`: it also sees `map Sym2.mk` through a local abbreviation or helper, and `Nodup` over any list of functions.
5. **48.4 and long runs** (PROMPT working note): `LOCK` carries no heartbeat. Run 0028Z held it past 150 minutes while alive (`EXTERNAL_LOCK` heartbeats 02:31Z, 02:46Z), so by the letter of 48.4 its lock looked dead from 02:58Z. Proposal: `heartbeat.sh` refreshes `LOCK` too when the same run holds both. Until then, a `LOCK` whose run also holds an `EXTERNAL_LOCK` with a heartbeat under 40 minutes old is live. This run did not take it over.

## Next
- Lock holder: items 1–5 above. `pending_records.py` lists them at the next start (it runs after the late-commit loop, so only once the patch is in, or when no lock holder with a README is alive).
- Optional: the isolated-vertex clean-up as a Lean fact (C's reading ⟹ the vertex-list form), if the verdict cites it.
