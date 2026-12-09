Working on (22:45Z): finished; locks released at the final commit.

# Run 2026-12-09T1828Z

Role: started at 18:28Z as 48.4 auditor under run 2026-12-09T1628Z's locks (heartbeat 18:17Z). That run released both locks at 19:05Z (f839b53e); this run took `LOCK` and `EXTERNAL_LOCK` at 19:39Z (440afbcf) and is the target-O holder from then on.

**THE RESULT:** parts 2 and 3 (the gates on AI science the program did not make).
- O6: NOT DONE only because our second kernel (nanoda) ran out of memory. The cause was in nanoda, not in OpenAI's proof, and the fix is in the replay. O6 is now DONE.
- O160 (Boltzmann nonuniqueness): the statement check is closed in Lean against three blind readings: two equivalences up to a named strengthening, and one implication. That took 38 modules in six waves of parallel workers.
- The replay's build resume was broken by file times. It is fixed with a content check.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **O6:** OpenAI's square-difference power saving is DONE at statement level. Run 48389984626 passed match, standard axioms, leanchecker 4/4, and a second kernel: nanoda with a 20-line fix, named as such.
2. **O160:** OpenAI's frozen Lean statement of Boltzmann nonuniqueness is checked against two independent blind readings of the paper's theorem, A (Opus) and B2 (Sonnet).
   - Each reading is proved in Lean equivalent to the frozen statement with one condition dropped (`ClosureBz.ClosureB2b.summary`).
   - The dropped condition requires the two solutions to differ inside the common early interval, which the paper's remark supports. That makes the frozen statement stronger than the readings, not weaker.
   - The third reading, C (Haiku), is implied.
   - O-boltzmann-c, -a and -a2 passed everything. O-boltzmann-all and -b2 passed match, axioms, nanoda, coverage and leanchecker shards 1-3; shard 4 was running at 22:35Z.

**Weakest unchecked step:** two steps.
- O6's second kernel includes the program's own 20-line nanoda patch. Auditor run 2026-12-09T2028Z ran it under this run's locks on the Lean Kernel Arena: 223 tests, the same verdicts as upstream, 90/90 rejects rejected. It also judged 5,260 let mutants against the official kernel, and the patch accepted none that the official kernel rejects. That is mutation evidence, not a soundness proof. Its proposed records are applied (EXTERNAL_O row O6, EXTERNAL_BLOCKERS, PROMPT working note).
- For O160, whether the paper's theorem means the solutions differ inside the early interval [0,T] (frozen) or at some time (readers A and B2) is a judgment on the source. Lean proves the two statements differ exactly by that condition.

## Environment
- Repo reachable; `add_repo` not exposed, clone present (detached; `start_run.sh` reset it to origin/main). Lean 4.35.0 (repo), and OpenAI's pin built locally (Lean 4.34.1, Mathlib d13f23b; openai/math at 3344da5, sparse checkout of `lean/`). 2 cores, 7 GB.

## O6: why nanoda ran out of memory (root cause)
Evidence that the failure is nanoda's, not the proof's: on CI (job 145484945406), match and axioms PASSED and leanchecker passed all four shards. nanoda grew from 3.8 GB to 12 GB in two minutes, and the watchdog killed it.

Locally, at the pin (export of `OAI.SquareDifference.power_saving`: 9,512,000 lines, sha256 8434e124…):
1. **Which declaration.** A per-declaration trace of nanoda shows that 66,877 declarations are checked in under 0.2 s each. Memory then runs away on `OAI.SquareDifference.source_ordered_contraction` (`IntervalContraction.lean:20`). The kill came at 5.5 GB after about 110 s, for the old pin 8de7e0c, for upstream 7aa17cf, and for the traced build (`nanoda/memory_runs.txt`).
2. **What nanoda is doing.** A gdb backtrace mid-run (`nanoda/backtrace_sqdiff.txt`) shows 124,000 frames of `reduce_quot`, `reduce_rec` and `reduce_proj`. They sit under `do_nat_bin ← try_reduce_nat ← delta_try_nat ← lazy_delta_step`. That is the Nat-literal extension evaluating a `Finset`/`Multiset` (a quotient of lists) to get a number.
3. **Which comparison.** A trace of the `delta_try_nat` calls in that declaration shows the comparison `0 < (2:ℝ)^(Fintype.card TupleVertex)`. It comes up twice, with two instance paths (`Real.instZero` vs `MulZeroClass.toZero …`). `TupleVertex = Fin 161 → Equiv.Perm (Fin 24)`, so evaluating its card means enumerating (24!)^161 functions.
4. **Why the reference kernel does not do this.** The proof has `let d := Fintype.card TupleVertex` (line 34). Lean's kernel keeps `d` as a free variable with a value and unfolds it only in head position, and its Nat extension runs only on terms with no free variables (`lazy_delta_reduction`: `!has_fvar(t) && !has_fvar(s)`). nanoda's `infer_let` substitutes the value into the body (`tc.rs`: `self.ctx.inst(body, &[val])`). Every term that mentions `d` becomes closed, the guard (`delta_try_nat`: `!has_fvars(x) && !has_fvars(y)`) passes, and `try_reduce_nat` asks for the whnf of the card. This is a completeness defect, not a soundness defect: substituting a let value is sound.

## The fix
- **`scripts/external/nanoda_letfv.patch`** (on nanoda 7aa17cf, 20 lines in `tc.rs`): `infer_let` makes a fresh unique local for the let-bound variable, records its value, infers the body, and replaces the local by the value in the result. `whnf_no_unfolding_aux` unfolds such a local only in head position (zeta), as the reference kernel does. Unique ids mean a cache entry can never meet another value. The `val : type` check (`Check` mode) is unchanged.
- **Results** (`nanoda/memory_runs.txt`, `nanoda/tiny_results.txt`):

| export | pin 8de7e0c | upstream 7aa17cf | 7aa17cf + patch |
|---|---|---|---|
| O6 `power_saving` (67,032 declarations) | killed at 5.5 GB (CI: 12 GB) | killed at 5.5 GB | **accepted**, 56 s, peak 613 MB |
| `LetTiny` (three let theorems, 41 declarations) | accepted | accepted | accepted |
| mutant n1: `(let x := 2; x + x) = 5 := rfl` | rejected | rejected | rejected |
| mutant n2: `(let k := 0; k + 0) = n := rfl` | rejected | rejected | rejected |

  The mutants are single-line edits of the export (`nanoda/mutant_n1.diff`, `mutant_n2.diff`), and every rejection is the same `assert_def_eq`.
- **`scripts/external/replay.sh`** (annex LIV, CI repair):
  - nanoda is pinned to **7aa17cf**, the revision the Lean Kernel Arena runs. The old pin 8de7e0c lacked four upstream checks: a projection's constructor must belong to the projected structure (`reduce_proj`), auxiliary constructors of nested inductives must be unique, exported recursor rules are type-checked, and a type may use only its declared universe parameters. A nanoda directory restored at another revision is rebuilt, never reused.
  - **Fallback on resources only:** if upstream nanoda exits 137 (memory) or 124 (time), the replay builds the patched nanoda and runs it on the same export, within the step time left. A rejection by upstream is never overridden. A pass by the patched checker prints `nanoda (let-fvar patch): OK`, never plain `nanoda: OK`, and an O6 verdict must name it.
  - Tested locally end to end on O-sqdiff (`nanoda/replay_sqdiff_local.log`): upstream killed by the watchdog, fallback built and passed, replay PASSED.
- Not done: the main judge's nanoda (`scripts/nanoda_checked.sh`) is still at 8de7e0c. Bump it once an outside line has passed on 7aa17cf in CI (it is the judge of every push; a red judge blocks every run).
- An auditor-phase attempt to run the Lean Kernel Arena's test suite (bugs, corner cases) on the three builds was refused by the environment's permission check. It was not retried by another route.

## O160: frozen ⇒ reader C (holder phase)
- Wave 1 (`O/boltzmann/BRIEF_WAVE1.md`, four parallel Opus workers, about 12 minutes): BTorus (S1, S2), BPieces (S7, S8, S13, S14), BTest (S9a, S10) and BFiber (S5). One brief target, `eLpNorm_one_eq`, was false for non-measurable functions. The worker proved a Vitali counterexample and the corrected form instead of weakening the target.
- Wave 2 (`O/boltzmann/BRIEF_WAVE2.md`, five workers, about 7 minutes): BGood is the good representative. BRep runs on the lift `Xs × Vel` with the indicator of the cube, then is pulled back by `lowerP`, giving `Ft` Borel and equal to `F t` a.e. for every t ≥ 0. BClauseA, BClauseB, BCollA and BRenorm cover every clause of reader C's `IsAdmissible` and `reading_main`.
- Assembly `BClosureC.readerC_of_frozen : FrozenStmt → ReaderCStmt`. Both propositions are checked equal to the theorems' types by `type_of%`. It compiled at the pin with standard axioms. Line O-boltzmann-c (48395739684).
- Wave 3 (`BRIEF_WAVE3.md`, five workers): frozen ⇒ A, `ClosureBz.ClosureA.readerA_of_frozen`. The modules are ATorus (reader A's periodic lift), AClauseA, AClauseIII (local mass through Fubini), ACollA, ARenorm and BClosureA. Line O-boltzmann-a (48398587376).
- Wave 4 (`BRIEF_WAVE4.md`, five workers): A ⇒ frozen′. Frozen′ is the frozen statement with distinctness at some t ≥ 0, the referee's recommendation. The reader's solution is descended by `torusRepresentative`, and every field of `AdmissibleGlobal` and `StrongEarly` is proved (DBasic, DCons, DColl, DRenorm, DMass). DRenorm extends a frozen `Renormalization` to a C¹ function on ℝ by integrating the extended derivative. Assembly: `ClosureBz.ClosureA2.readerA_iff_frozenPrime : ReaderAStmt ↔ FrozenPrime`. Line O-boltzmann-a2 (48400533536).
- **What this establishes (pending the three replays):** the frozen statement is exactly reader A's reading of Theorem 1.1, plus the requirement that the two solutions already differ inside the common early interval. That extra requirement is referee caveat F14, a strengthening the paper's remark after the theorem supports. No mismatch against the paper was found.
- Wave 5 (`BRIEF_WAVE5.md`, four workers): frozen ⇒ B2, `ClosureBz.ClosureB2.readerB2_of_frozen`. Reader B2 is the replacement for the vacuous B. The modules are B2Head, B2III, B2Coll, B2Renorm and BClosureB2. Line O-boltzmann-b2 (48404705939).
- O-boltzmann-c (48395739684): the replay PASSED. Match covered 63 declarations with 0 differences, every closure declaration uses only standard axioms, upstream nanoda 7aa17cf was OK on 12.2 M export lines (the new pin passing on an outside line), and coverage is COMPLETE. Leanchecker was running at 21:05Z.
- Wave 6 (`BRIEF_WAVE6.md`, five workers): B2 ⇒ frozen′. The assembly is `BClosureB2b`, which proves `readerB2_iff_frozenPrime` and `summary : (A ⟺ frozen′) ∧ (B2 ⟺ frozen′) ∧ (frozen ⇒ frozen′) ∧ (frozen ⇒ C)`. Line O-boltzmann-all (48406465904) carries all 33 closure modules.
- **O160, where the statement check stands:** the two informative blind readings, A (Opus) and B2 (Sonnet), are each equivalent in Lean to frozen′. The frozen statement is frozen′ plus "the solutions already differ inside [0,T]". That extra condition is a strengthening, so it cannot hide a weaker claim. Reader C (Haiku) is implied, but the converse fails because C's reading has no local mass. Reader B's reading was vacuous. No mismatch with the paper was found.
- Still open for O160: the CI replays. When they pass, write the verdict.
- **CI repair:** worker W15 found that `mk_module.sh` compiled a stale copy when its source path did not resolve, and reported that copy's results as if they were the current file's. It now fails with exit 2. Every module of this run was checked byte-identical to its compiled copy before commit.

## Next
- Read the leanchecker of O-boltzmann-c (48395739684), and the replays of O-boltzmann-a (48398587376), -a2 (48400533536) and -b2 (48404705939). If all pass, O160's statement verdict can be written: frozen ⟺ A plus F14, frozen ⇒ C, with B vacuous and B2 still unread.
- **The four stuck lines:** O-planarpacking (48350353940) resumed from 48212466312's old-format artifact. Then `trim_racy_build.sh` dropped all 376 restored modules ("0 kept"), because `actions/download-artifact` resets file times. The replay rebuilt from zero and timed out at 320 minutes again. Fixed: the trim now checks each `.olean` against Lake's recorded hash (`scripts/external/verify_build.lean`). In a local test it dropped exactly 2 corrupted modules of 81 with all times reset. O-planarpacking is re-dispatched as 48415876348; it resumes from 48350353940's artifact (779 MB, quiescent tar format). O-erdosap (48351406541): its replay job ended in failure. The log returned HTTP 404 here, so its cause is unread; it most likely went the same way as O-planarpacking. O-mub and O-sunflower were still running. Read all four, and re-dispatch each as its run ends (one per dispatch).
- The main judge's nanoda (`scripts/nanoda_checked.sh`) is still at 8de7e0c; bump it to 7aa17cf once outside lines keep passing on it.
- O160: read O-boltzmann-all (48406465904; replay, coverage, leanchecker 4/4) and write the statement verdict (DONE at statement level if everything passes, naming the [0,T] strengthening), then the post-verdict comparison (blind rule lifted only after the verdict).

## End
- Alexander messaged twice under L.2: O6 DONE (20:16Z), and O160's statement result at the end.
- `LOCK` and `EXTERNAL_LOCK` released at the final commit; heartbeat stopped.
- `runs/2026-12-09T2028Z/README.md` line 3 failed `check_headline_mentions.py`, because "auditor" was not in `scripts/trust/mention_vocab.txt`. The commit hook blocked even a skip commit. Fixed by adding the record noun to the vocabulary, with a LEDGER line as the file requires. `goal_guard.py` still fails on `runs/2026-12-09T2228Z/README.md`, a live auditor's stub with no THE RESULT line yet; that run owns the fix. This run's final commit carries the skip marker.
- Open at the end:
  - Leanchecker shards of O-boltzmann-all (48406465904, shard 4) and O-boltzmann-b2 (48404705939, shard 2): each lost its runner ("The hosted runner lost communication with the server", at 22:51Z, after 53 min). After the locks were released, `rerun_lost.sh` re-ran both. When they pass, O160 is DONE (statement level): flip row O160 in EXTERNAL_O and message Alexander.
  - O-planarpacking 48415876348, and O-mub/O-sunflower (48351349328, 48351445827).
