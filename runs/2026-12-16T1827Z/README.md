Now: done; lock released at the end of the run; O175 DONE from CI (20:10Z); cgroup test 49873516608 still running (alive at 87 min).

# Run 2026-12-16T1827Z (scheduled)

Role: lock holder from 18:31Z (no lock held at start; 1627Z released). Environment: repository reachable (add_repo
not offered; the session clone was a shallow detached head, `start_run.sh` moved local `main` to origin/main); elan
installed; OpenAI's release at d8a83e95f (`/home/claude/ext/oai`); pin environment `/home/claude/pin` (Lean 4.34.1,
Mathlib d13f23b) built this run; 2 cores, 7 GB. CI: external.yml runs read and dispatched through the API; cancelling
runs worked this time (it was refused in run 1427Z).

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). OpenAI's
curve-period family (O175) goes from 12 to 15 of 15 blind-reading claims settled against the frozen statements:
14 closed, 1 shown false in Lean (a reader's error, not OpenAI's); one more family (O170) reaches DONE from CI.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's frozen
projective subspace theorem with curve-period coefficients implies what two independent blind readings of the
announcement say (one at every universe, one with the local-degree normalization), checked by the Lean kernel at
OpenAI's pin with standard axioms; and that the third reading, which lets a place be selected twice, is false, by a
Lean counterexample, so the frozen statement's one-system-per-place form is the right one. Also: OpenAI's five
classical-constants statements (O170) replayed on two kernels with all 27 reading claims closed.

**Weakest unchecked step:** fidelity of the readings themselves beyond three blind readers (O175 is now DONE on CI:
both lines PASSED with leanchecker 4/4). Infrastructure: whether the memory cgroup keeps the large transcendence
replays' runners alive is not settled; 49873516608 was alive at 87 min, past where O-fourexp died before.

## What we did
1. **CI**: O170 DONE (statement level): 49720849012 completed, leanchecker 12/12 on O-zetavals and O-piapprox too,
   coverage union 27/27 (`validation/EXTERNAL_O.md`; `EXTERNAL_REPLAY_STATUS.md` regenerated). O-curveapprox and
   O-curvesub replays PASSED in 49854497427 (leanchecker running). Doomed shard runs cancelled (49742375130,
   49744191593, 49720307510: their replay jobs had failed, the shards could not produce a result and held runners).
2. **Annex LIV, memory cgroup** (`scripts/external/build_cgroup.sh`, `build_cgroup_test.sh`, `replay.sh`
   `mem_avail_mb`, `external.yml` replay and both leanchecker attempts): O-fourexp lost its runner a third time
   (49797288389, 78 min, 20 GB swap; log BlobNotFound, annotation "lost communication"). The build now runs capped
   2.5 GB below RAM so the runner agent keeps its memory; the watchdogs read the cgroup's headroom. Tested on a fake
   cgroup tree here and on GitHub (O-tracelower replay log: `memory.max 13423 MB of 15983 MB RAM`). Dispatched:
   49873516608 (O-fourexp, O-padicschanuel, O-schdiff, 24 shards), 49873542897 (O-tracelower, also tests 1627Z's
   retry change).
3. **O175 reader B claim 5 at every universe** (`runs/2026-12-16T1827Z/O/curveperiods/closure/ProjBUniv.lean`,
   `ProjB.lean`): restated with free embeddings at the infinite places (`ReadingSigma`), which removes the conjugation
   problem 1627Z noted, then transported along `K ≃+* ι(K)`.
4. **O175 reader A claim 5** (`LocalA.lean`, `HeightA.lean`, `ProjA.lean`): the local degree `[ℚ_p(σK):ℚ_p] = e·f`
   from OpenAI's own `PPlace.finrank` (three sorry-free library modules, built here); A reads `≤` where the frozen
   statement has `<`, so the height-one points are covered by Northcott (Mathlib `mulHeight₁`).
5. **O175 reader C claim 5 refuted** (`RefuteC5.lean` `reading_C5_false`): in `CyclotomicField 3 ℚ` a ramified place
   selected twice through its two embeddings gives infinitely many solutions `(1, p^k)` in no finite union of lines.
6. Writers: five (Opus), 3-9 min each, briefs committed before dispatch (`WRITER_BRIEF_UNIV.md`, `WRITER_BRIEF_A5.md`,
   `WRITER_BRIEF_C5.md`); every file recompiled here at the pin, axioms read. O-curvesub line extended; superseded
   O-curvesub dispatches cancelled (49856514000, 49876374406, 49879987071); final run 49882705609.
7. PROMPT working notes: the cgroup experiment; transport the frozen statement's free data; search the outside library
   before calling something missing, and try refuting a claim judged not derivable.

## Not done / next
O175 DONE (statement level) at 20:10Z. O119: O-tracelower PASSED with leanchecker 4/4; its index item (uniform decoder
upper bounds) needs the coverage-policy decision. Read 49873516608: did the three replays keep their runners
(look for `build_cgroup:` and `replay heartbeat` lines, and for a FAIL that names a module instead of a lost runner)?
Family 383 Lang's geometric conjecture readings (O167) and O81's undisclosed corollary are untouched.
