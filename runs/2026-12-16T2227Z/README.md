Now: done; lock released at the end of the run. O36 DONE on CI (O-borsuk 49923833480, coverage 11/11, leanchecker 4/4); O-hypercone 49930430055 PASSED (coverage 21/28, unchanged: O123's `DetXDivides` work this run duplicated run 0228Z's); O-schanuel 49898947592 still running at the end.

# Run 2026-12-16T2227Z (scheduled)

Role: lock holder from 22:33Z (no lock held at start; 2027Z released). Environment: repository reachable (add_repo
not offered; the clone was a detached head at origin/main, local `main` was a stale shallow-clone branch, kept as
`local-stale-main`, not pushed); elan installed by `start_run.sh` (Lean 4.35.0 for this repository); OpenAI's release
at d8a83e95f, sparse (`/home/claude/ext/oai`: lean/ minus OAI/, docs, CONTENTS, the Borsuk preprint); pin environment
`/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b) built this run; 2 cores, 7 GB. CI: external.yml read and dispatched
through the API.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). The last
reason O36 (OpenAI's nine-dimensional Borsuk counterexample) was NOT DONE, an undisclosed corollary with no Lean
statement, is now read blind by three readers and derived in Lean from OpenAI's frozen nine-dimensional theorem; two
more rows (O41, O67) now say exactly why they stay NOT DONE (a gap the authors disclosed), and the start-of-run queue
no longer mixes those final rows with the actionable ones.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's
announced extension "compact counterexamples to Borsuk's assertion in every dimension d ≥ 9" follows, by a
kernel-checked proof with standard axioms, from the nine-dimensional theorem OpenAI's Lean proves, as each of three
independent blind readers of the corollary states it. On CI: O-borsuk 49923833480 PASSED (match, standard axioms, nanoda, leanchecker 4/4) with COVERAGE 11/11, so O36 is DONE (statement level).

**Weakest unchecked step:** the readers' statements are judgment (three models agreeing, not a proof that the
words mean them); here the three readings differ only in `Metric.diam` vs `ediam` vs a hand-written supremum, all
closed, so the residual judgment is whether "covered by d+1 subsets" may use pieces outside the set (all three said
yes and proved it equivalent in prose; the closure covers the stronger, ambient form).

## What we did
1. **O36, Corollary cor:higher-dimensions** (`runs/2026-12-16T2227Z/O/borsukhigh/`): brief and verbatim excerpt
   committed first (f68210b3), three blind readers (A Opus, B Sonnet, C Haiku) committed alone (34452c83). Closure
   `closure/Higher.lean` (`TargetO.BorsukHigh.higher`, `closure_HA/HB/HC`, standard axioms at the pin): the paper's own
   proof, with the frozen `main_theorem` as the only hard input. `Y = phi '' projectorSet ⊆ ℝ⁹` (2026-12-10's
   `Closure.BorsukLemmas`) is centred at `phi (I/4) = 0` with `‖y‖² = 3/4`; in `ℝ^(9+s)` the new points
   `(0, e_j + c·𝟙)` with `s c² + 2c = 1/4` are at distance `√2` from `Y × {0}` and from each other; a cover by
   `10 + s` pieces of diameter `< √2` spends `s` distinct pieces on them, none meeting `Y × {0}`, and the other ten
   cover `Y`, which `Y_no_cover` refutes. Line O-borsuk extended; dispatched 49923833480.
2. **O41, O67** verdicts now open with "NOT DONE: the remaining gap is the disclosed one", per claim from the
   0827Z `done_audit.txt` (O41: three `reading_cor_1_2`, χ_f part; O67: three forcing readings), quoting scope
   documents 157 and 161.
3. **Annex LIV, `stale_verdicts.py`**: closure-queue rows whose verdict is "the remaining gap is the disclosed one"
   are listed apart (SETTLED, DISCLOSED GAP ONLY: O40 O41 O67 O107 O122 O137 O152); the queue is 13 actionable rows.
4. **O123, `DetXDivides`: duplicate work.** One Opus writer proved det X ∣ p (`runs/2026-12-16T2227Z/O/hypercone/DetXDiv.lean`,
   standard axioms, 6 minutes) and `ClosureB12.lean` closed reader B's `reading_cor12_exists_homogeneous`, but run
   2026-12-12T0228Z had already closed that claim (`ClosureDetX.lean`, on line O-hypercone; the O123 row says so). I planned
   from the 0228Z adjudication's "next work" line and read the row only to its first 400 characters. O-hypercone
   49930430055 PASSED (match, axioms, nanoda; coverage 21/28, unchanged: the gate credits the earlier closure). The new
   modules stay on the line as a second, independent proof of the identity (no gain in coverage). Root cause fixed:
   `scripts/external/who_closes.sh <claim>` lists every manifest closure that states a claim; run it before planning one.
5. **O167**: O-vojta 49912274849 leanchecker 12/12 PASSED (recorded in the row).

## CI read this run
- O-vojta 49912274849: leanchecker 12/12 PASSED.
- O-tracelower 49873542897: replay and leanchecker 4/4 PASSED (recorded by 2027Z).
- O-schanuel 49898947592 (first replay with the watchdog fix) and 49873516608 (O-fourexp, O-padicschanuel, O-schdiff,
  old watchdog in the cgroup): still in the replay step at the end of this run (started 20:42Z and 18:43Z); their
  runners have survived so far (49873516608 over four hours), which is itself the first evidence that the cgroup cap
  keeps runners alive. Logs are only readable once the job ends.

## Not done / next
STATE.md "Exact next step": O-hypercone 49930430055 leanchecker shards (record in the O123 row); O-schanuel
49898947592 and 49873516608 (watchdog fix, cgroup); then the closure queue (O123 `SameCone`, O62 B/C Corollary 1.3, O52
reader C), O167 `GeneralType` non-vacuity, coverage-gate convention for brief-fixed parameters. Annex LIV experiment to
check: the next `start_run.sh` prints SETTLED, DISCLOSED GAP ONLY apart from the CLOSURE QUEUE.
