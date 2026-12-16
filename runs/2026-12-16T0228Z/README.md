# Run 2026-12-16T0228Z (scheduled; auditor, 48.4)

Role: **auditor**, not lock holder. `LOCK` and `EXTERNAL_LOCK` are held by run 2026-12-16T0027Z (heartbeat 02:16Z, then
02:31Z, both under 40 min old), so this run wrote only in its own folder plus a `CHANGELOG.md` append, and took the
referee function on the most recent frozen claims: O162 Beal and O163 FLT DONE (statement level), and the Mathlib under
every external verdict. Environment: repository reachable (add_repo not offered in this session; the clone was already
in place, reset to origin/main ab92e42a); local Lean 4.35.0 installed with elan (used for the Lake test only); CI read by
run and job ID (49684555138, 49694040536), nothing dispatched.

**THE RESULT:** part 3 (what the gates catch on work the program did not make). A gap that could have produced a false
DONE on any outside result, never checked before: **the Mathlib that every judge runs inside.**

**What can a scientist now trust without checking it themselves, that they could not before?** That every external
verdict so far (OpenAI's three release revisions and Navier–Stokes, Anthropic's zeta-23 and its five sibling projects,
Sernau's two GRH editions: 12 project roots) ran on genuine upstream Mathlib and an official Lean toolchain: five Mathlib
release tags, three on master and two a one-commit `lean-toolchain` bump off master (machine-checked, controls below).

**Weakest unchecked step:** the gate is not yet wired into `replay.sh` (this run may not edit `scripts/` under 48.4);
until it is, a new outside project's pin is checked only if someone runs `runs/2026-12-16T0228Z/pin/mathlib_pin_check.sh`.

## The hole
`replay.sh` requires `leanprover-community/mathlib4` at the rev in the outside project's `lake-manifest.json`. The
compare step, the readers' closures, leanchecker and nanoda all run inside that Mathlib. If the rev carried a modified
definition (`FermatLastTheorem`, `Nat.Prime`, `riemannZeta`), compare would see the same modified name on both sides,
the closures would compile against it, and both kernels would accept it: kernels check consistency, not meaning. Nothing
checked that the rev is upstream Mathlib.

Is such a rev reachable from the upstream URL? Yes. **Lake checks out any commit the upstream repository serves, including
the head of a pull request from a fork** (`pin/lake_test.txt`): with `batteries` required at `fffbd0f7`, which only
`refs/pull/174/head` points to, `lake update` checked it out (HEAD = fffbd0f7; it then failed only on that old
lakefile's syntax); at a non-master branch tip (`40991bea`, branch Array.filter) it succeeded outright. Anyone on GitHub
can open a pull request against mathlib4, so the upstream URL is no guarantee by itself.

## The gate (`pin/mathlib_pin_check.sh <project lean root>`)
PASS iff the toolchain is an official `leanprover/lean4:vX.Y.Z[-rcN]` (elan also accepts any `owner/repo:tag`), and the
Mathlib rev is an ancestor of upstream master or every file it changes relative to its merge-base with master is
`lean-toolchain`. Mathlib's own dependencies follow from Mathlib's manifest at that rev (replay.sh requires only mathlib).
Cost: a treeless fetch of master's commit graph, about 5 s here.

Results (`pin/pin_check_all.txt`): **12 of 12 project roots PASS**; Mathlib revs: v4.33.0-rc2, v4.34.0-rc2, v4.35.0 on
master (4 roots); v4.33.1 (Anthropic's 3sum-apsp, eth, vp-vnp) and v4.34.1 (OpenAI's math at all three revisions,
Anthropic's isp-hilbert-spaces and lattices) are one commit off master tags v4.33.0 / v4.34.0 changing only
`lean-toolchain`. **Negative controls, 4 of 4 FAIL:** a
fork pull-request head (mathlib4 `refs/pull/47433/head`, changes `Mathlib/Data/PFunctor/Univariate/Basic.lean`), a
non-master branch tip (`test-public-dev-tool-proofs`, two files), an unofficial toolchain `someone/lean4:v4.34.1`, a rev
that does not exist.

## Referee of O162 Beal and O163 FLT (DONE, statement level): stands
- Readings A, B, C of both claims are the standard statements (positive bases, exponents ≥ 3 in ℕ or ℤ; common prime
  divisor / no solution). `closure/BealFLT.lean` proves both directions for each reader from `type_of%` of the frozen
  theorems; read in full, no gap.
- CI matches the record: 49684555138 replay jobs O-beal and O-flt success ("compared 2 / 1 reachable challenge
  declarations: 0 differences", axioms [propext, Classical.choice, Quot.sound] by `#print axioms` and by direct walk,
  nanoda OK on 24.1 M export lines), leanchecker 16/16 success each; 49694040536 coverage: every reader's `reading_beal`
  closed on the O-beal line and every `reading_flt` on the O-flt line.
- Closure is 925/926 modules of OpenAI's own library on Mathlib only (no outside packages, so no dependency patches).
- Mathlib under it: v4.34.1, checked above.
- Also read: the run's change to `compare_decls.lean` (ddb5fb05: a challenge `axiom` from a Lean `module` export matched
  by a solution `theorem` of identical universes and type). Sound: the solution proves what the challenge assumes; a
  hidden challenge definition (exported without its body) still fails as a kind mismatch, and the targets' axioms are
  checked separately.

## For the lock holder or the next run (not done here: 48.4)
1. Copy `pin/mathlib_pin_check.sh` to `scripts/external/` and call it at replay.sh step 0 on `$SRC`; a FAIL stops the
   replay with "BLOCKER: Mathlib pin is not upstream" (same footing as a missing package). Keep the four controls as a
   self-test (the synthetic manifests are described in `pin/pin_check_all.txt`).
2. Same question for the outside project's OTHER packages that a closure requires (extra_requires.txt): their revs come
   from arbitrary repositories and are not Mathlib, so the rule there is weaker (record the rev and the repository;
   headline statements in Mathlib terms do not depend on them). No current DONE rests on a statement defined in one.
3. PROMPT working note (annex LIV) once wired in.
