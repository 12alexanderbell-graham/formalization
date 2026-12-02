# Run 2026-12-02T0828Z (external test long run: target O, O97–O105)

**THE RESULT:** part 2 and part 3 (the trust system on AI-produced mathematics it did not make, and what its gates
catch). **Finding: for threshold parallel repetition of entangled games (O103) OpenAI's Lean proves the rate δ¹³,
while the paper's Theorem 1.1 and abstract claim δ⁵; all three blind readers stated δ⁵, and a Lean proof shows no
choice of constants closes the gap.** Nine more families of OpenAI's 6 October release were read blind by three readers (Opus, Sonnet, Haiku) and
closed in Lean against the frozen statements where the definitions could be bridged: the second Kahn–Kalai
conjecture (O98, 3/3), the failure of polynomial ordered matrix removal (O99, 3/3), Markov type ⇔ superreflexivity
(O101, 3/3), Stein's short Lipschitz Hilbert transform bound (O102, Theorem 1.1 3/3, both displays); the C¹ counterexample to
Shub's entropy conjecture (O97) and Koebe's circle-domain conjecture (O100) read, frozen statements read by the
orchestrator and found faithful, closures open. Two general tools built (finite products of manifolds; closures
against an outside pin's Mathlib).

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statements of the second Kahn–Kalai theorem (both bounds), the ordered-matrix-removal disproof, the Markov-type
characterization of superreflexivity and the short Lipschitz Hilbert transform bound (Stein's weak-(2,2) question at
the short scale) say what the manuscripts' theorems say: every blind reading of them is proved
to follow from the frozen statement (standard axioms), pending only the replays of the proofs. And, from this run's
coverage check: OpenAI's scope document for Markov type presents Naor's answer and the James–Enflo
characterization as formalized; they are proved in the release but stated in no challenge, so no checked guarantee
covers them yet.

**Weakest unchecked step:** the orchestrator's single reading of the frozen statements of O97, O100 and O102 (closures
not yet written), and the excerpt choice. Second: the replays of all six families wait on CI (run 46784484141, a full
re-replay dispatched 01:06Z, still held 16 runners at 09:30Z; every later dispatch is queued).

## Start
- 08:28Z. Clone present (`add_repo` not exposed; push works). Local `main` was a stale divergent branch; reset to
  `origin/main` (cfce309; every local commit is on an origin branch, as `start_run.sh` checks). `scripts/start_run.sh`:
  elan, Lean 4.35.0, Mathlib cache. No `LOCK`, no `EXTERNAL_LOCK` (run 0628Z released it with target O open): this run
  took the external test as the long run (`EXTERNAL_LOCK` e2d915d, heartbeats through the run).
- Env: repo ok, local Lean ok, CI working but saturated (see above). openai/math cloned at the pin 3344da5.

## Bottleneck
Run 0628Z's Next: replay status and DONE lines (O88, O91, O92), then the next unread families smallest first (151,
176, 190, 071, 327, 083). Yes on a family → its statement can be DONE once replayed; no → the exact blocker.

## What we did
1. **Replay status** regenerated (PASSED 101, RUNNING 17, PARTIAL 4, FAILED 4, NONE 6). O88, O91, O92 cannot become
   DONE yet: their leanchecker shards and the re-dispatches of run 0628Z are queued behind run 46784484141.
2. **O97–O99** (brief 3f6d19e, readings alone 5fa6de9): O98 closed 3/3 (Mathlib's `copyCount`; Bernoulli sums over
   edge finsets = sums over graphs; reader C's subsets of K_n's edges; `IsLeast` = `sInf`); O99 closed 3/3 (every
   reader's 66 × 66 pattern = `fixedH` by kernel evaluation; copies; one inequality on the frozen minimum gives each
   reader's distance bound); Theorem 1.1's explicit rates have no Lean statement (minor coverage). O97: all three
   readers found Mathlib cannot state their manifold (no `IsManifold` for finite products) → general fix
   `O/c1entropy/closure/ManifoldPi.lean` (`isManifold_pi`, `boundaryless_pi`), closing reader B's manifold readings;
   the challenge does not elaborate under our Mathlib → general fix below.
3. **O100–O102** (brief 26635a5, readings alone 1bc6fce; reader C's breach of the listing rule recorded in
   `O/READER_NOTES_O100_O102.md`): O101 closed 3/3 (path sums = matrix powers by induction through `Fin.snocEquiv`;
   chains relabelled to `Fin m`; norms ↔ seminorms) with the coverage finding above; O102 Theorem 1.1 closed 3/3
   (set integral = the frozen interval integrals; truncations converge pointwise to the frozen principal value;
   reader B's real Schwartz functions through the complex inclusion; compiled at the pin too); O100 frozen
   statements read (sphere charts, Möbius images of the unit disk, removability with "homotopic to the identity").
4. **Annex LIV** (LEDGER): `scripts/external/pin_env.sh` + `PIN=` in `compile_closure.sh` (closures compiled against
   the outside pin's Lean and Mathlib; the O97 challenge elaborates there; the same route serves O93);
   `ManifoldPi.lean`; PROMPT working note on kernel evaluation of large pattern checks (`List.finRange … .all`).
5. Replays dispatched with closures: O-kahnkalai, O-matrixremoval, O-markov; proof only: O-c1entropy, O-koebe,
   O-liphilbert. All queued.

## Measure
- Target O families read this run: 6 (O97–O102); closures: O98 3/3, O99 3/3, O101 3/3, O102 3/3 (Theorem 1.1),
  O97 reader B's manifold readings. Findings: 1 coverage (O101: claims presented as formalized but in no challenge),
  2 minor coverage (O99 explicit rates, O102 scaled form, the latter disclosed in substance).
- General bridges: finite products of manifolds; outside-pin compilation; path sums of Markov chains.

## Later in the run
- **O103–O105** (brief 12ee9eb, readings alone 52db266): O103 finding above (`O/entangled/closure/Gap.lean`,
  `frozen_rate_weaker`; the scope document states δ¹³ without saying δ⁵ is not formalized; the paper notes δ¹³
  follows from its theorem); O104 (Lech): only the Dutta corollary is formalized, disclosed; O105 read. Proof replays
  dispatched (queued). Run 2026-12-02T1028Z took `LOCK` at 10:28Z for parts 2/5, so this run did not edit `STATE.md`
  after that; `STATE.md` 4h already points here.
- Run 1028Z's `LOCK` and this run's `EXTERNAL_LOCK` coexisted as PROMPT instruction 11 intends (it left the external
  targets to this run because the heartbeat was fresh).

## Next
For the run that takes over the external test (`STATE.md` 4h):
1. `python3 scripts/external/replay_status.py`; DONE when PASSED + coverage COMPLETE + drift classified: O88, O91,
   O92 (run 0628Z's list), O98, O99, O101, O102 (this run's closures; drift of Readings.kahnkalai, matrixremoval,
   markov dispatched 09:51Z; liphilbert not yet).
2. O102: the scaled form (no Lean statement; a scaling argument from the frozen `main`). O101: close the readers' Naor and James–Enflo readings by
   importing `OAI.Analysis.MarkovType.ClassicalRenorming` in a closure (it compiles in the replay at the pin).
3. O97 closures at the pin (`PIN=` route; pin environment: `scripts/external/pin_env.sh`): entropy bridge
   (s_f(n, ε) ≤ net count at ε/2; `netEntropy = coverEntropy`), ambient C¹ ⇒ `ContMDiff` (sphere charts), homology
   transport. O100: Möbius images of the unit disk = the readers' three families; charts.
4. O103: message sent; if OpenAI's δ¹³ is all their Lean has, the row stays NOT DONE with the finding. O105: read
   the frozen statement (Mathlib `TM2ComputableInPolyTime`, the encodings) and close. O104 Dutta corollary closures.
5. O93 closures via `PIN=`; O-chromatic match step; run 0628Z's items 4–5. Next unread families smallest first
   after 106 (`family_map.py`).
