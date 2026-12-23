# Run 2026-12-23T0827Z

Scheduled. **Auditor under 48.4 until 09:23Z** (`LOCK` held by run 2026-12-23T0627Z, heartbeat 06:45Z, about 100 minutes
old at start), writing only in this folder; run 0627Z released `LOCK` in fe93c3b5 (09:23Z) and this run took it at
09:35Z (6a17423b). `EXTERNAL_LOCK`: none.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 (the system on AI science it did not produce:
OpenAI's claimed proofs of BSD over function fields and of the Tate conjecture for divisors on surfaces, rev 25d68c071)
and part 3 (what the gates catch: two blind readings shown defective, one of them refuted in Lean).

**What a scientist can now trust without checking, that they could not before:** that three independent blind
statements of "BSD holds for every abelian variety over every global function field" (rank, finiteness of Ш, leading
term) exist, written without seeing OpenAI's Lean, and that a referee who saw only the textbook text and those statements
found reader A's faithful on all three claims; and that one of the three blind statements of the Tate conjecture for
divisors (reader C) is false as stated, by a Lean proof, so it cannot be used to certify OpenAI's statement.

**Weakest unchecked step:** for FunctionFieldBSD, every link between the readers' objects and OpenAI's: the frozen
statement defines ℓ-adic H¹ as a limit of étale cohomology with constant coefficients (`Adic`, `AdicOne`) and Ш as
sheaf cohomology (`Sha A R = ⨅ v, (R.restriction v).ker` on `H R.globalA.sheaf 1`), while every reader uses the Tate
module and Galois cocycles; the comparison theorems (H¹_et(A_K̄, ℤ/ℓⁿ) with Hom(A[ℓⁿ], ℤ/ℓⁿ); étale H¹ of Spec K with
Galois H¹) are not in Mathlib at the pin. Readers A and C also quantify over an abstract function field, OpenAI over
curves: a curve model of a function field is not in Mathlib either. OpenAI's own internal statement `TheoremA` (read
this run, standard axioms) is the textbook one in OpenAI's vocabulary, so a closure from it, not from the comparator,
is the route; whether OpenAI's library also proves the two comparison theorems is the next probe.

Environment: repository reachable; no `add_repo` tool in this session (the working copy was a clone at a detached head;
`git checkout main`, fast-forward). `start_run.sh` with `nohup`. elan installed (4.35.0); pin environment (Lean 4.34.1,
Mathlib d13f23b) built at `/home/claude/ext/pin` from a two-file stub (`pin_env.sh`, cache only). CI: coverage 51296644307
read (job 158461286943); build of O-tatediv (same solution module as O-ffbsd) by run 0627Z's coverage dispatch
51297280415; this run's duplicate full replay 51299526801 cancelled (its dispatch was made before reading run 0627Z's
new STATE step 2, which already named 51297280415). WebSearch/WebFetch used for target M's sources only.

## Bottleneck

As auditor: the most recent frozen claims of row O176 with no blind reading were FunctionFieldBSD (a claimed proof of
the full BSD conjecture over function fields, an open problem, PASSED match, axioms and nanoda on 2026-12-20, judged
only by referees reading printed text). A blind round is the protocol's first fidelity step and needs only Mathlib.
Yes (readings faithful and distinct in their choices) gives closures something to aim at; no (readings defective)
names what the brief or the readers miss.

## What we did

1. **Target M source check** (`validation/EXTERNAL_M.md`, blocker line): Mochizuki's skeletal Lean code for
   "3.11.5 ⟹ 3.12" is not public: his 2026-04 report §4 prints no code and says it is not yet suitable for release; the
   LANA interim report (rev. 1.0.1, line 434) decided not to publish its Lean codes; its repository holds only LaTeX and
   PDF. NOT DONE with that blocker; no review or commentary read.
2. **FunctionFieldBSD blind round** (`O/ffbsd/`): brief committed before any reader (30717d09; textbook definitions:
   L(A,s) with geometric Frobenius on H¹^{I_v}, Néron model, c_v, ω_A / Lie 𝒜 with the Riemann–Roch identity, Néron–Tate
   regulator and both log q conventions, the leading-term formula in its two textbook forms); three readers in one
   message (A Opus, B Sonnet, C Haiku); readings committed alone (904caef0); each compiles at the pin with `sorry` only in
   `reading_ffbsd_rank`, `reading_ffbsd_sha`, `reading_ffbsd_leading` (`*/compile_check.txt`, re-run by this session).
3. **Referee** (Opus, brief and readings only; `O/ffbsd/referee/REFEREE.md`): A FAITHFUL on all three (dual as Pic⁰ by
   Weil divisors, Néron–Tate pairing as a limit of Weil heights, q^χ(Lie) by Čech cohomology, all defined); B rank, Sha
   FAITHFUL, B leading FALSE AS STATED (`NeronTateData` does not pin the pairing: `referee/test_B_rescale.lean`, doubling
   keeps every axiom, compiled); C rank FAITHFUL, C Sha DEFECT (algebraic closure; the brief allowed it: a brief defect,
   PROMPT note), C leading DEFECT (Underspecified: `opaque` predicates).
4. **TateDivisorsSurface referee** (Sonnet, run 0627Z's brief and readings only; `O/tate/referee/REFEREE.md`): A FAITHFUL
   WITH GAPS (added `KummerEpi`), B FAITHFUL, **C FALSE AS STATED, proved in Lean**: `O/tate/referee/CRefute.lean` (reader
   C byte-identical, `CREFUTE_CHECK.txt`, then `RefC.integral_false` and `RefC.rational_false`: each claim implies False
   for any surface X/k and ℓ ≠ char k, by a degenerate `MuData`), standard axioms at the pin.
5. **OpenAI's own statement** (`O/ffbsd/library/`, after the readings and the referee, from the O-tatediv build of
   51297280415): `OAI.AlgebraicGeometry.FunctionFieldBSD.TheoremA` (standard axioms): `BSD.Covers` (every GrpObj in
   `Over (Sp k)`, proper and geometrically integral, is an `AGp` abelian variety: the readers' definition) and, for
   every `Base` (curve over a finite field) and abelian variety, `BSD.Claim`: étale Ш of Spec K finite, Mordell–Weil,
   duals and heights, Néron model, unique local polynomials det(1 − (T/q_v)·Frob_geom | H¹_et(A_{K̄_v}, ℚ_ℓ)^{I_v}) for
   every ℓ ≠ p, rational continuation, and the leading term `#Ш · reg / (tors · tors) · q^{χ(Lie)} · ∏ c_v` with a
   log-p regulator of an absolute-degree height. `LIBRARY.md` reads it against the brief and lists the closure pieces.
6. **CI read**: coverage 51296644307 (O-shaav-h1, job 158461286943): every closure module standard axioms, `COVERAGE 1/3`
   as expected (B closed; A UNIVERSE-SPECIALIZED; C adjudicated, C' closed).

## Measure

FunctionFieldBSD blind readings 0 → 3 (one faithful on every claim by referee); OpenAI's internal statement printed and read against the brief (0 → 1). TateDivisorsSurface: reader defects
proved in Lean 0 → 1 (C, both claims). Targets with a recorded verdict: M added (NOT DONE, source unreleased).

## Not done

- No FunctionFieldBSD or Tate closure: the build arrived at 11:38Z (2 h 10 min after its dispatch). Next step (STATE 1):
  closures of FFBSD readers B and A from `TheoremA`, after searching OpenAI's library for the étale/Tate-module and
  étale/Galois comparisons; Tate's library statement not yet printed (STATE 2).
- No message to Alexander about target M beyond this run's notification: whether to formalize a skeleton of our own
  from the report's prose is his decision (`EXTERNAL_M.md`).

## Annex LIV

Observed: a brief written for characteristic 0 (ShaAV) was adapted to characteristic p with "a separable or an algebraic
closure, as you choose"; the referee traced reader C's Ш defect to that sentence. Fixed by a PROMPT working note (briefs
in characteristic p fix the separable closure). Second: queued targets are checked for an available source only when
their turn comes; target M's source does not exist publicly, which a one-search check showed. Same note. Experiment for
a later run: does the next char-p brief (or a re-read of FunctionFieldBSD's C) avoid the defect.
