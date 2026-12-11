# Run 2026-12-11T0228Z

Role: auditor from 02:30Z (run 2026-12-10T2228Z held both locks); **lock holder from 03:03Z** after 2228Z released
them (6abc687e). Locks released at the end of this run.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). A5 (Anthropic's `lattices`, paper 4,
"Public-key encryption from GapSVP within Õ(n), classically") now has its meaning links checked in Lean: every
mathematical object its headline claims use (λ₁, nd_min, the LWE advantage, Regev's IND-CPA advantage, and the
parameters) is the same number in Anthropic's frozen statement and in two independent blind readings. Every reading
of the third reader (C, Haiku) is now settled in Lean as defective, in all four papers. A5 stays **NOT DONE**: no
reading is closed yet. The open part is the machine.

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **Paper 4's frozen definitions mean what the paper says, as two blind readers read it.** There are 14 bridge
   theorems (`A/lat4/bridge/`, Closure.Bridge4*).
   - Cold-built at Anthropic's pin (Lean 4.34.1, Mathlib d13f23b), with standard axioms. A hostile Opus referee found no defect.
   - Frozen `successiveMinimum (latticeOf B) 1` equals reader A's λ₁ of Bᵀ and reader B's λ₁ of B.
   - `minNormalizedDet` equals both readers' nd_min. This needs the covolume to be independent of the basis, which is proved.
   - `LWETest.advantage` of a reader's oracle equals the reader's advantage (the Gaussian detail is under What we did).
   - `cpaAdvantage` of Regev's scheme equals both readers' IND-CPA advantage.
   - `Nat.clog`, `largestExponent`, `sampleCount` and `noiseRate` equal the readers' versions.
   - The readers differ from the frozen statement only at degenerate points: noise rate 0, where both readers'
     error "laws" have mass 0, and reader B's k(n) for n ≤ 2. The paper's claims concern neither.
2. **Reader C's readings carry no weight, and each case is now a Lean fact, not a judgment** (`A/refC/`, details under
   What we did). So A5's claims rest on readers A and B, two per claim.

**Weakest unchecked step:** the machine. The frozen theorems are about Anthropic's word machine; readers A and B
use their own oracle Turing machines. Anthropic's own proof contains the paper-4 theorems for (k+3)-tape
probabilistic oracle Turing machines (`main_turing`, `easy_turing`, `moduli_turing`), so the remaining gap is a
proved simulation of Anthropic's `OracleTuring` by each reader's machine, plus the input and query translators
(`A/lat4/PLAN.md`).

**Measure:** A5 checked meaning links went from 0 to 14 (paper 4). Reader-C readings settled in Lean went from 1
to 4 (four papers). Writer times were 6–14 minutes for the bridges and 6–34 minutes for the referees. Two
outside-replay lines moved from "infrastructure blocker" to PASSED (O40, O107; replay 48526481334, read this run).
One CI defect was fixed: nanoda's fallback could never run after a stall.

## Environment
- The repo was reachable; `add_repo` is not exposed. The stale shallow local main was reset to origin/main.
  `start_run.sh` installed Lean 4.35.0.
- Pin env `/home/claude/pin-lat` (`pin_env.sh`, about 6 min). The trusted modules were compiled with `mk_module.sh`.
  The outside project was not built: the build refused in run 0028Z is not needed (blocker marked resolved). The
  54-module import closure of `QLStatement.Base.Model.Turing` (Anthropic's oracle TM model) is also compiled in
  `/home/claude/lat-work`, but only in this container.
- CI: external.yml 48703365003 (A-lat-papers2to4 with the bridges), 48704898786 (O-planarpacking, nanoda share
  25), 48704915838 (O-sunflower, resume). All three were running at the end.
- Subagents: 5 Opus bridge writers, 1 Opus referee, 3 Opus reader-C referees. Machine: 2 cores, 7 GB.

## Bottleneck
A5 had 63 readings and no closure. A yes on the bridges would mean the frozen definitions and the blind readings
agree on every mathematical object. A no would mean a meaning gap, which would be a finding. The answer was yes, so
the machine is the only remaining gap.

## What we did
1. Built the pin environment and compiled the 9 trusted modules of `PaperDefs.P04` and readers A and B there.
   Committed the bridge stubs before the writers started (597b1542). One stub was caught by the degenerate-parameter
   check before dispatch: `regev_B` at n = 1, where the noise rate is 0.
2. Five writers worked in one message. All 14 bridges were proved; `Final` re-elaborates the stub statements
   verbatim. Cold build, then referee, then manifest line extended and dispatched.
3. Took both locks when 2228Z released them. Applied auditor 0028Z's record proposals: row A5 and the blocker.
4. `stale_verdicts` listed O14, O107 and O111 as failed. The CI record shows O-mub and O-erdosap PASSED in
   48526481334, so rows O40 and O107 were updated: their remaining gaps are disclosed. O-planarpacking passed build,
   match, axioms and leanchecker 8/8, then upstream nanoda took all of the remaining step and the fallback had −15 s.
   This was fixed in `replay.sh` and `external.yml` (`nanoda_share`) and re-dispatched with share 25. O-sunflower ran
   out of build time again and was re-dispatched to resume from its 2.9 GB artifact.
5. Found the machine route through Anthropic's `_turing` theorems and checked that their `Good` hypothesis is the
   frozen advantage (`A/lat4/PLAN.md`).
6. Ran the reader-C referees (CRef2–4) against a brief committed first.
   Results:
      - paper 2 Thm A(b) is proved outright by an "algorithm" that ignores its oracle (`CRef2`);
      - paper 3 has no algorithm at all, because `QAlg` needs an injective bit code of a type that contains ℂ, and
        Thm C is refuted (`CRef3`);
      - paper 4 Thm 1.2 is refuted: reader C's code is not self-delimiting, so a YES instance and a NO instance share
        an input string (`CRef4`, 619 lines, including an honest lower bound on an LWE advantage);
      - paper 1 Thm 1.1 was already proved vacuous (run 0028Z).
      So A5's claims rest on readers A and B, two per claim.
   LWE bridge detail:
   - `LWETest.advantage` of a reader's oracle equals the reader's advantage. This goes through the Gaussian
   `gaussianReal 0 (s²/2π)` rounded by ⌊½ + e⌋, which is reader A's normalized ∫exp(−πx²/s²) and reader B's sum
   of interval integrals.

## Annex LIV
- **Fixed (CI):** upstream nanoda was given all remaining step time, so the let-fvar fallback was unreachable on the
  stalls it exists for. Upstream now gets 67% by default. Evaluate on 48704898786.
- **Working note (PROMPT):** try to break weak readings in Lean before closure work. A closure may import the outside
  project's own kernel-checked proofs. Compile trusted outside definitions without building the project.
- **Repeated pattern, root cause:** Haiku as third reader produced a defective reading in 4/4 papers on complexity
  claims, and a brief line did not stop it. The fix adopted is the break-it-first gate above. Not decided here: a
  different third model, because the constitution's three-model rule leaves only Haiku.

## Next
- Read 48703365003 (A-lat-papers2to4 with readers A, B and the bridges; coverage 0 expected), 48704898786 and 48704915838.
- A5 paper 4 machine closure per `A/lat4/PLAN.md`: first the general simulation `OracleTuring k Q` → reader A's
  `POTM` (multi-tape to one work tape, lazy coins, oracle calls), with stubs checked at k = 0 and τ = 0, then the
  translators, then the glue with `main_turing`.
