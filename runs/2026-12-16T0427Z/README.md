# Run 2026-12-16T0427Z

Role: lock holder (LOCK and EXTERNAL_LOCK) from 04:31Z (scheduled); run 2026-12-16T0027Z had released both locks at
02:50Z. Environment: repository reachable; local Lean 4.35 (ours) and 4.34.1 with OpenAI's Mathlib (`/home/claude/pin`,
rebuilt this run with `pin_env.sh`); OpenAI's release cloned at d8a83e95f (`/home/claude/ext/math`); CI working
(external.yml), but the runner pool was saturated all run by leanchecker shards of failed Schanuel replays.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make): two more of OpenAI's December claims
reach DONE (statement level), every blind reading of five more of its challenges is machine-checked equivalent to the
frozen Lean, and the p-adic half of family 382 is read and mostly closed.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statements of abc (three classical forms) and of the Hoffman basis, Zagier's formula and the algebraic independence
of π, ζ(3), ζ(5), … say what the papers say and are proved on two independent kernels; that its Lean statements of
e^β and π, e+π and e·π, e^e, 2^e, the irrationality of ζ(2k+1), the transcendence of ζ(3) and the approximation
exponents of π mean exactly what three independent blind readers wrote (27/27 equivalences checked on CI); and that
its p-adic logarithm, defined by `Classical.epsilon`, is the genuine normalized logarithm (existence and uniqueness
proved against the frozen definition).

**Weakest unchecked step:** the second kernel (leanchecker) on the five round-3 lines and on O-padiclog, and the
whole replay of Schanuel and of the four exponentials (failed twice on runner memory, our infrastructure; re-dispatched
with the fix). On the reading side: round 4's claims 3 and 5 were read from the brief's paraphrase (our excerpt cut
the theorems), and Gross–Kuz'min is not closed.

## What we did
1. CI: O165 (abc) and O168 (Hoffman, Zagier, π/odd zeta) DONE (statement level) from 49698109589 and 49703429020.
2. Round 3 (O170): five untargeted challenges of the 2026-12-14 update (`AlgebraicIndependenceExpPi`,
   `TranscendentalExpExp`, `ExponentialPowers`, `RiemannZetaValues`, `PiPolynomialApproximation`): manifest lines and
   frozen-proof replays first, then brief and excerpts, three blind readers, two closure writers
   (`O/consts/closure/`, 63 theorems, both directions). CI: match, axioms, nanoda PASSED on all five; coverage 27/27.
3. Round 4 (O171): `PadicLogarithms` (Leopoldt/Gross–Kuz'min paper): brief, excerpts, three blind readers, four closure
   writers (`O/padic/closure/`): log bridge, claims 1, 3, 6, 7 both directions, claims 2, 4 frozen ⇒ reading;
   Gross–Kuz'min stubs in `RegulatorsWIP.lean`; claim 8 (number-field coefficients) has no Lean statement.
4. Annex LIV: (a) replay builds under memory pressure: pause watchdog, then the lean gate (`replay.sh`); (b)
   `make_excerpt.py` refuses excerpts that cut a statement, and takes several sources (LEDGER).
5. Re-dispatches: O-vojta, O-cfourexp (49719076325; O-vojta PASSED), A-lat-papers2to4 with 8 shards (49719108941),
   O-schanuel (49720307510 lost, then 49735692389 with the gate), O-fourexp (49735790674).

## Measure
Reading claims closed in Lean this run: 27/27 (round 3, both directions) + 18 of 24 (round 4: 12 both directions, 6
one direction); on CI 27/27 (round 3); DONE rows +2 (O165, O168). Tool defects found and fixed: 2 (replay memory,
excerpt cut). Not done: an auto-mode refusal stopped this run from cancelling run 49685731874, whose 32 leanchecker
shards rebuild a closure that cannot build there (14 failed by 06:35Z) and hold runners.

## Next
See `STATE.md`.

Now: done; locks released.
