Finished (locks released at the end; leanchecker shards of O-piexp and O-gausssum, the O-sidorenko replay, coverage-only run 48500982418 and the four resumed large builds continue on CI).

# Run 2026-12-10T0628Z

Role: scheduled; lock holder from 06:31Z (`LOCK` and `EXTERNAL_LOCK`, both free since 158530c8).

**THE RESULT:** part 3 (the gates on AI science the program did not make). Four claims that OpenAI's manuscripts make and their Lean does not state were proved in Lean from OpenAI's frozen statements, instead of being recorded as coverage gaps: the Flint–Hills series converges (O9), χ(G) ≤ C·h(G) (O42), the log-weighted first moment of cubic Gauss sums (O127), and the Sidorenko counterexample's amplification and failure of injective supersaturation (O67). Sixteen readings.

**What can a scientist now trust without checking it themselves, that they could not before?** That the Flint–Hills series Σ 1/(n³ sin² n) converges follows in Lean, with standard axioms, from the exponent bound OpenAI's library proves for π (the abstract's headline consequence; OpenAI's scope document calls it "outside this selected statement"). Combined with the replayed proof of that bound (O-piexp, match, axioms, two kernels), this is a machine-checked proof of the convergence, resting only on Mathlib, OpenAI's Lean and our 373 lines. Also χ ≤ C·h for O42, Σ G(π) log N(π) ~ (6/5)c* X^{5/6} for O127, and for O67 that t(H,F)/p(F)^66 can be made arbitrarily small and injective supersaturation fails. Measure: statement-level coverage O9 6/10 → 10/10 (CI 48492894447), O42 3/6 → 6/6 (CI, leanchecker 4/4), O127 10/17 → 13/17 (CI 48495878063), O67 7/16 → 13/16 (local at the pin; replay 48500873356); and on CI, O151 15/15 and O155 35/38 read (lines the sweep had missed).

**Weakest unchecked step:** the second kernel's whole-closure replay (leanchecker) of O-piexp and O-gausssum was running at the end (match, axioms and nanoda passed); O67's new count is a local compile until 48500873356 finishes. The four resumed large builds (O14, O40, O107, O111) were still in their replay step at 08:05Z, so whether the 0428Z resume fix works is still unknown.

## Environment
Repo reachable; `add_repo` not exposed, clone present (shallow, detached; unshallowed and fast-forwarded to 158530c8). `start_run.sh`: Lean 4.35.0, Mathlib cache. OpenAI's release cloned at 3344da5 (`/home/claude/oai-math`, blob-filtered clone, 1.5 min); pin environment `pin_env.sh` (Lean 4.34.1, Mathlib d13f23b, cache already present: 1 min). No outside library builds were needed: every closure of this run uses only the comparator challenge stubs. 2 cores, 7 GB. Subagents: three closure writers (Opus; O9 20 min, O42 4 min, O127 12 min), one referee (Sonnet). Heartbeat `scripts/external/heartbeat.sh LOCK 12`.

## Bottleneck
The coverage gaps that remain in target O fall into two kinds: claims absent from OpenAI's library that need research-size Lean (O118 flatness, O122 pointwise equivariance for the uncountable automorphism group, O90 principal values, O101 Asplund averaging), and consequences the manuscripts derive in a few lines from a frozen theorem. The second kind had been recorded as "no Lean statement" (disclosed or not) instead of proved. A yes (closable in one run) turns recorded gaps into checked claims; a no would leave them as recorded gaps. This run took three of the second kind.

## 1. Closures (three writers in one message, then a third; brief `BRIEF_CLOSURE_WRITERS.md`)
| Family | Readings closed | Route | Module(s) | Count |
|---|---|---|---|---|
| O9 | Flint–Hills: A (partial sums, summable), B, C | first conjunct of the frozen `main` at ν = 9/4; Alekseyev's argument: \|sin n\| ≥ (2/π)\|n − kπ\|; on [16^j, 16^(j+1)) the points n − kπ are d/32^(j+1)-separated and away from 0, so Σ 1/e² ≤ 4/s² by an injective floor map; block sum ≤ (1024π²/d²)(1/4)^j | `O/piexp/FlintHills.lean` (Mathlib only, 336 lines), `ClosureFH.lean` | 6/10 → 10/10 (local, pin) |
| O42 | Corollary 1.2, A B C | χ ≤ ℓ (the same list at every vertex) | `O/listhadwiger/ClosureCor.lean` | 3/6 → 6/6 (CI 48492894447) |
| O67 | Corollary (i) amplification and (ii) injective supersaturation fails, A B C | densities multiply under the categorical product (t/p^66 = r^k → 0); blow-ups keep t and p, injective ≤ all homomorphisms, (N−34)^35 ≤ (N)_35, p* = p(G) < 1, δ = (1 − r)/2 | `O/sidorenko/AmpLemmas.lean`, `ClosureAmp.lean` | 7/16 → 13/16 (local, pin) |
| O127 | log-weighted form, A B C | Abel summation (`sum_mul_eq_sub_sub_integral_mul`) from `patterson_firstMoment`; the sum over primary primes rewritten by norm as Σ_{k ≤ ⌊X⌋} c(k) | `O/gausssum/LogLemmas.lean`, `ClosureLog.lean` | 10/17 → 13/17 (local, pin, all three frozen targets) |

Every closure was recompiled here, independently of its writer, at the pin with COVERAGE; standard axioms on every new declaration; grep for sorry/axiom/native_decide/opaque/extern empty. Referee (Sonnet, statements only) on O9: STANDS (radians, index from 1, no 1/0 junk since sin n ≠ 0, hypothesis exactly the frozen first conjunct, not vacuous; the μ(π) = 2 conjunct is not used). Prior art (from memory, not looked up: the family's verdict is written, but no review of the family was read): Alekseyev (2011) showed the series converges if μ(π) < 5/2; this is that argument. Not a new mathematical result: a checked link from OpenAI's theorem to the claim its abstract makes.

Still open in these families: O127's rational-prime asymptotic (3 readings; needs G(π) + G(π̄) = S_p/√p) and reader A's power cancellation (1).

## 2. CI read
- Leanchecker 4/4: O-epni, O-percolation-qt, O-qac-parity, O-klinvariance (two shards lost their runner, re-run by `rerun_lost.sh`, passed), O-auslander, O-coboundary, O-harmonicdim, O-trihilbert. O-freeising shard 1 (lost runner, re-run) and O-vlasov shard 2 running.
- Coverage sweep re-read with 48478728748, 48480773148, 48484540327 (`sweep/families.md`): COMPLETE 37 → 47 families; the 0428Z closures confirmed on CI (O90 17/23, O142 7/7, O106, O124, O129, O136, O145, O149 complete, O141 17/20, O122 10/13). New reads: O127 10/17 (its open claims are the ones the row names in prose), O151 12/15 and O155 33/38 with lines unread (O-directional-vh, O-minuncut-2cnfc, O-maxcut-c: coverage-only run 48493600937 dispatched).
- Resumed builds (48481046102, 48481063701, 48481080116, 48481096914): still in the replay step; their trim line can only be read when they finish.

## 3. Annex LIV
`compile_closure.sh` counted only closures passed before `--` and said nothing about the others, so the O9 writer's first compile showed every reading NOT CLOSED. The script now warns for each closure after `--` that COVERAGE will not count (control: O42's corollary module after `--` alone gives 3/6 with the warning; passed before `--`, 6/6).

## Next
- Read leanchecker of 48492894447 (O-piexp) and 48495878063 (O-gausssum): O9 DONE (statement level) when O-piexp is 4/4; O42 DONE now (every line PASSED, 6/6): write it in the row's verdict. O127 row: update the CI count.
- Read the O-sidorenko replay 48500873356 (COVERAGE must print 13/16) and leanchecker; update row O67.
- Read coverage-only run 48500982418 (O-mcgap-a/b/c): if the three `reading_maxcut_gap` close, O155 is 38/38 on CI.
- Read O-vlasov shard 2 (re-run, 48484540327 attempt 2) and the four resumed builds' "trim (content check)" lines (artifacts of O-mub and O-erdosap expire 2026-12-11 07:45Z).
- More corollaries of the same kind (PROMPT working note of this run): O127's rational-prime asymptotic (needs G(π) + G(π̄) = S_p/√p), O47's Corollary 1.2, O33, O38, O44's directed-triangle consequence (not read blind: read first).

CI of the main judge (`lean.yml`) not run: every commit carries the skip marker (nothing under `Checked/` or `Work/` changed); `scripts/goal_guard.py` run locally: ok.
