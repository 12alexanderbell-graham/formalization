Finished (locks released at the end; O-halving leanchecker and O-gausssum leanchecker shards 1–3 continue on CI; O-gausssum shard 4 lost its runner, to re-run when the run completes).

# Run 2026-12-10T0828Z

Role: scheduled; lock holder from 08:29Z (`LOCK` and `EXTERNAL_LOCK`, both free since 9b83d5c9).

**THE RESULT:** part 3 (the gates on AI science the program did not make). Claims that OpenAI's manuscripts derive from a frozen theorem, and that its Lean does not state, were proved in Lean from the frozen statements instead of being recorded as gaps: O44's two corollaries (directed cycles; Seacrest's weighted forms), O47's Corollary 1.2 (the symmetric L_p Brunn–Minkowski inequality), and O74's Theorem 1.2 link, which until now rested on a numerical test. 33 readings closed; O9, O42, O44, O47 written DONE (statement level).

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's proof of Seymour's second-neighbourhood conjecture (if its Lean proof is right, which the replay checks) gives, by machine-checked proofs, every consequence its manuscript states: δ± ≥ n/3 forces a directed triangle, the non-neighbour bound, n ≥ 3r + 1 at directed girth four, and all three weighted forms (vertex weights, a weighting good at every vertex, Seacrest's arc weights); that OpenAI's log-Brunn–Minkowski theorem gives the symmetric L_p inequality for 0 < p < 1; and that OpenAI's `switchCount` bounds the readers' sweep count of switches at every rank, so Theorem 1.2 as the manuscript states it follows from OpenAI's Lean. Measure: O44 3/5 → every source claim closed (new line O-seymour-cor 21/21 on CI, 48514724493, leanchecker 4/4), O47 3/6 → 6/6 (CI 48514724493, leanchecker 4/4), O74 3/9 → 6/9 (CI 48517699255 replay PASSED), O155 35/38 → 38/38 on CI; four rows written DONE (O9, O42, O44, O47; 77 of the table's 160 rows DONE).

**Weakest unchecked step:** O74's new closures have passed match, axioms, nanoda and the coverage gate, but the second kernel (leanchecker) was still running at the end. The O44 verdict sets aside two first-round claims as reader guesses rather than source claims (see section 2); that classification is a judgment, recorded with its evidence.

## Environment
Repo reachable; `add_repo` not exposed, clone present (shallow, stale local `main`; `git checkout -B main origin/main`, then `start_run.sh`: Lean 4.35.0, Mathlib cache; `scripts/nanoda/ShardMain.lean` fails to elaborate under 4.35 (unknown module prefix `Export`), not used this run). OpenAI's release cloned at 3344da5 (1.5 min), pin environment `/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b). 2 cores, 7 GB. Subagents: three blind readers (Opus, Sonnet, Haiku), four closure writers (Opus; O44 cycles 24 min, O44 weighted 26 min, O47 30 min, O74 13 min). Heartbeat `scripts/external/heartbeat.sh LOCK 12`.

## Bottleneck
`stale_verdicts.py` now shows 75 NOT DONE rows whose every replay line PASSED: the proof side is finished and only statement-level items are open. Many are corollaries the manuscript derives in a few lines. A yes (closable from the frozen statement) turns a NOT DONE family into DONE; a no leaves a named gap. This run took the oldest such rows with a derivable corollary (O44, O47) and O74's judgment link.

## 1. O44: the corollaries read blind, then closed
The first round's brief (2026-11-27) stopped one line before the directed-triangle sentence. New brief `O/BRIEF_O44_COROLLARIES.md` (sections 4 and 5 of the manuscript, sha256-pinned excerpts), committed before the readers; readings A (Opus), B (Sonnet), C (Haiku) committed alone at 6ccba150. Reader C tried once to open `PROMPT.md` (outside the brief; the read failed on size, no content loaded; PROMPT.md holds no Lean of the family).

| Claims | Route | Module | Count |
|---|---|---|---|
| thm:main, cycles (i)–(iii), A B C | N₂⁺(v) ⊆ Z(v) without directed triangles, the frozen good vertex, disjoint {v}, N₁⁺, N₁⁻, Z | `O/seymour/closure/CyclesLemmas.lean`, `ClosureCycles.lean` | 12 |
| weighted (iii), A B C | Seacrest's arc-weighted form by an integer blow-up V × Fin K, arc (u,i)→(s,j) iff u→s and j < ⌊N·w(us)⌋; margin argument with N·margin > 2n | `O/seymour/weighted/WeightedLemmas.lean` | 3 |
| weighted (i), A B C | (iii) with w(us) = η(s) | same | 3 |
| weighted (ii), A B C | strict separation (`geometric_hahn_banach_compact_closed`) of M·simplex from the nonnegative orthant; the separating ξ contradicts (i) on the reversed graph | same, `ClosureWeighted.lean` | 3 |

The new readings reuse the names `ReaderA/B/C.*` of the first round's `Readings.seymour`, so the two modules cannot be imported together (`environment already contains 'ReaderC.outN2'`): new manifest line O-seymour-cor. Recompiled here at the pin independently of the writers: 21/21, standard axioms.

## 2. O44 verdict: two first-round claims are not source claims
Coverage-only 48519577160 on O-seymour: 3/5. Open: `ReaderA.reading_triangle` and `ReaderB.reading_seymour_directed_triangle`, written without the sentence in their excerpt (reader A's comment: "not a reading of the source; it is my guess"), with minimum out-degree only. That is the triangle case of the Caccetta–Häggkvist conjecture, not the paper's claim, which assumes δ⁺ and δ⁻ ≥ n/3 and was read blind and closed 3/3 this run. Row written DONE (statement level) with this stated.

## 3. O47 and O74
- O47 Corollary 1.2: from `main` at weight s = tB^p/c (A = |K|^{1/n}, B = |L|^{1/n}, c = (1−t)A^p + tB^p), weighted AM-GM on the sphere gives λ·logCombination K L s ⊆ 𝒲[f_p] with λ^n|K|^{1−s}|L|^s = c^{n/p}; 𝒲[f_p] lies in a ball, so `toReal` is faithful; p < 1 is not used. `O/logbm/`.
- O74 Theorem 1.2: across a switch at σ only the pair with slope σ changes order, so the marked set changes only when exactly k − 1 points lie below it (OpenAI's `belowCount`); every reader's switches map into OpenAI's pairs, so S_k ≤ `switchCount`. Replaces the numerical agreement test of 2026-12-02 (5,895 cases) by a proof. `O/halving/`. The k-set corollary stays open (it needs a rank-sensitive bound).

## 4. CI read
O-piexp 48492894447 shard 3 lost its runner, re-run by `rerun_lost.sh`, passed: O9 DONE. O-listhadwiger leanchecker 4/4: O42 DONE. O-sidorenko 48500873356 PASSED, COVERAGE 13/16, leanchecker 4/4 (O67 stays NOT DONE: forcing readings). Sweep over 19 runs: O155 38/38, COMPLETE 48 families. O-gausssum 48495878063 shard 4 lost its runner (shards 1–3 running at 10:10Z). Resumed builds: O-erdosap 48481063701 lost its runner in the pack step after the replay (log 404); O-planarpacking, O-mub, O-sunflower still in the replay step at 10:06Z (started 05:39Z; the 6 h job limit ends them by 11:39Z).

## 5. Annex LIV
- `stale_verdicts.py` gains CLOSURE QUEUE: NOT DONE rows whose every matched line PASSED (75 at this run's start). Why: O44 and O47 sat NOT DONE from 2026-11-27 with replays PASSED and one derivable corollary each; nothing listed them. `start_run.sh` prints it at every start. Experiment: later runs pick closure rounds from this list; a row that leaves it should be DONE or carry a named gap.
- Evaluation of run 0628Z's experiment (`compile_closure.sh` warns when a closure is invisible to COVERAGE): the four writers of this run passed every module before `--` and lost no compile round to it.
- PROMPT working note: a second reading round of a family gets its own manifest line.

## Next
- Read O-halving 48517699255 leanchecker (O74 stays NOT DONE on the k-set corollary) and O-gausssum 48495878063 (re-run shard 4 with `rerun_lost.sh` once the run completes).
- Read the four resumed builds (O-planarpacking 48481046102, O-mub 48481080116, O-sunflower 48481096914 end by 11:39Z; O-erdosap 48481063701 lost its runner after the replay step: re-dispatch).
- Next closure round from the CLOSURE QUEUE (`stale_verdicts.py`): read each row's open item; first the derivable corollaries (O38 needs Bruck's theorem; O33 needs Dutta–Lahiri, disclosed). Among open readings of DONE rows, O72's noise sensitivity follows by the manuscript's random bucketing plus monotonicity of NS_η (Boolean Fourier), a few hundred lines.

CI of the main judge (`lean.yml`) not run: every commit carries the skip marker (nothing under `Checked/` or `Work/` changed); `scripts/goal_guard.py` run locally before the final commit.
