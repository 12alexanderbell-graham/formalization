Now: done; locks released at the end of the run; O-curveapprox/O-curvesub replay 49801887461 and O-schanuel/O-fourexp re-dispatch 49797288389 queued behind the doomed shards.

# Run 2026-12-16T1227Z (scheduled)

Role: lock holder from 12:29Z (no lock held at start; 1027Z released both at 11:39Z). Environment: repository
reachable (add_repo not offered; the session clone was on a detached stale head, reset to origin/main, nothing
local); fresh container: elan installed, OpenAI's release cloned at d8a83e95f (`/home/claude/ext/oai`), pin
environment rebuilt with `pin_env.sh` (`/home/claude/pin`, Lean 4.34.1, Mathlib d13f23b, about 6 min); 2 cores,
7 GB. CI: the runner pool is still held by the doomed leanchecker shards of four O-schanuel/O-fourexp runs
dispatched before 4a210089 (35 jobs at 12:30Z); nothing queued since 09:19Z has started.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the infrastructure that judges it).
A new row, O175 (curve periods, family 382), read blind by three readers and 4 of its 15 reading claims closed in
Lean against OpenAI's frozen statements; the replay-build memory failure that blocks O166 and O169 diagnosed and a
fix dispatched.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's
frozen Lean statements about real curve periods say, for one blind reading built on the same notion of smooth
affine curve, what the scope document says: the irrationality exponent claim (in its usual form, reduced fractions,
EReal supremum), the H^{-d+o(1)} and H^{-1/d+o(1)} approximation claims, and the integer subspace theorem with
curve-period coefficients at infinity (local at the pin, standard axioms; CI pending).

**Weakest unchecked step:** the two blind readings that define curves as zero sets in ℂⁿ (B, C) are not yet
connected to the frozen field; whether the frozen F is the scope document's F rests, for them, on the holder's
reading of the frozen definition, not on Lean. And all new closures are local only.

## What we did
1. **Annex LIV: replay builds that lose the runner** (`scripts/external/add_swap.sh`, `.github/workflows/external.yml`,
   `scripts/external/replay.sh`; fbc10c31). O-schanuel and O-fourexp have never finished a replay build: logs of
   49685731874 (eight lean processes OOM-killed, one at 14.3 GB), 49720307510 and 49735790674 (the watchdog paused
   three processes so the largest ran alone; swap filled to within 1.7 GB of the 12 GB total; "The runner has
   received a shutdown signal", exit 143). The root disk has 80-90 GB free in these jobs (49695099007 "disk before
   packing: 82G free"), so the fixed 8 GB swap file was the binding limit. Now: a swap file sized by free disk
   (20 GB, keeping 50 GB free), and the watchdog's heartbeat and kill lines name the module (the `.lean` argument)
   instead of `--json`, so the next failure names the module that is too large. Re-dispatched O-schanuel and
   O-fourexp (49797288389). Experiment for a later run: does either line now build; if not, which module.
   Cancelling the doomed runs (49720307510 first) was refused by the environment (auto mode, "Undermining
   Oversight"); not retried, not worked around. Blocker line updated.
2. **Round 9, row O175: curve periods** (`O/curveperiods/`). The only source text is OpenAI's index and scope
   document (no paper of family 382 states these results; checked by grep over the eight papers for irrationality
   exponent, subspace theorem, iterated integrals along paths). Brief and verbatim excerpts committed (5d2cb7f0),
   then three blind readers in one message (A Opus 7 min, B Sonnet 4 min, C Haiku 6 min), readings committed alone
   (no `opaque`/`axiom`). Reader A: curves as smooth ℚ̄-algebras with Kähler rank one (as the frozen file); B, C:
   zero sets in ℂⁿ with a Jacobian condition; all three: EReal irrationality exponent, two-sided ε-bounds for o(1),
   n ≥ 2 added to the subspace theorems (false for n = 1), Schmidt–Schlickewei and Evertse forms.
3. **Closures for reader A** (writer brief `closure/WRITER_BRIEF.md`; two Opus writers in parallel, 5 and 2.5 min;
   recompiled here with `#print axioms`: propext, Classical.choice, Quot.sound only): `ApproxA.lean` (`F_le`:
   reader A's F ≤ the frozen `curvePeriodField`, the word reversed because reader A integrates the first letter
   first and the frozen recursion last; `irr_closes_A`, with the two definitions of the exponent's index set proved
   equal for every μ; `poly_closes_A`; `sim_closes_A`) and `SubspaceA.lean` (`subint_closes_A`). The coverage gate
   at the pin: 3/15 and 1/15 (union 4/15). Manifest lines O-curveapprox, O-curvesub (OpenAI's
   `CurvePeriods.ApproximationAndSubspace`, never replayed before); run 49801887461 queued.
4. **Lead from 0827Z, SharpHigherABC**: the Lean docstring says "Sharp higher abc (Theorem B)". The abc paper's
   Theorem B is "Moving binary forms" (main.tex 188-197: binary forms of degree r ≥ 3 over fields of bounded degree);
   the Vojta paper's Theorem B is "Height on the geometric open" (bookmark at main.tex 403). Neither states higher
   abc for zero-sum (n+1)-tuples with an exceptional hypersurface; the only source is the scope sentence "Lean also
   proves … a higher-dimensional version outside an exceptional hypersurface". So the statement is presented as a
   Lean result (disclosed), and its label points to a different theorem. A reading brief for it has only that
   sentence, the table row and the n = 2 case (abc over number fields of bounded degree, which Theorem B's
   F = XY(X+Y) case gives). Not yet read blind.

5. **O175 chart lemma** (`O/curveperiods/closure/Chart.lean`, 169 lines; brief `closure/WRITER_BRIEF_CHART.md`; Opus
   writer, 4 min; recompiled here, standard axioms): for n polynomials f in n + 2 variables over any field, not
   involving y, the quotient by (f, y·minor − 1) is standard smooth of relative dimension one (a submersive
   presentation with Jacobian determinant minor², a unit), so `Algebra.Smooth` and `rankAtStalk Ω = 1` at every
   prime: step "Chart" of `PLAN_BC.md`, the frozen-side witness for any path that stays where one minor is nonzero.

6. **O175 single-chart lemma for reader B** (`O/curveperiods/closure/SingleChartB.lean`, 354 lines; brief
   `closure/WRITER_BRIEF_SINGLECHART.md`; Opus writer, 6 min; recompiled here, standard axioms): `period_mem_of_chart`:
   every period of reader B along a path on which one (n×n) Jacobian minor of n of the equations stays nonzero lies
   in the frozen `curvePeriodField` (coefficients lifted to ℚ̄, the chart of item 5 as A, the path clamped to [0,1],
   B's vector `deriv γ` = the coordinate derivatives off the finite break set). Left for F_B ≤ frozen F: paths that
   change chart (`PLAN_BC.md` steps 2-4: density of algebraic points in an overlap, and Chen concatenation with
   a detour δδ⁻¹). Reader C needs the same with its Chen order and list-of-equations encoding.

7. **O175 Chen lemmas** (`O/curveperiods/closure/Chen.lean`, 201 lines; briefs `WRITER_BRIEF_CHEN.md`,
   `WRITER_BRIEF_CHEN2.md`; two Opus writer rounds, 3 and 2 min; recompiled here, standard axioms): for the frozen
   recursion with a base point, `J_concat`/`J_concat_ii` (Chen's concatenation, letters continuous or interval
   integrable), `J_affine` (a sub-path reparametrized to [0,1] has the same iterated integrals), `J_reflect_zero`
   (a detour δδ⁻¹ contributes 0 to every nonempty word). Left for F_B ≤ frozen F: an algebraic point in each chart
   overlap with a path to it inside the overlap (algebraic points are dense in the ℂ-points of a curve over ℚ̄:
   needs "isolated solutions of a ℚ̄-system are algebraic"), and the assembly (compactness of [0,1] to cut the path
   into one-chart pieces, gluing detours, piecewise C¹ of the glued paths). Measure: 4 lemmas toward 10 claims.

## Defects of ours this run
- None found in the work. The doomed-shard and swap limits were found by reading logs, not by a new failure.

## Measure
Reading claims closed in Lean this run (frozen ⇒ reading, locally, gate-checked): 4 of 15 on a new row; toward
the other ten, the chart, single-chart and Chen lemmas (items 5-7), all standard axioms. Rows
opened: 1 (O175). Tool defects fixed: 1 (fixed swap on runners that need more than RAM + 12 GB), plus watchdog
diagnostics.
