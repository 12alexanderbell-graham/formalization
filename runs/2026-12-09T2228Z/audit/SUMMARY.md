# Sampled hostile re-audit of target-O DONE verdicts: result (run 2026-12-09T2228Z)

Brief `../BRIEF.md` and sample `../sample.txt` committed first (be006c95). Six families drawn by seed from the 45 DONE
rows with one `sources/` folder; one fresh Opus auditor each, reading the full manuscript(s), scope document,
frozen challenges, readings, closures and row; no Lean compiled by auditors. Every candidate checked by the
orchestrator against the files.

| family | auditor's candidates | checked | score |
|---|---|---|---|
| O98 Kahn–Kalai | M1 normalization remark (factor ≤ 2) not listed | the remark is not a numbered claim; reader C marked it unformalized | CLEAN |
| O142 Vlasov–Maxwell | M1 coverage.py counts a bridge-conditional closure as closed; M2 local uniqueness closable from OpenAI's `classical_unique_before` after an extension step; M3 non-vacuity only by the zero datum | M1 **confirmed** (a defect of our gate: negative control, fixed this run); the row itself states reader C open | CLEAN (verdict), tool defect confirmed |
| O114 random k-SAT | M1 a fourth paper of CONTENTS 235 (linear variance for k = 3) not in the row | disclosed by scope 235 and recorded by the index check | CLEAN |
| O108 Ryser | M1 refutation of Miličević's conjecture after the excerpt; R1 coverage.py's predicate filter mislabels `ReaderB.PartiteHypergraph.Intersecting` | M1 follows from closed readings; R1 checked: coverage.py lists the predicate `ReaderB.PartiteHypergraph.Intersecting` among the 7 uncovered Prop definitions (a non-claim counted as an open claim: the conservative direction, cannot make a false DONE); the row's "7 conjecture definitions" is off by one | CLEAN |
| O136 harmonic dimension | three row wording nits | wording only | CLEAN |
| O85 sharp threshold | C1 the manuscript's Theorem 1.2 (variance ≤ 2^17/(log n)^2 · influence, any vertex-invariant Boolean f) is uncovered and recorded nowhere | **confirmed**: `introduction.tex:70-78`; the excerpt stops at line 31; `SharpThreshold.json` has one result; scope 186 silent. OpenAI's library proves it (`OAI.Problem313.variance_influence_bound`, `Main.lean:24`) | unrecorded headline (verdict on Theorem 1.1 stands) |

**Measure: confirmed false DONE 0 of 6; unrecorded headline claims 1 of 6 (O85); defects of our own gates found 1
(coverage).** Upper 95% bound on the false-DONE rate from 0/6 alone: about 39% (rule of three: 3/6 = 50%; exact
Clopper–Pearson 1 − 0.05^(1/6) = 39.3%) — six families bound little; the sweep below covers more.

Follow-ups done the same run:
- **Excerpt sweep** (`scripts/external/excerpt_gap.py`, `../excerpt_gap/gaps.txt`): over all 45 DONE families with
  sources, 79 theorem/corollary environments of the introductions, 5 outside the readers' excerpts; 4 disclosed by
  scope documents (O106 two Tachikawa corollaries, O152 `cor:sbm`, O156 the spherical stability theorem), 1
  undisclosed (O85 `thm:variance`). So the O85 gap is the only one of its kind among these 45.
- **O85 Theorem 1.2** read blind 3/3 and closed for every reader from the library theorem (`../O/variance/`).
- **Coverage gate** made statement level (`scripts/external/coverage_check.lean`, `../coverage/`).
