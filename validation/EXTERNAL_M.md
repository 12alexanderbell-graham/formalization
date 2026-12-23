# Target M: Mochizuki's skeletal Lean code for IUT III "Theorem 3.11.5 ⟹ Corollary 3.12" (PROMPT instruction 11, queue after target O)

## Verdict (run 2026-12-23T0827Z, source check made ahead of the queue): **NOT DONE: the source is not released**

The target asks for Mochizuki's own skeletal Lean code for "3.11.5 ⟹ 3.12" from his April 2026 progress report, built,
its `sorry`/`axiom`/opaque definitions listed, and the step proved or refuted in Lean from the skeleton's hypotheses.
No such code is public as of 2026-12-23. Evidence (read only for this question; no review or commentary was read):

- Mochizuki, "On the Formalization of IUT: A Preliminary Progress Report" (RIMS web page, file
  `Formalization of IUT (2026-04).pdf`, the 2026-04 version, 14 pages; the most recent version found on his page). §4 is
  titled "Skeletal Lean code for '3.11.5 ⟹ 3.12'" but prints no code: it describes the code in prose and one diagram of
  species and mutations (four commuting triangles, arrows (dsc), (hull+det), (HDD), (SHE)) and says the code is "still in
  a somewhat skeletal/bare bones form" and needs more detail before it is suitable for release to the general public. No
  URL or repository. The same deck (aitpm.github.io/slides/Mochizuki.pdf) prints no code either.
- Project LANA, "Interim report on IUT theory", rev. 1.0.1 (github.com/katobungen/LANA_report_202607, commit 293bdd8,
  2026-07-20; the official ZEN announcement of 2026-07-17 links only this report): line 408: Topaz wrote the skeleton of
  the logic leading to the problematic point as Lean code; Mochizuki's side "prepared low-resolution Lean code for
  filling the problematic point", which "still contains many black boxes and is not a complete formal proof"; line 434:
  "we ultimately decided not to publish the Lean codes in this interim report". The report's repository holds only the
  LaTeX source and PDF (both branches listed: no `.lean` file, no lakefile).
- Third-party repositories that carry IUT Lean code (e.g. github.com/lana-agents/iut, whose README says its 3.12 strand
  is "a project-owner-specified variant" and must not be identified with Mochizuki's Corollary 3.12) are not Mochizuki's
  code and were not read further. Zenodo and blog analyses of the step that came up in searches were not opened.

## Blocker and what would unblock it

| link | cause | evidence | status |
|---|---|---|---|
| the skeleton itself | not released by its authors | report §4 (2026-04 version); LANA report line 434 | OPEN: outside the system. Re-check at each new version of Mochizuki's report or of the LANA report. |

What the system can do without the code is a different target: a skeleton written by this program from the report's
prose (the four triangles and the four arrows) would be our reading of the disputed step, not Mochizuki's, and a model in
which the conclusion fails would then be a statement about our reading. Whether to do that, or wait for the release, is
Alexander's decision; until he decides, nothing is built here. A formal check of a skeleton, if one is released, says
only whether the step follows from what the skeleton states, not whether IUT is right or wrong.
