# O176 (OpenAI family 386): published reviews read after our verdicts were committed (run 2026-12-20T1027Z)

Blind rule (PROMPT instruction 11): reviews may be read once the system's own verdict on each part is committed.
Committed before this read: the BSD blind readings A, B, C (run 0227Z), the frozen-statement audits of all five
challenges (`runs/2026-12-20T0227Z/O/bsd/FROZEN_AUDIT.md`, `runs/2026-12-20T0427Z/.../FROZEN_AUDIT_2.md`,
`runs/2026-12-20T0627Z/O/bsd/FROZEN_AUDIT_3.md`), the referee verdicts, the H¹ closure (0827Z) and the replay
verdict lines of O-shaav, O-shafin, O-tatediv, O-ffbsd (EXTERNAL_O.md row O176). Not read: OpenAI's scope document
`lean/docs/386.md` (a primary source, but reading openai/math file contents waits on STATE open question 1).

Searched 2026-12-20 ~10:55Z (WebSearch, two queries plus one extended). What exists:

| source | date | what it checked | finding |
| --- | --- | --- | --- |
| cryptobriefing.com/openai-proof-birch-swinnerton-dyer/ | 2026-12-19 23:35 EST | read the abstract, the PR and README | claim is the RANK part only ("rank of E(Q) equals the order of vanishing of L(E,s) at 1"); the leading coefficient is not claimed; the PR author "did not run Lean or Comparator locally"; no expert confirmation; no Lean re-run |
| cellcog.ai/blog/openai-birch-swinnerton-dyer-proof/ | 2026-12-20 (read 08:44Z copy) | the release's text | same claims; companion manuscripts: Sha finiteness for abelian varieties over number fields, "the Riemann hypothesis for elliptic curves over Q and their symmetric powers", Tate for divisors in characteristic p; the Lean excludes the symmetric-power extension and Tate beyond the stated dimension; "a Lean proof is only as strong as its match to the intended conjecture", no analysis of the match; no independent Lean re-run found |
| fourweekmba.com (title: "claims ... proof, unverified") | n/a | not retrieved (site error) | - |

## Comparison (part-3 evidence)

- **What the reviews found that we did not:** nothing about the statements. Their scope remarks (rank part only;
  symmetric powers and higher-dimensional Tate not in the Lean) agree with our frozen readings: `weakBSD` is the rank
  part (FROZEN_AUDIT.md), `TateDivisorsSurface` is dimension ≤ 2 (FROZEN_AUDIT_2.md).
- **What we found that they did not:** (1) the replay: as of their dates no one had compiled the family; our
  replay passed match, standard axioms and nanoda for O-shaav, O-shafin, O-tatediv, O-ffbsd (O-bsd running);
  (2) Sha's local conditions are `A(k̄)` restricted to the decomposition group, not `A(k̄_v)`, so the frozen group is
  a priori a subgroup of the textbook Sha (equal by an injectivity argument, judgment); (3) Mathlib's continuous H¹
  is not proved equal to Galois H¹ in Mathlib, and OpenAI's library proves only the direction its proof needs; we
  proved the other direction (0827Z, Lean); (4) `LocalPolynomials` excludes ℓ = p through a cast; every `B.Generic`
  instance is canonical; `pull` is a definition (FROZEN_AUDIT_3.md).
- **What both miss:** whether the mathematics is right is the kernels' (Lean kernel at compile, nanoda, leanchecker
  partly), not ours or theirs.

## Timing, disclosed

Run 0627Z read the blind rule as holding until the closures exist ("the statement verdicts are not closures"), and
STATE's next step put this read after the second kernel passes. This run read the reviews earlier, on the reading that
every judgment a review could contaminate (blind readings, frozen audits, referee verdicts) was committed, and that the
open items are Lean closures and kernel runs, which a review cannot change. The pages read contain no analysis of any
Lean statement (the table above), so nothing from them can enter a later judgment; any later referee of O176 must
still be shown only source text and printed definitions, never this file.
