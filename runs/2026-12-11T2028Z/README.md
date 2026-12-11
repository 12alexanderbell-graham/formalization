Now: run ended 21:30Z; nothing in progress (auditor).

# Run 2026-12-11T2028Z (auditor)

Role: auditor (48.4). LOCK and EXTERNAL_LOCK held by run 2026-12-11T1828Z throughout (heartbeats 20:16Z–21:16Z,
now-line: A5 paper 3 Theorem C). Work taken outside the holder's line: the target-O closure queue, **O100**
(Koebe's circle-domain conjecture and removable-boundary rigidity, `KoebeCircleDomains`, scope document 071), read
3/3 in run 2026-12-02T0828Z, closures never attempted since.

**THE RESULT:** part 3 (the system on major AI science it did not make), target O, O100. **All nine blind reading
claims of O100 follow in Lean from OpenAI's frozen statements**: readers A, B and C on paper 1's Theorem 1.1 (every
domain of the sphere is conformally equivalent to a circle domain) and on both sentences of paper 2's Theorem 1.1
(a circle domain with conformally removable boundary is conformally rigid). Cold build at OpenAI's pin (Lean 4.34.1,
Mathlib d13f23b): all nine closures depend only on `propext`, `Classical.choice`, `Quot.sound`; the replay's own
coverage gate (`scripts/external/coverage_check.lean`), run locally at the pin: **COVERAGE 9/9 reading claims
closed**. The proof replay of the frozen theorems PASSED on 2026-12-02 (46895945909, leanchecker 4/4), so O100 is a
DONE (statement level) candidate once the replay of the new manifest line confirms 9/9.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's Lean
statements of the two circle-domain theorems say at least what three independent blind readings of the papers say,
including the readers' weaker notion of "conformal equivalence" (A and B: a holomorphic bijection, with no assumption
on the derivative or the inverse). That gap was the one real link: it needed the classical fact that an injective
holomorphic function has nonzero derivative, which Mathlib does not have; it is now proved (`KoebeW1.lean`, 122
lines, Mathlib only) and reusable for any outside result stated with conformal maps.

**Weakest unchecked step:** the blind readings themselves (single readers per wording, judged only by agreement
between them); the readings drop "orientation-preserving" from removability (A, B), which makes their hypothesis
stronger, so the closures go through, and the frozen statement keeps it.

## What was done

Interface first (`O/koebe/`): shared definitions `KoebeIface.lean` (`HolAtF`: continuity plus differentiability in the
frozen charts; `DiskForm`: the three explicit round disks), stubs for four writers and the assembly `Koebe.lean` (the
nine claims, as `type_of%` closures of the frozen theorems), all compiled at the pin with stubs before the writers ran
(commit 8d99d795). Writers, in parallel:

| Writer | File | Content | Lines |
|---|---|---|---|
| W1 | `KoebeW1.lean` | injective holomorphic on an open set ⇒ `deriv f z ≠ 0` (analytic order `n ≥ 2` ⇒ `f − f z = ψⁿ` with `ψ` a local homeomorphism; two preimages of `w`, `ωw`) | 122 |
| W2 | `KoebeW2.lean` | frozen round disk (`GL₂(ℂ)` image of the unit disk) ↔ `DiskForm` via one real quadratic inequality with discriminant `‖ad − bc‖²`; each reader's disks; A's and C's explicit Möbius maps ↔ the action; circle domains | 379 |
| W3 | `KoebeW3.lean` | a bijection of open `U` onto open `V`, holomorphic in the frozen charts, is a frozen `IsConformalEquivalence` (chart changes, local injectivity, W1, open mapping, inverse via `HasDerivAt.of_local_left_inverse`) | 321 |
| W4 | `KoebeW4.lean` | readers' charts equal the frozen ones pointwise; A's and B's holomorphy, C's conformality ↔ frozen `IsConformalAt`/`HolAtF` (B and C state no continuity: derived) | 332 |

Checks (this run): escape scan of every file (no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`,
`opaque`, macros); cold rebuild in a fresh directory with `PIN=… compile_closure.sh` (all modules, axioms above);
`#closure_coverage` 9/9; `check_manifest.py` on the manifest with the proposed line: OK.

Environment: no local build of OpenAI's project (sparse clone of `openai/math` at 3344da59: challenge, docs); pin
environment `scripts/external/pin_env.sh` (cached Mathlib). The machine has 2 cores and 7 GB: four writers shared one
prebuilt module directory read-only (`kcheck.sh`, 25–95 s per file) instead of each rebuilding Mathlib imports.

## Proposed record updates for the lock holder

1. Manifest: replace the `O-koebe` line by the one in `MANIFEST_LINES.txt` (proof-only → readings + closures), then
   `check_manifest.py` and dispatch `external.yml` for O-koebe. Expect COVERAGE 9/9.
2. `validation/EXTERNAL_O.md`, row O100: "run 2026-12-11T2028Z (auditor): **every reading closed, 9/9** (paper 1
   Thm 1.1 and both sentences of paper 2 Thm 1.1, readers A, B, C) from the frozen `koebe_circle_domain` and
   `removability_implies_rigidity` (`runs/2026-12-11T2028Z/O/koebe/Koebe.lean`; bridges W1–W4; standard axioms at
   the pin; local coverage gate 9/9); readers A and B's conformal equivalence (holomorphic bijection) closed through
   the new `deriv_ne_zero_of_injOn` (not in Mathlib). Proof replay PASSED (46895945909, leanchecker 4/4). DONE
   (statement level) once the new O-koebe replay shows COVERAGE 9/9."
3. PROMPT working note (annex LIV): "**A reader's 'conformal' as 'holomorphic bijection' is closed, not a gap**
   (run 2026-12-11T2028Z, O100): `runs/2026-12-11T2028Z/O/koebe/KoebeW1.lean` (`KoebeClosure.deriv_ne_zero_of_injOn`,
   injective holomorphic ⇒ nonzero derivative, Mathlib only) and `KoebeW3.lean` (holomorphic bijection of open sets
   of `OnePoint ℂ` ⇒ conformal with conformal inverse, any charts by `z ↦ z⁻¹`) are reusable for every outside
   statement on the Riemann sphere. On a 2-core machine, give parallel writers one prebuilt read-only module directory
   and a one-file check script (`/home/claude/ext/kcheck.sh` pattern) instead of `compile_closure.sh` per writer."
