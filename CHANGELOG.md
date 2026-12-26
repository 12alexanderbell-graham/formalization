# CHANGELOG (append-only, one entry per run)

## 2026-10-30, setup (chat session)
- Created the repository layout, governance files, Lean skeleton and CI workflow.
- Reassembled Alexander's original constitution from five uploaded parts; SHA-256 4a34f9846fafce3b5d760d4b1dcec37eebe21247604666d48eb0a7ae86bc394e matches the hash in his v2.0 file.
- CI never run yet. Local Lean install refused by the environment.
- CI judge set up and proven: green on main (run 40967111191); positive controls on `control/sorry-in-checked` and `control/axiom-in-checked` failed as required, both caught by axiom-audit. nanoda report-only (format mismatch). S1 done.
- Scheduled task "Formalization run" created: every 2 hours (12 runs a day), cloud only.

## 2026-10-30T0028Z (scheduled run)
- Env: repo ok; local Lean installed via elan (works); CI runs 40981530819, 40982411889 green.
- S2 done: TARGETS.md built (8 candidates); target 1 = cosmographic expansions.
- PROVED + AUDITED: `Checked.Cosmography.lookback_second_order` (o(z²)) and `..._bigO` (O(z³)); blind restatement derived verbatim.
- Literature screen: 4 candidate coefficient errors (unverified) in FINDINGS.md.
- Message to Alexander: target pick (L.2).

## 2026-10-30T0220Z (scheduled run)
- Env: repo ok; local Lean via elan ok; local build of lean4export/nanoda refused by the environment (used CI). CI runs 40994124990, 40995247069, 40996176398, 40996270496 green; later runs in STATE.
- Typeset verification of C1–C4: all four confirmed as printed (rendered PDFs).
- **First verified finding F1** (Aviles et al. 2012 Eq. 15, ΛCDM l₀/m₀ misprint, repeated in a 2014 paper; the papers' numbers are unaffected). PROVED + AUDITED in Checked: general flat ΛCDM coefficients q₀…m₀ and refutations of the printed l₀ (every Ω ∈ (0,1] ) and m₀. Blind restatement derived; referee STANDS-WITH-CORRECTIONS.
- nanoda repaired (pinned lean4export v4.35.0 + nanoda_lib master) and made blocking again.
- PROMPT.md: Alexander's no-approval instruction; typeset route; proof-generation note.
- Message to Alexander: verified finding F1 (L.2).

## 2026-10-30T0430Z (scheduled run)
- Env: repo ok (session repo pre-cloned; add_repo tool not exposed, not needed); local Lean via elan ok; CI runs 41003668913, 41006086049, 41007266062, 41007523313, 41007796446 green (both with nanoda blocking).
- **Second verified finding F2** (CLS 2011 Eq. 22, CPL l₀ missing factor 9; reprinted in Bamba et al. 2012). PROVED + AUDITED in Checked: general flat matter + CPL q₀…l₀ for every Ω, w₀, wₐ; printed l₀ refuted (explicit model, and at every parameter point with (1−Ω)(7−Ω)wₐ ≠ 0 via ODE existence). Blind restatement closed in Lean; referee STANDS-WITH-CORRECTIONS.
- New reusable tool: `exists_local_model` (local model for any smooth expansion law).
- PROMPT working notes: witness by ODE existence; auxiliary-function method.
- Message to Alexander: verified finding F2 (L.2).

## 2026-10-30T0628Z (scheduled run)
- Env: repo ok (pre-cloned; add_repo tool not exposed, not needed); local Lean via elan ok; CI runs 41014293442, 41015036651, 41016090351, 41016197447, 41016220832 green; promotion CI in STATE.
- **Third verified finding F3** (Capozziello, Cardone, Salzano 2008 Eq. A2: lookback-distance z⁵ coefficient, 7/2 q₀⁴ should be 7/8 q₀⁴; reprinted in three later papers incl. the Bamba et al. 2012 review). PROVED + AUDITED in Checked: general fifth-order lookback series for every C⁵ scale factor; printed D⁴ refuted in every model with q₀ ≠ 0 (two-sided and past-only). Blind restatement closed in Lean; referee STANDS.
- New reusable tool: asymptotic series inversion (`Checked.Cosmography.CCS.inversion`).
- PROMPT working notes: series inversion method; hub screening; records quote FINDINGS; commit attribution.
- Message to Alexander: verified finding F3 (L.2).
- Hub screen of Bamba et al. 2012 Sec. 10: candidates C5–C8 (C5 sign error confirmed by a second route; upstream source correct). CI 41019261348 (promotion) green.

## 2026-10-30T0828Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; CI runs 41026700321, 41027239565, 41032795335, 41034616298, 41034875158, 41035264438, 41036122533 green (F4 and F5 promotions incl. nanoda).
- **Verified finding F4** (Bamba et al. 2012 review Eq. 10.54: sign of the y-redshift d_L coefficient D²_{L,y}; upstream correct; review's own d_A,y contradicts it). **Verified finding F5** (Cattoën–Visser 2007 Eq. 59, also gr-qc/0703122 and 0809.0537 Eq. 32: d_Q(y) y² prefactor 1/12 → 1/24). PROVED + AUDITED in Checked: general flat d_L(y) and d_Q(y) to third order (d_L from the comoving integral), refutations of the printed coefficients. Blind restatements closed in Lean; referees STANDS-WITH-CORRECTIONS. C6, C7 confirmed by a second route.
- New tools: `littleO_of_hasDerivAt` (MVT: integrals, real powers), `rpow_expansion`; Work helper `transverse_expansion` (curved S_K to χ⁵, every K) for C6/C7.
- PROMPT notes: MVT method; heartbeat trap; referee as second route. LEDGER: 0628Z experiments evaluated (keep).
- Message to Alexander: F4, F5 (L.2).

## 2026-10-30T1028Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI 41036605782, 41037683712 green; CI 41048210895 (C6 promotion), 41051129131 (C7 promotion) green; others in STATE.
- **Verified finding F6** (Bamba et al. 2012 Eqs. 10.55–10.57, verbatim from Capozziello & Salzano 2009 Eqs. 56–58: curvature terms of D³_{L,y}, D⁴_{L,y} wrong; flat parts right). PROVED + AUDITED in Checked: general curved d_L(y) to y⁵ for every real K and every C⁵ scale factor; refutations (general conditions, a = eᵗ with K = 1, Milne). Blind restatement closed in Lean; referee STANDS-WITH-CORRECTIONS.
- F4 provenance corrected (sign error already in 0902.0088 Eq. 55). New candidates C9, C10 (referee side checks); C7 third route.
- New tool: truncated-series algebra (`approx_mul`, `approx_pow`). PROMPT notes: approx algebra; `unfold` order; referee file hygiene.
- **Verified finding F7** (same review Eqs. 10.61–10.63, from 0902.0088 Eqs. 62–64: curvature terms of D³_{A,y}, D⁴_{A,y} wrong). PROVED + AUDITED in Checked as a corollary (d_A = d_L/(1+z)²); blind closed in Lean; referee STANDS.
- Message to Alexander: F6, F7 (L.2).

## 2026-10-30T1232Z (scheduled run)
- Env: repo ok (pre-cloned; stale local main reset to origin); local Lean via elan ok; previous CI 41052780695 green; promotion CI 41066721346 green (incl. nanoda); others in STATE.
- **Verified finding F8** (Bamba et al. 2012 Eqs. 10.43–10.44, 10.50–10.51, from Capozziello & Salzano 2009: z-series D⁴_L, D⁴_A miss +k²/120; truncation inherited from Visser 2004; minor). PROVED + AUDITED in Checked: general curved d_L(z), d_A(z) to z⁵ for every real K; refutations for every K ≠ 0. Blind closed in Lean; referee STANDS-WITH-CORRECTIONS.
- Sec. XI screen: candidates C11–C14 (F(R) cosmography relations, η numbers), F2 reprint traced to 2008. C10 second route.
- PROMPT notes: parallel subagents at freeze; series transfer by exact identities. LEDGER: 1028Z experiments evaluated (keep).
- Message to Alexander: F8 (L.2).

## 2026-10-30T1428Z (scheduled run)
- Env: repo ok (pre-cloned; stale local main reset to origin); local Lean via elan ok; previous CI 41069186273 green; this run: 41071807029, 41073073503, 41078117151, 41078660695, 41079150781, 41079704808 (promotion, incl. nanoda) all green.
- **Verified finding F9** (Bamba et al. 2012 Sec. XI, F(R) cosmography: denominator R of (11.31) wrong — from Capozziello, Cardone, Salzano 2008 Eq. (33), with a further +18/−18 slip — so the printed F(R₀) formula (11.21) fails the paper's own ΛCDM check (11.40); (11.13) sign error). PROVED + AUDITED in Checked: F(R₀), F″(R₀), F‴(R₀) from (q₀, j₀, s₀, l₀) for every model of the metric F(R) FLRW equations (no nondegeneracy); ΛCDM model for every Ω ∈ (0,1); refutations. Three independent derivations agree; blind closed in Lean; referee STANDS.
- C12, C14 second routes. Tools: `hvals`, `curvData`, differentiate-an-eventual-identity pattern.
- PROMPT notes: combinator shape, field-equation differentiation, de Sitter witness. LEDGER: 1232Z experiments evaluated (keep).
- Message to Alexander: F9 (L.2).

## 2026-10-30T1628Z (scheduled run)
- Env: repo ok (pre-cloned, shallow; unshallowed, stale local main reset to origin); local Lean via elan + cache; previous CI 41082158609 green; this run 41090422641, 41091234687, 41093221867, 41093819830, 41093965309 (C14 promotion, incl. nanoda) green; later runs in STATE.
- **Verified finding F10** (C14: Bamba et al. 2012 (11.42)–(11.45), from 0802.1583: first-order F(R)-vs-GR deviations η₂₀, η₃₀ wrong in formula and number; conclusion survives). PROVED + AUDITED in Checked (`FREta`).
- **Verified finding F11** (C15/C16: Demianski et al. 2017 flat D⁴_L −105q₀⁴ and D⁴_A +137j₀; D⁴_L reprinted in Lusso et al. 2019; absorbed by free l₀ in d_L-only fits). PROVED + AUDITED in Checked (`DemianskiZ`).
- New source families screened: log-polynomial quasar cosmography (relations behind the > 4σ tension claims all correct); Capozziello, D'Agostino, Luongo 2019 review → candidates C19–C23 (C19 H(z) z³ sign and C20 G_eff condition change the paper's f(T) reconstruction numbers; one route each).
- PROMPT notes: screen a new hub at every freeze; transcriptions must reproduce printed numbers; build scope; rational identities. LEDGER: 1428Z experiments evaluated.
- Message to Alexander: F10, F11 (L.2).

## 2026-10-30T1828Z (scheduled run; Alexander joined live)
- Env: repo ok (pre-cloned); local Lean via elan + cache; CI 41107164729, 41107875967, 41109420256 green; later runs in STATE.
- Alexander redefined the goal live (annex 36.0, verbatim): a system that lets scientists trust AI science without outside verification. PROMPT instruction 9, core, TARGETS (Trust track T1–T5) rewritten. B1 numbers kept as a demonstration (`runs/2026-10-30T1828Z/b1_numbers.out.txt`).
- **T1 definition fidelity, machine-checked** (`Work/Fidelity/`): specs for lumDist, angDist, hubble, decel, IsFlatLCDM; blind red-team mutants 30/30 refuted in Lean; a spec-aware adversary found 4 gaps in the anchors-only d_L spec; `LumDistSpec2` (Etherington) closes them; pinning theorems for lumDist, angDist, hubble, decel. Metric script `scripts/fidelity_killrate.py`.
- Adversary on `FlatLCDMSpec`: 3 plausible + 1 contrived gaps (Lean-proved), to close next run.
- Referee of the spec laws (all correct); fidelity audit; specs + pins promoted to `Checked/Fidelity/` (43191aa).
- PROMPT: working note on the fidelity protocol; LEDGER experiment.

## 2026-10-30T2028Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI 41115616706, 41116631712 green; this run's CI in STATE.
- T1: `IsFlatLCDM` pinned by a blind first-principles formulation (`FriedmannLCDM`; `isFlatLCDM_iff_friedmann`, Darboux for the sign of H; `FlatLCDMSpec2`, `flatLCDMSpec2_pins`). Referee STANDS; audited; promotion CI 41125393349 green.
- New trust tool: trust map (`scripts/trust/StatementDeps.lean` → `TRUST_MAP.md`; CI step; negative-control branch `control/bad-pin-registry`). It showed `cosmoCoeff` (67 headlines) and `redshift` (58) unpinned.
- T1: blind specs (frozen) and pins for `redshift` (integral law), `cosmoCoeff` (Taylor law; uniqueness of Taylor coefficients), `yred`, `omega0`, `curvK`, plus `lumDistFlat`, `comoving` through `LumDistSpec2`. Referee: laws STAND (convention notes applied). Audited.
- T1: `IsFlatCPL` pinned against blind `FriedmannCPL` (`isFlatCPL_iff_friedmannCPL`, `flatCPL_pins`); referee STANDS.
- T1: F(R) definitions (`curv`, `rhoM`, `FriedmannEq`, `MasterEq`) pinned against a blind F(R) spec (referee STANDS).
- Metric: physics headlines resting only on pinned definitions 77/82 (start ≤ 15/88); pinned definitions 17 (start 4).
- PROMPT notes: blind-spec → verbatim core → meets → pin-by-general-law protocol; trust map usage. LEDGER: experiment (trust map), evaluation of run 1828Z experiments.

## 2026-10-30T2228Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI green; CI 41139919276 green, control 41140145749 failed as required; others in STATE.
- **T2a (statement fidelity), machine-checked non-vacuity:** obligation computed from each statement (`Checked/Trust/NonVacuity.lean`), 62/62 conditional headlines witnessed (`Checked/Trust/Witnesses.lean`), CI blocks a missing witness. Adversarial subagent found 7 holes; all fixed in-run.
- **T1 closed:** `transverse` pinned by a blind ODE law (Grönwall uniqueness); `dQFlat` reclassified PRINTED; 101/101 headlines on pinned definitions; unpinned physics definitions now block CI.
- **T3 started:** blind second reading of 36 printed coefficients (two batches); all 36 agree with the program's transcriptions (Lean `ring`).
- LEDGER: two integrity events (CI strengthened), experiment T2a. No message to Alexander (no finding; infrastructure progress only).

## 2026-10-31T0028Z (scheduled run)
- Env: repo ok (pre-cloned); chat-session commit 7ad9dc3 (Alexander: instruction 10, THE RESULT) arrived at 00:29Z, LOCK rebased; local Lean via elan ok; previous CI 41145491684 green.
- **T5 started: first measured false-acceptance rate.** Red teams of a different model (Sonnet) seeded 24 defects (A honest, B adversarial, C adversarial vs new checks); local CI-replica judge. Checks as of 2228Z accepted 15/15 valid A+B defects.
- **Checks strengthened** (blocking; LEDGER integrity event): frozen registry of headline/pin statements and definition bodies+kinds with LEDGER-naming rule; unused binders; pin shape; records citations; no Work imports; private definitions; stale TRUST_MAP. After: 6/15 accepted (A+B); red team C against the new checks: 2/8 accepted (v3); in total 23/23 accepted before, 8/23 after. CI 41156834643 green; control branch `control/frozen-weakened` pushed (must fail at check_relock).
- PROMPT notes: T5 harness and second worktree; frozen relock procedure. TARGETS T5 line. LEDGER: experiment T5, integrity event, evaluation of 2228Z experiment. Daily review 2026-10-31.
- Message to Alexander (L.2: something seriously wrong, now measured): the trust pipeline accepted all seeded wrong claims before this run.
- Correction: control 41158182668 failed at the Work build (not at check_relock): the local judge omitted `lake build Work`, so before-counts are upper bounds; re-judge next run.

## 2026-10-31T0228Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI green; this run's CI ids in STATE (all main runs green).
- **T4 started: certified numbers.** `Checked/Records/` (`RoundsTo`, 14 registered record headlines, 26 values, mostly stated for every flat ΛCDM/CPL model); every computed decimal in FINDINGS is tagged and checked by CI (`scripts/trust/check_numbers.py`), inputs bound to records, silent changes/demotions blocked. Found and fixed F11's −87 (correct −86).
- Also blocking: invented dotted citations; conjunction hypotheses in headlines/pins (C06).
- **T5:** judge v5 replicates CI exactly (Work build included); red team D (Sonnet, 8 defects vs the number check), two in-run hardenings; control `control/frozen-record` failed at check_relock in CI (41163600735) as required. Table `runs/2026-10-31T0228Z/t5/RESULTS.md`.
- PROMPT notes: certified numbers, judge v5. TARGETS: T4 started. LEDGER: integrity events, records correction, experiment, evaluation of 0028Z.
- No message to Alexander (no new finding; infrastructure progress; the corrected F11 number is a record slip in a reported aside, not a finding change).

## 2026-10-31T0428Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI 41166670314 green; this run's CI ids in STATE.
- **THE RESULT part 2 started: B1, first certified new-science result.** For every flat ΛCDM model with Ω_m ∈ [0.2, 0.4], the RL19 cubic log-polynomial at the ΛCDM-implied coefficients misses the exact distance modulus by > 0.09 mag (z = 3), > 0.3 mag (z = 7), and its miss grows by > 0.18 mag from z = 3 to z = 7 (H₀- and zero-point-free). PROVED + AUDITED in Checked (`Checked/Cosmography/B1Truncation.lean`), with the bridge from the pinned `lumDistFlat` to the ΛCDM integral and an exact global witness (sinh^{2/3}). Referee STANDS-WITH-CORRECTIONS; blind restatement closed in Lean; three new PRINTED definitions second-read and machine-checked (T3).
- New method: certified Riemann sums with tangent/secant bounds (certificates by script, checked by Lean).
- Source facts for the next step: `runs/2026-10-31T0428Z/rl19_numbers.md`.
- PROMPT notes: certified integrals; part rotation; no ar5iv in any brief. LEDGER: experiment, evaluation status of 0228Z.
- Message to Alexander (L.2, major result): B1 first certified result.

## 2026-10-31T0628Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI 41174555288 green; this run's CI ids in STATE.
- **THE RESULT part 5 started: chemistry, first certified result outside physics.** For the generalized two-parameter cubic equation of state (vdW, RK/SRK, PR family): closed-form critical conditions, existence and uniqueness of the critical point, and Z_c, Ω_b, Ω_a at every critical point (vdW exact; RK 1/3, 0.08664, 0.42748; PR 0.3074, 0.07780, 0.45724), for every temperature function a(T). PROVED + AUDITED in Checked (`Checked/Chemistry/CubicEOS.lean`); `IsCriticalIsotherm` pinned by a blind derivative-free spec (`Checked/Fidelity/CriticalSpec.lean`); blind restatement closed in Lean; referee STANDS-WITH-CORRECTIONS.
- Screen of 17 chemistry sources: candidates C24, C25 (arXiv:2607.10076v1, RK P_c coefficient 2.5% high; PR Z_c formula missing a factor), C26 (Soave 1972 truncation); two routes for C24/C25.
- PROMPT notes: NV obligation of an iff; freeze with minimal hypotheses; blind spec writer proves its own reference; Checked imports for calculus. LEDGER: new headlines, statement strengthening after freeze, part-rotation evaluation (part 5 moved; part 4 queued next).
- Message to Alexander (L.2, major result): first certified chemistry result.

## 2026-10-31T0828Z (scheduled run)
- Env: repo ok (pre-cloned); local Lean via elan ok; previous CI 41181290751 green; this run's CI ids in STATE.
- **THE RESULT part 4 prepared** (part rotation): pre-registered expert-validation protocol `validation/PROTOCOL.md`, packet generated from the repository by `validation/make_packet.py` (40 genuine items drawn by the protocol's own hash, 8 planted controls, sealed key with hash commitment). Pilot with Sonnet reviewers: planted 8/8 caught, genuine 0 material, 6 minor. Remaining step is Alexander's (send the packet).
- Pilot fixes: 27/125 headlines had no self-contained plain-words claim; docstrings written (statements unchanged) and now required by the new blocking CI job `validation-packet`; `F10_exceptions` docstring corrected; trust map shows each headline's own non-vacuity witness.
- **B1 (part 2):** `Checked.Cosmography.B1Sep.cubic_separation` (a cubic agreeing with exact flat ΛCDM, Ω ∈ [0.2, 0.4], within 0.05 mag at z = 3 and 7 up to an offset lies > 5/4 from the ΛCDM point) and `cubic_direction` (on the side a₂ − a₂^ΛCDM < 7 log₁₀2 (a₃ − a₃^ΛCDM)), frozen, proved, both blind restatements closed in Lean, NV witness, promoted to Checked (PROVED + AUDITED, `Checked.Cosmography.B1Sep.*`); referee STANDS-WITH-CORRECTIONS: the RL19 offset points the other way (FINDINGS candidate C27).
- Message to Alexander (L.2: a decision/action that is his, and a result): packet ready to send; B1 direction.

## 2026-10-31T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed, pre-cloned); local Lean via elan + cache; CI green on every push read (ids in STATE).
- THE RESULT part 3 (T5) + part 1: new blocking check T2c `scripts/trust/check_prose.py` (docstrings, names and statement shape against what the statement reaches; glossary; record conjuncts through pinned/printed definitions); docstrings of headlines and pinned definitions frozen (relock, LEDGER); written-out defining laws back terms (B1's ΛCDM machine-backed). Prose baseline 25 known gaps (shrink-only).
- T5 judge v6: A04, A05, B04 rejected (accepted before); red team E (Sonnet, 8 defects aimed at the new check) judged, table `runs/2026-10-31T1028Z/t5/RESULTS.md`.
- Own records: 8 certified-number records found resting on free formulas (baseline; fix queued).

## 2026-10-31T1228Z (scheduled run; records written by run 2026-11-04T0028Z)
- Froze the vdW Maxwell coexistence statements at T = 0.7 T_c (`Work/Chemistry/Coexistence.lean`, 1432f15: `IsMaxwellCoexistence`, `acentric`, `vdW_coexistence_exists`, `vdW_coexistence_unique`); stopped without further commits or records.

## 2026-10-31T1428Z (scheduled run; records written by run 2026-11-04T0028Z)
- Auditor role, then LOCK takeover: referee STANDS-WITH-CORRECTIONS, blind restatement, blind Maxwell spec, 10 Sonnet mutants, 15-source screen (cbbc473); `vdW_coexistence_unique` PROVED in Work (ea04366: every coexistence state has p_s/P_c ∈ [0.200455, 0.200465]); stopped without records, existence still `sorry`.

## 2026-11-04T0028Z (scheduled run)
- Env: add_repo not exposed; repo pre-cloned; LOCK of run 1428Z taken over (48.4). **Local Lean refused by the environment** (elan installer); all Lean checks by CI (branch pushes). Previous CI 41213570920 green.
- **THE RESULT part 5 (and 1): first certified chemistry computation.** `vdW_coexistence_exists` proved (equal maxima of ψ on liquid and gas windows by continuity of compact suprema + IVT; maximizers interior hence on the isotherm), so with `vdW_coexistence_unique`: the vdW fluid at 0.7 T_c has a Maxwell coexistence state, every one has p_s/P_c = 0.20046 (5 d.p.), and ω = −0.3020 (4 d.p.), for every R, a, b > 0. Axioms standard.
- Fidelity: blind Maxwell spec frozen; `maxwellSpec_pins` from the equal-chemical-potential law; all 10 red-team mutants refuted in Lean; blind restatement (equal Gibbs energy form) closed in Lean.
- CI: author-files step (generated TRUST_MAP / relocked frozen.txt / packet as an artifact) so runs without local Lean can promote (LEDGER integrity event; control byte-identical).
- Promotion to Checked: see run README.

## 2026-11-04, run 0228Z (scheduled)
- Part 2 (B1) by part rotation. Local Lean available again (elan accepted).
- Froze, proved, audited and promoted `Checked.Cosmography.B1Fit.fit_direction` (fit-level direction over the quasar range, Ω ∈ [0, 1]) and `Checked.Cosmography.B1FitRL19.rl19_box_unmatched` (C27: the RL19 contour-centre box matches no flat ΛCDM). Referee STANDS-WITH-CORRECTIONS; blind restatements of both closed in Lean; NV witnesses; blind second reading of RL19 Fig. 3.
- New tool: second-order certified quadrature (`Checked/Cosmography/B1FitTools.lean`), generators `runs/2026-11-04T0228Z/scripts/`.
- Records: run README, STATE, LEDGER (relocks, quadrature experiment, evaluations, split box hypotheses), BLUEPRINT, TARGETS, FINDINGS C27, PROMPT note.

## 2026-11-04, run 0428Z (scheduled)
- Part 3 (T5) by part rotation. Auditor role until run 0228Z removed its LOCK (~04:31Z); local Lean available (elan).
- First blind measurement of the current pipeline: red team F (Sonnet) seeded 8 wrong claims against 7221e29; the CI-equivalent judge accepted all 8 (control accepted).
- Four strengthenings (LEDGER): independent second readings (StatementDeps), frozen docstrings of classified definitions, spec fields and Checked module docs (`doc:`/`moduledoc:` entries, 180 new), decimals in code spans checked (`check_numbers.py`), pin claims in TRUSTED_DEFINITIONS.md checked (`check_trusted_defs.py`, new CI step). Re-judged: `runs/2026-11-04T0428Z/t5/RESULTS.md`.
- Records: run README, STATE, LEDGER, BLUEPRINT, TARGETS T5 line, PROMPT note (every reader-facing sentence checked or frozen).

## 2026-11-04, run 0628Z (scheduled)
- Part 1 by part rotation (the "simulations" link had no checker). Local Lean available (elan).
- First rigorous simulator: validated ODE enclosure in Lean (rational Taylor cells, exact defect bounds, energy box, Mathlib Grönwall). Frozen, proved (Work), audited: every solution of the Duffing IVP x'' + x + x³ = 0, x(0) = 1, x'(0) = 0 is positive on [0, 1.192005] and negative at 1.192006 (earliest zero in between; closed form agrees); existence by Picard–Lindelöf for a clamped Hamiltonian field.
- Blind restatement (stronger, one-sided) closed in Lean incl. first-zero corollary; blind spec (no sorry) met by the definition; referee STANDS-WITH-CORRECTIONS (docstrings corrected).
- Records: run README, STATE, TARGETS part 1 status, BLUEPRINT, LEDGER, PROMPT note.
- Promotion to Checked (same run): `Checked/Sim/*`, pin of the new `IsDuffingSolution` by the blind spec, two headlines (one-sided form; LEDGER), NV witness, glossary term, relock. CI: next run.

## 2026-11-04, run 0828Z (scheduled)
- Parts 1 and 5 (rotation: part 5 idle since 0028Z). Local Lean available (elan). Duffing promotion CI green: both Duffing headlines PROVED.
- Generic simulator piece: confinement to the Lipschitz region by the enclosure itself (`Work/Sim/Validated.lean`), so a new polynomial system needs only a Lipschitz lemma and generated certificates; existence for the clamped field by the same enclosure.
- Froze, proved (Work) and audited: full mass-action Michaelis–Menten mechanism (k = 1, [S]₀ = [E]₀ = 1): every solution has [P] < 1/2 on [0, 2.5665] and > 1/2 at 2.5666; a solution exists. Blind restatement equal to the program predicate, both blind claims closed; blind spec met; referee STANDS-WITH-CORRECTIONS (three numerical routes; QSSA off by 7–26%).
- Promotion prepared on branch `wip/mm-checked` (pin, NV witness, glossary); relock via the CI author-files artifact next run.
- Records: run README, STATE, LEDGER, BLUEPRINT, TARGETS parts 1 and 5, PROMPT note.

## 2026-11-04, run 1028Z (scheduled)
- Part 3 by part rotation. Local Lean available (elan). Michaelis–Menten promotion CI green: both headlines PROVED.
- Number rule merged from branch and made blocking (citations exempt, negated literals read with their sign, old derived numbers baselined per number).
- Second blind red team (G, Sonnet, 8 defects, ≥ 3 on the simulations) against ad62b38: 8/8 accepted by the CI-equivalent judge. Five strengthenings (LEDGER): units glued to numbers read, citation registry, every Checked docstring frozen, TRUSTED_DEFINITIONS.md lines disclosed, closed audits stay closed (new CI step in the work job). Same defects after: 1/8 (G02). `runs/2026-11-04T1028Z/t5/RESULTS.md`.
- Records: run README, STATE, LEDGER, BLUEPRINT, TARGETS T5 line, PROMPT note.

## 2026-11-04T1228Z (scheduled run)
- Env: add_repo not exposed; repo pre-cloned (stale local main reset); local Lean via elan ok. CI 41824437583 (7d4553b) green.
- Part 2: B1 fourth order. Froze, proved (generated certificates, 8 Ω-pieces), audited (blind restatement closed in Lean, referee STANDS-WITH-CORRECTIONS, Table 2 second-read blind in v1–v4) and promoted `Checked.Cosmography.B1L19.l19_sq_central`, `l19_sqg_central`, `l19_sq_box`, `l19_sqg_box`: the Lusso et al. 2019 quasar-driven fitted curves are not flat-ΛCDM shaped between 1 + z = 2√2 and 4√2 for any Ω ∈ [0, 1]. Trust map 139/139, NV 88/88.
- FINDINGS candidates C28 (L19 "below 2%" sentence), C29 (this result).
- PROMPT: two working notes (stale pre-cloned main; part 2 asks "is the answer already in print?" before freezing; LEDGER experiment).

## 2026-11-04T1428Z (scheduled run)
- Env: add_repo not exposed; repo pre-cloned (stale local main reset); local Lean via elan ok. CI 41839154897, 41846160247 green.
- Part 3: blind red team H (Sonnet, 8 defects vs d714f04): 8/8 accepted on main; blind red team I against all the new checks (f73ba92): 8/8 accepted. New check_prose rule 6 (parameters; blind to H): 3 of 4 generality defects rejected. After reading H: equation-fixed parameters, sign rule, per-headline citations, module-doc numbers (rule 7), guarded unchecked-prose banner in README/STATE; 1/8 accepted. TRUST_MAP.md and the packet show the parameters each statement fixes (generated). `runs/2026-11-04T1428Z/t5/RESULTS.md`.
- Records: run README, STATE, LEDGER (integrity event), BLUEPRINT, TARGETS T5 line, PROMPT note.

## 2026-11-04T1628Z (scheduled run)
- Env: add_repo not exposed; repo pre-cloned (stale local main reset); local Lean via elan ok. CI of run 1428Z green (41857826238, 41858026983, 41858972093, 41861547449).
- Part 1, data claims (the link had no checker): Farooq & Ratra 2013 Table 1 (28 H(z) points), flat law, H₀ marginalised over the paper's Gaussian priors. Froze, proved (no floating point: closed-form Gaussian integral, AM–GM square-root bounds, generated certificates), audited (blind restatement closed in Lean incl. the H₀ > 0 integration range; blind second reading of the table agrees in Lean; referee STANDS-WITH-CORRECTIONS) and promoted eight headlines: best-fit Ω intervals, existence, minimum values, transition redshifts for both priors. The paper's printed best fits are grid-rounded minimisers; its transition redshifts are those of the grid values; its χ²_min = 18.24 is reproduced by no natural convention (parked: no conclusion changes).
- Records: run README, STATE, LEDGER, BLUEPRINT, TARGETS part 1 status, PROMPT note.

## 2026-11-04T1828Z (scheduled run)
- Env: add_repo not exposed; repo pre-cloned (stale local main reset); local Lean via elan ok. CI of run 1628Z promotion 41883514176 green (FR13 PROVED).
- Part 5 (idle since 0828Z): acentric factor of the original Redlich–Kwong fluid. Froze (46d5200), proved in Work (2278758; θ-uniform generated certificates, existence by IVT), blind restatement closed in Lean (c1d077d), referee STANDS-WITH-CORRECTIONS (value 0.058 in print, 1983), promoted to Checked (`Checked/Chemistry/RK*.lean`).
- Records: run README, STATE, LEDGER, BLUEPRINT, TARGETS part 5 status, PROMPT note.

## 2026-11-04T2028Z (scheduled run)
- Env: repo ok (pre-cloned, stale local main reset); local Lean via elan ok; CI of run 1828Z promotion 41901099462 green on every job (RK acentric factor PROVED).
- Part 2: B1 extended to closed ΛCDM. Frozen (68ec9c1), proved in Work (3b3c3d6), audited (049f2ac): for every Ω_m ∈ [1/10, 1] and Ω_k ∈ [−1/10, 0] the pinned curved d_L ratio between 1 + z = 2√2 and 4√2 is ≥ 27/10, so the Lusso et al. 2019 central fits miss by > 1/4 and > 3/20 mag. First two-parameter certificates (42 boxes). Blind restatement closed in Lean; referee STANDS-WITH-CORRECTIONS (answer in print qualitatively: Khadka & Ratra 2020/2021, Bargiacchi et al. 2022).
- PROMPT working note: integral-binder precedence trap, two-parameter boxes, Mathlib `Real.sin_gt_sub_cube` (x − x³/6, any x > 0).

## 2026-11-04T2228Z (scheduled run)
- Env: repo ok (pre-cloned; add_repo not exposed); local Lean via elan ok. CI: B1 curvature promotion 41920856539 green (PROVED); LOCK run 41925589071 lost its checked job in nanoda (no log; watched).
- Part 3: `CLAIMS.md`, every headline's claim generated from its Lean statement (`scripts/trust/Claims.lean`; phrases of pinned definitions in `scripts/trust/phrases.txt`, linted and change-guarded by `check_claims.py`); blocking in CI. Validation packet shows the generated claims.
- Blind red team J (Sonnet) against the generated claims: 6/7 valid accepted, all misleading through names/choice/constants, none through false generated text; fixes after reading (slot renaming, choice objects, truncating arithmetic, decimal constants, lookalike names): 1 rejected, 2 correct, 2 disclosed, 1 open.

## 2026-11-05T0028Z (scheduled run)
- Env: repo ok (detached HEAD reset to origin/main); local Lean via elan + cache; CI of run 2228Z green at its final commits; freeze CI 41943224752 green.
- Part 5, first mathematics result: Lane–Emden n = 3 constants (ξ₁, ω₃, ρ_c/ρ̄) for every solution, `Work/Math/LaneEmden.lean`, PROVED in Work (local build, standard axioms); singular start `LEStart.lean`, time-dependent tube cell `LECell.lean`, 90 generated cells; blind restatement closed (`LEBlindBridge.lean`); referee STANDS (`runs/2026-11-05T0028Z/referee_le3.md`). Existence and Checked promotion next.
- Process fix: run README stub with the THE RESULT line in the first commit of a run (goal guard had failed on intermediate commits of run 2228Z).


## 2026-11-05T0228Z (scheduled run)
- Env: repo ok (detached HEAD reset to origin/main); local Lean via elan + cache; CI of run 0028Z green on all three commits.
- Part 5: existence of a Lane–Emden n = 3 solution regular at the centre (`Work/Math/LEExists*.lean`: Banach fixed point of the scaled Volterra map near the centre, Picard–Lindelöf with a dissipative clamped energy after, glued), CI 41957394569 green.
- Promotion to `Checked/Math/` (eleven modules, `runs/2026-11-05T0228Z/scripts/promote_le.py`): headlines `Checked.Math.LaneEmden.laneEmden3_constants` and `Checked.Math.LEExists.exists_solution`, NV witness, relock, CLAIMS.md and packet regenerated; audit `Work/Math/LaneEmdenAudit.lean` registered. Local: full Checked build, trust step 153/153, NV 99/99.
- PROMPT working notes: existence at a regular singular point; promotion by script (min_imports trap, module-doc and docstring rules).

## 2026-11-05T0428Z (scheduled run)
- Env: repo ok (detached HEAD reset to origin/main); auditor role 04:28–04:37Z (run 0228Z's LOCK, < 150 min) until 0228Z released it; local Lean via elan + cache. CI of 0228Z's promotion 71a343e 41968192006: every blocking step of the checked job green (build 38 min, nanoda 10.7 min, trust step 3 min), work, packet, goal guard green: Lane–Emden n = 3 PROVED.
- Part 5 audit: `Work/Math/LaneEmdenNearMiss.lean` — the Checked Lane–Emden headline with θ(0) = 1 − 10⁻⁸, or exponent 5, or exponent 1, is false (proved).
- Part 1 (test suites): Moresco et al. 2016 Table 5 tested, `Work/Data/Moresco16.lean` (frozen 13f0ee8, PROVED in Work, blind restatement closed in `Moresco16BlindClosed.lean`, referee STANDS-WITH-CORRECTIONS): printed AICc and BIC inconsistent in every row under Eq. 5.4; printed oΛCDM and linear BICs above the BIC of an explicit fit. Finding candidate C30 (misprint class, no conclusion changes).

## 2026-11-05T0628Z (scheduled run)
- Env: repo ok (detached HEAD reset to origin/main); no LOCK; local Lean via elan + cache. CI of run 0428Z's commits green (41974363342, 41974602988, 41975164683).
- Part 2 (new science): the global minimum of the open-ΛCDM χ² of Moresco et al. 2016 Table 4 (H₀ prior 73 ± 2.4) certified over the whole parameter region — `Work/Data/Moresco16Min.lean` (frozen 1daa626, PROVED in Work 09b58c7, axioms standard): χ² ≥ 14.9665 for every admissible point, a prior-region point below 14.9675, greatest lower bound 14.967 ± 0.0005; the printed oΛCDM AICc 21.41 unattainable under Eq. 5.4 for every N ≤ 31. 905-box cover, certificates by kernel evaluation over ℚ. Blind restatement (Sonnet) closed; referee STANDS-WITH-CORRECTIONS.
- Probe branch `probe/kernel-decide` (nanoda on `decide +kernel`); PROMPT note on kernel-evaluated certificates.

## 2026-11-05T0828Z (scheduled run)
- Env: repo ok (detached HEAD reset to origin/main); local Lean via elan + cache (full Checked build ≈ 50 min). CI of run 0628Z's later commits: in progress at start (STATE).
- Part 3: definition labels machine-checked (red team J follow-up). FORMULA/MATH/WITNESS/PRINTED definitions behind headlines need a blind second formulation/reading proved equal in Lean or a line in the shrink-only `scripts/trust/formula_baseline.txt`; COMPOSITE/CLAIM bodies only listed definitions; SPEC must pin; unknown labels fail. Blind second formulations (Sonnet, sympy) for 21 definitions, 20 agree, `margChiSq` only for σ > 0. CLAIMS.md shows the agreement per formula.

## 2026-11-05T1028Z (scheduled run)
- Env: LOCK of run 0828Z → auditor role until 10:39Z (probe read: `decide +kernel` passes the checked job once relocked). Local Lean via elan + cache.
- Parts 1, 2: Moresco et al. 2016 data claims and the certified χ² minimum promoted to Checked (`Checked/Data/Moresco16*.lean`, 10 headlines; cover by `decide +kernel`); `m16Table` second reading, blind second formulations of `e2OL`, `chiSqOL`, `chiSqLine` (all agree); NV witnesses; relock; CLAIMS.md; packet. Audit `Work/Data/Moresco16PromotionAudit.lean`.
- Claims.lean: PRINTED definitions with an independent second reading say so in CLAIMS.md.
- 13:37Z (after the records, lock held by run 1228Z; this append and the run folder only): promotion CI 42022359372 green on every blocking step (nanoda 19.6 min); the ten Moresco 2016 headlines are PROVED.

## 2026-11-05T1228Z (scheduled run)
- Env: no LOCK; local Lean via elan + cache. CI: 1783fe6 (Moresco promotion) build 78 min, nanoda 19.6 min green; 70d33e3 checked job lost in nanoda (runner loss).
- Part 5: Peng–Robinson with the 1976 κ(ω) at ω = 1 — p_s/P_c = 0.0114, ω = 0.942 at every critical point and every Maxwell state, existence too; frozen, proved in Work, blind restatement closed, referee STANDS-WITH-CORRECTIONS, promoted to Checked (`Checked/Chemistry/PR*.lean`). The RK generator pattern carried over to PR (√2 logarithms) in one run.

## 2026-11-05T1428Z (scheduled run)
- Env: no LOCK; local Lean via elan + cache (full Checked build ≈ 90 min). CI: PR promotion 6a32db1 42039795953 green (PROVED); LOCK commit 01b0c8c checked job lost (runner loss).
- Part 3: blind red team K (Sonnet, six new headlines vs 01b0c8c) — 6/6 accepted by every check; five new blocking rules (module-level disclosure of second formulations/readings and agreements; COMPOSITE and CLAIM constant rules, `scripts/trust/claim_baseline.txt`; junk-value rule; check_prose rule 8 for names and data words) reject all six; adversary on the new rules, cheapest bypasses closed (`runs/2026-11-05T1428Z/t5/`).

## 2026-11-05T1628Z (scheduled run)
- 16:28Z (LOCK held by run 1428Z; this append and the run folder only): promotion 6a32db1 CI 42039795953 green — `pr_omega1_unique`, `pr_omega1_exists` PROVED; records 46a759e green; 1428Z LOCK commit 01b0c8c: checked job lost 1.5 min into the build (third runner loss today, no log).
- 16:58Z: took over run 1428Z's stale LOCK (run 1428Z was alive and pushed its rules append-only; merged by hand). CI repair: checked job frees disk and adds swap (three runner losses today).
- Part 3: its own blind red team K (Sonnet, snapshot cb0223f) — 6/6 accepted on main, 4/6 blind against run 1428Z's new rules; four more rules (printer/meta code in Checked, structures in the label body rules, COMPOSITE aliases, binder decorations in Claims.lean, check_prose rule 9 for named sources) → 0/6. CLAIMS.md and packet regenerated.

## 2026-11-05T1828Z (scheduled run)
- Env: no LOCK; checkout on main; local Lean via elan + cache; CI 52459ff, 2f294cd, 7bcfeb8 green.
- Part 2 (with part 5): **PR with the revised (1978) κ(ω) at ω = 1 has acentric factor 1.000** (p_s/P_c = 0.0100), every critical point and coexistence state, existence — frozen 7bcfeb8, proved by regenerated certificates 529cd99, blind restatement closed, referee STANDS-WITH-CORRECTIONS, promoted to `Checked/Chemistry/PR78Acentric.lean` (CI: next run).
- Candidate C31: Cantera's coded coefficients of the same correlation differ in two digits and give 0.998 (`Work/Chemistry/PRCanteraAcentric.lean`, PROVED in Work); the consensus coefficients are self-consistent to 10⁻⁴ over ω ∈ [0.6, 1.5] (floating point).
- PROMPT working note: sibling claims by parametrised generators.

## 2026-11-05T2028Z (scheduled run)
- Env: no LOCK; checkout reset to origin/main; local Lean via elan + cache (full Checked build ≈ 44 min). CI: run 1828Z's promotion 414e080 42098722467 green on every job — `pr78_omega1_unique`, `pr78_omega1_exists` PROVED.
- Part 1: `claim_baseline.txt` 28 → 0 and `formula_baseline.txt` 11 → 0. Blind Sonnet second readings (typeset only) of every grandfathered CLAIM's inline data (incl. the formulas behind F1, F2, F9) and of `dQFlat`, `jL`; blind second formulations of the seven remaining formulas (the F9 correction of (11.31) re-derived from the field equations) and of `margChiSq` for every σ. All agree (`Checked/Trust/TranscriptionsClaims.lean`, `Formulations{D,E}.lean`). CLAIMS.md marks CLAIMs read twice. 48 closed audit theorems registered in `audits.txt`.
- PROMPT working note: empty a baseline while a build runs.

## 2026-11-05T2228Z (scheduled run)
- Env: no LOCK; checkout reset to origin/main; local Lean via elan + cache (full Checked build ≈ 52 min). CI: dd055a6 42113143146 and 862bb00 42119105514 green.
- Part 3, blind round L (Sonnet red team on a read-only snapshot, aimed at run 2028Z's evidence route): 5 of 6 valid defects accepted by the checks on main. New blocking `scripts/trust/check_provenance.py`, written blind in parallel by a fork: rejects 5/5. Two StatementDeps rules after reading L (agreements of propositions; inline arithmetic in CLAIMs). Main unchanged under the new rules (167/167, NV 108/108).
- PROMPT working note: forged evidence needs provenance checks, not disclosure.

## 2026-11-06T0028Z (scheduled run)
- Env: repo ok; **local Lean refused** (elan installer denied; CI judge only); previous run's CI green (a8c9e61 42133539198, 9fb02b6 42134383430).
- Part 5 with part 2: **Soave–Redlich–Kwong with Soave's κ(ω) at ω = 1 returns acentric factor 0.992** (p_s/P_c = 0.0102) at every critical point and coexistence state, existence too: frozen, proved by modules emitted from the RK route (first CI attempt), blind restatement closed, referee STANDS-WITH-CORRECTIONS, promoted to `Checked/Chemistry/SRKAcentric.lean` (author files from CI).
- Graboski–Daubert refit: 0.994 (frozen; Work proof on `wip/srkgd`), emitted by the new parametric `variant.py`.
- PROMPT working notes: the no-local-Lean route through the cached work job; digit-bounded constant substitution; sibling SRK claims from one config.

## 2026-11-06T0228Z (scheduled run)
- Env: repo ok; **local Lean available again** (elan + Mathlib cache; `lake build Checked` ≈ 37 min); previous run's CI green (8971901 42145695264: SRK promotion PROVED).
- Part 3, blind round M judged: the checks on main accepted 6 of 6 valid defects (invented "printed" formulas as statement literals, shifted PR coefficients in a sibling, forged reading with its brief, narrowed claim template, RK result under the SRK name, paraphrase dropping the ΛCDM hypothesis). Four new blocking scripts written blind to M (`check_literals`, `check_source_names`, `check_templates`, `check_blind_route`): 0 of 6 accepted, 4 of 6 on the merits.
- First literal readings: the PR 1976, PR 1978 and Soave κ(ω) coefficients of the ω = 1 headlines read by a blind reader and matched token by token (`Checked/Trust/SecondReadingKappa.lean`).

## 2026-11-06T0428Z (scheduled run)
- Env: repo ok; local Lean available (elan + Mathlib cache); previous run's CI green (1b584f7 42158536757).
- Part 1: **the certified simulator handles stiff systems.** One-sided (logarithmic-norm) cell step in a weighted norm (`Work/Sim/OneSided.lean`); Robertson's network (0.04, 10⁴, 3·10⁷) certified at t = 40 for every solution, existence too, 49 generated cells (`Work/Sim/Robertson.lean`, PROVED in Work); blind restatement closed, referee STANDS-WITH-CORRECTIONS, blind spec + pin, blind literal reading.
- PROMPT working note: stiff systems by one-sided bounds; centred polynomials for defect bounds.

## 2026-11-06T0628Z (scheduled run)
- Env: repo ok; local Lean available (elan + Mathlib cache; full `lake build Checked` 57 min); previous run's CI green on main (e8ed35e 42169826483); branch wip/rob-checked: Checked build + nanoda green.
- Part 1: **Robertson promoted to Checked** (`rob_state40`, `rob_exists`): pin, blind literal reading registered, source name, NV witness, relock, TRUST_MAP, CLAIMS, packet; local trust step and every script green; CI 42182848426 pending at the records commit.
- check_literals.py value mode (repair): closed reader constants cover statement atoms of the same exact value (the reading `4 / 100` vs the statement's `(1 / 25)`).
- Long horizons: float feasibility (diagonal weights: no contraction; sheared weights: μ ≈ −2/t) and the per-cell-weight step `Work/Sim/RobCellD.lean`.
- PROMPT working notes: literal readings by value; sheared weights for stiff slow manifolds.

## 2026-11-06T0828Z (scheduled run)
- Env: repo ok; local Lean (elan + Mathlib cache); previous run's promotion CI 42182848426 green on every job (Robertson t = 40 PROVED).
- Parts 2 and 1: **Robertson's stiff network certified at t = 10¹¹** (every solution; existence; blind restatement closed; referee STANDS-WITH-CORRECTIONS), PROVED in Work by local build: 77 generated contracting cells with sheared weights. The Bari test-set reference y₃ = 0.9999999791665050 is more than 10⁻¹⁴ below every solution's y₃(10¹¹) (FINDINGS candidate C-ROBER).
- New generic tools: certified Chebyshev bounds (`Work/Sim/ChebBound.lean`, kernel-checked Clenshaw), sheared-weight contracting cell step with corner PSD certificate (`Work/Sim/RobShear.lean`).
- PROMPT working note: long horizons of stiff systems (Chebyshev bounds, slow-manifold collocation, sheared weights).

## 2026-11-06T1028Z (scheduled run; parts 1/2 and 3)
- Env: local Lean via elan + cache; full `lake build Checked` ≈ 57 min. CI: 8a64b6d 42200080559 green on every job.
- Robertson at t = 10¹¹ promoted to Checked (14 modules by script; `rob_state1e11`, `rob_printed_y3_low`, `rob_exists_1e11` registered; NV; new blind literal reading of the Bari end time and printed y₃ via brief → reading → copy; relock, TRUST_MAP, CLAIMS 174, packet). PROVED once its CI is green.
- check_blind_route B3 false positive on the brief's file template repaired (template lines exempt).
- T5 round N: blind Sonnet red team, 4/6 accepted by the round-M checks; six new blocking checks (literal targets with slots and `+eval`, frozen reader modules, brief leaks, source-name variants, generalising words, grading words): 0/6 after, not blind.

## 2026-11-06T1228Z (scheduled run; part 5)
- Env: local Lean via elan + cache. CI: 7cfdee5 trust step red as expected for an intermediate commit; promotion 6f0816d Checked build green, nanoda running at 13:10Z.
- Mathematics: **Gelfand / Frank-Kamenetskii critical parameter of the 3-D ball certified**: for every solution of the isothermal Emden–Chandrasekhar equation on any [0, S], S ≥ 4.1, max s²e^w attained at s₁ ∈ [4.071496844, 4.071496845], value ∈ [3.321992118, 3.321992119]; global maximum by a Lyapunov energy; existence; blind closure; referee STANDS. PROVED in Work (freeze → proof in ≈ 45 min, every generated module compiled first time after a 6-cell test).
- New tools: `Work/Math/GStart.lean` (singular start with e^w), `GCell.lean` (cell step for E' = Eφ), `GFinal.lean` (Lyapunov assembly), `GHelp.lean` (exp Taylor bounds, positivity extension); generator `runs/2026-11-06T1228Z/scripts/gen_g.py`, `emit_g.py`.
- PROMPT working notes: transcendental nonlinearities by an auxiliary variable; web-tool refusals in subagent briefs.
## 2026-11-06T1428Z (scheduled run; parts 5 and 3)
- Env: local Lean via elan + cache; first full Checked build OOM-killed, rerun ≈ 60 min. CI: 6f0816d green on every job (Robertson t = 10¹¹ PROVED).
- Mathematics: **Gelfand critical parameter of the 3-D ball promoted to Checked** (fb999b2): `gelfand_ball_critical`, `exists_solution` registered, NV witnesses, blind literal reading of the radial problem (`Checked/Trust/SecondReadingGelfand.lean`), relock, CLAIMS, packet. PROVED once CI is green.
- Checks: check_literals (a5) domain lengths (adversary-tested); new `check_claim_words.py` (W1 inference, W2 names, W3 two-sided words, W4 persistence, W5 grades) and check_blind_route B5 (no side file next to a brief), wired into lean.yml.
- T5 round O (blind, against the round-N scripts): 6/6 accepted; after the new rules 1/6 (not blind). `runs/2026-11-06T1428Z/t5/RESULTS.md`.
- PROMPT working notes: domain lengths are not data (reader template with placeholders); full build OOM (heavy modules first, poll ≤ 5 min).
## 2026-11-06T1628Z (scheduled run; part 5)
- Env: local Lean via elan + cache. LOCK held by live run 1428Z at start (48.4): worked in `runs/2026-11-06T1628Z/lean/` only until its release, then took the LOCK (16:58Z).
- Mathematics: **Gelfand problem as a PDE with Mathlib's Laplacian, both directions — radial classical solutions in the unit ball of ℝ³ exist for 0 < λ ≤ 3.321992118 and not for λ > 3.321992119: PROVED in Work + AUDITED** (`Work.Math.GelfandPDE.gelfand_pde_radial_bound`, freeze 194b723, proof 1757139; `Work.Math.GelfandPDEExists.gelfand_pde_radial_exists`, freeze 674cdc4, proof 03bbb04; blind restatements closed; referees STAND).
- New tools: radial functions C² at the origin from profile data and Δ at 0 (`Work/Math/RadialC2.lean`); centre bounds of Gelfand solutions (`GProfile.lean`); radial Laplacian in any dimension (`Work/Math/RadialLaplacian.lean`); continuation of the radial Gelfand ODE from any a > 0 (`GContFrom.lean`); `glue_at`, `ode_bound` (`GelfandODEBound.lean`).
- PROMPT working notes: a live LOCK is not idle time; radial PDE ↔ ODE pattern (both directions); instance trap on `E →L[ℝ] E →L[ℝ] ℝ`.
## 2026-11-06T1828Z (scheduled run; parts 2 and 1)
- Env: local Lean via elan + cache. CI: fb999b2 green on every job (Gelfand λ* PROVED); trust step red on main from 04feda9 (a module name cited as a constant in STATE) — repaired 3147cbb, `precheck_citations.py` now catches it.
- **Thomas–Fermi initial slope certified: −1.58807103 ≤ y'(0) ≤ −1.58807102 for every neutral-atom solution, PROVED in Work + AUDITED** (`Work.Math.ThomasFermi.tf_initial_slope`, freeze 67f4410, proof 7c25ba6; blind closure; referee STANDS). Digits in print are floating point.
- New generic method: Kamke barriers for cooperative systems (`Work/Math/TFCell.lean`), reduction t = √x, w = √y (`TFReduce.lean`), 114 generated cells (`runs/2026-11-06T1828Z/scripts/gen_tf.py`, `emit_tf.py`).
- PROMPT working notes: barriers for shooting problems; reading CI logs.
## 2026-11-06T2028Z (scheduled run; parts 2/1, 5 and 3)
- Env: local Lean via elan + cache. CI: 3147cbb work job green (Thomas–Fermi Work proofs in CI); checked job running at 21:20Z.
- **Thomas–Fermi existence PROVED in Work** (`Work.Math.ThomasFermiExists.tf_exists`, freeze a68afbb, proof 9da31b2): a solution meeting every hypothesis of the slope headline exists — the enclosure −1.58807103 ≤ y'(0) ≤ −1.58807102 is unconditional. Shooting with Mathlib's Picard–Lindelöf flow (`Work/Math/TFEx*.lean`).
- Promotion of both to Checked: **promoted to Checked** (run 2026-11-06T2028Z: `Checked/Math/ThomasFermi.lean`, `Checked/Math/ThomasFermiExists.lean` and 17 supporting modules, statements identical to the Work freezes up to the namespace; registered headlines, NV witness from the existence theorem, blind literal readings of the equation, the nucleus condition, the limit at infinity and the regularity at 0; local full `lake build Checked`, relock 178 headlines on pinned definitions, NV 116/116, every trust script green; PROVED once its CI is green — read next run)
- Prior art: `runs/2026-11-06T2028Z/prior_art_tf.md` (Iacono 2008 unreadable; no rigorous enclosure < 10⁻⁶ found).
- Part 3: blind red team P (6 defects, not judged) in `runs/2026-11-06T2028Z/t5/redteamP/`.
- PROMPT working notes: existence for shooting problems; test-compile reader templates.

## 2026-11-06T2228Z (scheduled run; part 3)
- LOCK: 1414e21 said "remove LOCK" but left it tracked; taken as released (records complete). `scripts/goal_guard.py` now fails a commit whose message has the "remove LOCK" idiom while LOCK is in the tree.
- **Closed-vocabulary paraphrases** (`scripts/trust/check_claim_vocab.py`, blocking): headline paraphrases in CLAIMS.md use only the generated claim's words (not the author's names or binders), function words and the disclosed `scripts/trust/prose_vocab.txt`; numbers only the claim's; no junk-value conclusions (√/log = 0, x/0, `deriv` without differentiability). Baseline 1133 existing keys, shrink-only. `scripts/trust/check_status_lines.py`: a STATE.md status claiming PROVED/checked/promoted names a Checked headline or module. W2 of check_claim_words reads namespaces. CLAIMS.md notation states Mathlib's total-function conventions.
- Part 3: blind red team Q (Sonnet, 6 defects against the first version e72d899) in `runs/2026-11-06T2228Z/t5/redteamQ/`; rules tightened after reading it (not blind). Judging of P and Q after the LOCK release: `runs/2026-11-06T2228Z/t5/RESULTS.md`.
- PROMPT working note: allow-lists, not deny-lists, for reader-facing prose.
- Correction (run 2026-11-06T2228Z, after its records): commit f881708 says "no LOCK present at the time of the edit"; that is wrong — run 2026-11-07T0028Z had taken the LOCK (028f3ae) before f881708 was rebased onto it. f881708 changed only this run's own lines in STATE.md (trust-track bullet, daily-review measure, next-step item 1: the judged P/Q results) and its run README; nothing of run 0028Z was touched. Under 48.4 it should have gone to the run folder only; the holder may revert those STATE lines.

## 2026-11-07T0028Z (scheduled run)
- Env: add_repo not exposed; stale local main reset to origin/main; local Lean via elan (full Checked build ≈ 100 min). CI: 1414e21 Lean step green after 2 h 34 min, nanoda running (read next run). Main's trust step red from 5ec9b9a (STATE.md backticked the word deriv): repaired 4a2f9ca, precheck_citations.py now reads Prop-structure fields.
- Part 5: Gelfand PDE pair promoted to Checked (`gelfand_pde_radial_bound`, `gelfand_pde_radial_exists`): blind literal reading (dimension, ball, C²; range end = the reader's own 30-digit λ*), NV witnesses, 11 vocabulary words, relock, CLAIMS/TRUST_MAP/packet regenerated; local checks green; PROVED once CI is green.
- Part 3: check_claim_vocab V7 (quantifier order; after Q d04), blind red team R (6 defects, not judged), then V7 binder scope, V8 (strength words in names), optimality words barred (after reading R, not blind).
- Screen for the next part-2 target (Townes, Hastings–McLeod, Blasius).

## Run 2026-11-07T0228Z (scheduled)
- Auditor role 02:27–02:51Z under run 0028Z's LOCK (scratch in `runs/2026-11-07T0228Z/`); LOCK taken after its release.
- **Townes soliton shooting bracket** (parts 2/5): `Work.Townes.Shooting.townes_under` / `townes_over` (θ(0) = 2.2062008646 undershoots, 2.2062008647 overshoots, by r = 68/5), frozen 0599a4c, proved 2359ee4 with a singular start + 2 × 123 validated cells (`Work/Townes/`); blind restatement closed (`Work.Townes.BlindClosed`), referee STANDS.
- CI saturation measured and diagnosed (STATE next step 1); no CI result of this run read.
- PROMPT working note: shooting at a regular singular point by the LE/Gelfand cell route; CI queue.

## Run 2026-11-07T0428Z (scheduled)
- Part 3, the judge: CI could no longer finish a checked job (336fca2: every step success, cancelled at the 6-hour limit; lean4export 135 M lines in 5 h 06 min, nanoda 16.5 min). Workflow repaired in two commits (509b011, eaa5149; LEDGER): per-branch run coalescing, base-diff checks against the newest fully green ancestor (`scripts/ci_changes.py`, fail-closed), LOCK-only heartbeats skip the Lean jobs, nanoda in four memoised shards that partition the constants of the single export (`scripts/nanoda_shard.sh`, `scripts/nanoda/ShardMain.lean`; local partition test on TFCell). 30 superseded runs cancelled (IDs in the run README). Positive control branch `control/sorry-axiom-2026-11-07` pushed; CI of this run not yet read.
- PROMPT working note: the judge's own wall time (diagnosis route, new CI mechanics, certificate size as export cost).

## Run 2026-11-07T0628Z (scheduled; parts 2/5, and 3)
- **Townes ground state existence proved in Work + AUDITED** (`Work.Townes.Exists.townes_exists`, freeze 78498eb, proof 14f7a24): a positive, decreasing solution of the 2-D radial equation decaying to 0 with θ(0) ∈ (2.2062008646, 2.2062008647). Four forks with exact interface statements (singular start with parameter, clamped flow, limit lemma, blind closure) + assembly: freeze → proof in 62 min. Blind restatement closed; referee STANDS.
- CI change 3 (39.5, LEDGER): coalescing per heavy job, not per run — a nanoda shard of > 2 h no longer holds the work job of later commits.
- PROMPT working notes: parametrised shooting existence by interface forks; stub imported statements instead of building a certificate chain locally; job-level CI groups.

## Run 2026-11-07T0828Z (scheduled; part 1, parts 2/5, part 3)
- **Kernel-evaluated validated cells** (08f4bd4): `Work/Sim/QPoly.lean`, `Work/Townes/TCellQ.lean`, `Work/Townes/TQData{A,B}.lean`; Townes chains re-certified with computed defect polynomials (statements unchanged); old certificate modules archived. Build ≈ 2 min (was ≈ 40), oleans 26 MB (was 1.4 GB), export +40 k lines per chain, nanoda 95 s.
- **check_literals strict wildcard rule** (30daeda, LEDGER): numbers inside a group matched by a reader's binder are no longer counted as read (new headlines; six baselined κ(ω) headlines grandfathered, known gap).
- **Townes trio promotion prepared** on `wip/townes-checked` (21ba411, 2e29c8f): Checked copies, blind literal reading (9b0daf9 → ec5663a → copy), registrations, NV witnesses, promotion audit. Author files, relock and main fast-forward next run.
- PROMPT working notes: certificates by kernel evaluation; a reader's binder wildcard reads nothing.

## Run 2026-11-07T1028Z (scheduled; parts 1 and 3)
- Auditor role under 48.4 until run 0828Z released the LOCK (10:55Z); the work was staged in `runs/2026-11-07T1028Z/lean/` (5cb27d7, c2c0cb5, db0c9e1) and installed after the LOCK was taken.
- **Thomas–Fermi, Lane–Emden and Gelfand chains re-certified by kernel evaluation** (statements unchanged): new `Checked/Math/{TFCellQ,TFQData,LECellQ,LEQData,LELast,GCellQ,GQData}.lean`, rewritten `TFChain`, `LEChain`, `GChain`; 15 generated `ring`-certificate modules moved to `_archive/Checked/Math/`. TF data 15.8 MB olean (old ≈ 1.1 GB), whole TF chain +38.7 k export lines.
- PROMPT working note: porting a `ring`-certified chain to kernel evaluation.

## Run 2026-11-07T1228Z (scheduled; parts 2/5)
- **Blasius boundary layer, wall shear, proved in Work + AUDITED** (`Work/Blasius/`): every solution of f''' + f f''/2 = 0, f(0) = f'(0) = 0, f' → 1 has f''(0) ∈ [0.33205733621519, 0.33205733621520] (`Work.Blasius.blasius_wall_shear`), and a solution exists (`Work.Blasius.blasius_exists`); freeze 4db71de, proofs f892958, 56ce5fc; blind restatement closed, referee STANDS. First fluid-mechanics result; ≈ 5 rigorous digits in print before.
- Validated simulator on a third-order system: 3-D Grönwall cell (`BCell`), kernel-evaluated cells (`BCellQ`), analytic tail and scaling (`BTail`); existence by a clamped global flow (forks).
- T5 round R judge prepared for main (`runs/2026-11-07T1228Z/t5/`), not run.
- PROMPT working note: certified constants of boundary-value problems on [0, ∞) by scaling + validated cells + a monotone tail functional.

## Run 2026-11-07T1428Z (scheduled; part 3, parts 2/5)
- **T5 rounds R and S judged** (`runs/2026-11-07T1428Z/t5/RESULTS.md`): R blind 4/5 valid defects accepted, main 4/5 (V8 dead); S (this run) blind 6/6; after this run's rules R 0/5, S 1/6 (not blind).
- **Prose rules** (`scripts/trust/check_claim_vocab.py`, `check_status_lines.py`): V8 repaired; V9 unpinned names; V10 bound numerals (dimension, derivative count, glued D); V11 paraphrase relations are quotations of the generated claim; V6 on code spans and number words; S2 status-line count/scope/finality words. Baseline +250 keys on older paraphrases (LEDGER).
- **Controls** (`scripts/trust/controls/prose_rule_controls.py`): 15 cases; both scripts run them first, so a dead rule fails CI.
- **Blasius pair promoted to Checked** (e1cf192): `Checked/Blasius/`, `Checked/Trust/SecondReadingBlasius.lean` (blind literal reading: σ computed by the reader), headlines `blasius_wall_shear`, `blasius_exists`, NV witness; relock, TRUST_MAP, CLAIMS, packet.
- PROMPT working notes: judge trees from one build; controls with every rule; the blind reader computes, not transcribes.

## Run 2026-11-07T1628Z (scheduled; part 1)
- **Defect identities by kernel evaluation** in the Duffing, Michaelis–Menten and both Robertson chains (`Checked/Sim/QResid.lean`, `QResidRob.lean`; converter `runs/2026-11-07T1628Z/scripts/conv_ring.py`; 469 identities, statements unchanged): olean MMCerts 236.6 → 87.8 MB, export 8.4 M → 3.9 M lines (with dependencies).
- **Weighted one-sided cells** (`Checked/Sim/OneSided3.lean`, `Checked/Blasius/BCellW.lean`, `BWData.lean`): the Blasius chain re-certified with error growth e^2.94 instead of ≈ 10¹⁷ — 36 cells, 19 digits, 9.8 MB olean instead of 288 cells, 40 digits, 65 MB; same statements; `BQData` archived.
- PROMPT working note: weighted one-sided cells before more digits; any `ring` over generated data → computed residual + `decide +kernel`.

## Run 2026-11-07T1828Z (scheduled; part 3)
- **Blind round T** (Sonnet, brief 722f1c0 committed first, snapshot 4986002): six defects, all valid; **6/6 accepted** by every check of the snapshot (`runs/2026-11-07T1828Z/t5/RESULTS.md`, `judge_T.sh`, `judgeT.out`).
- **Rules from T (not blind):** `check_claim_vocab.py` V12 (formula code spans are quotations), V13 (name words are claim or disclosed words), V14 (the word a numeral counts), D1 (no two headlines with the same generated claim); acronym split in names; `check_audits.py` R1 (closed run records stay closed). Controls 15 → 23 (+ R1's scratch-repository control). Baseline +535 keys on main. After: 2/6.
- PROMPT working note: the blind rate has not moved in eleven rounds — generate reader-facing text instead of filtering it.

## Run 2026-11-07T2028Z (scheduled; part 2/5)
- CI read: 0b9051c (merge of `wip/qresid`) green on every job (branch run 42401643361, nanoda shards memoised) — Townes trio and Blasius pair PROVED.
- **New question, screen → freeze → both Work proofs → blind closure in ≈ 45 min:** Hiemenz stagnation-point flow (Falkner–Skan β = 1), wall shear f''(0) ∈ (1.2325876568, 1.2325876569): `Work/Hiemenz/` — `hiemenz_under`, `hiemenz_over` (every solution from the two start values under/overshoots by η = 15/2), `hiemenz_exists` (a solution of the boundary-value problem between them). No scaling symmetry: a genuine shooting problem, closed by certified events + a supremum argument. Referee STANDS-WITH-CORRECTIONS (doc: uniqueness range); independent 31-digit value 1.23258765682028102017…; no rigorous enclosure in print (≤ 8 printed digits).
- Tools: weighted one-sided cells with a state-dependent Jacobian entry (four Sylvester corners), per-cell sign conditions carried along a chain, and a clamped-field variant whose cells prove the clamps inactive (so the certified chain applies to the Picard–Lindelöf flow directly).

## 2026-11-07T2228Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout reset to origin/main a62dd14); local Lean via elan ok; CI: caa6439 and a62dd14 green on every job (Hiemenz Work proofs judged); acdcfe1 red (LEDGER disclosure one commit late, intermediate).
- **Hiemenz trio promoted to Checked** (5556e24): `Checked.Hiemenz.hiemenz_under`, `hiemenz_over`, `hiemenz_exists`; blind literal reading (brief → reading → copy, 1bd103f/90f7727/acdcfe1); NV witnesses from the new `Checked/Hiemenz/HIVP.lean` (clamps inactive along the certified cells); vocabulary, relock, TRUST_MAP, CLAIMS, packet. Local full build and every trust check green. PROVED once CI 42427258702 is green on every job.


## 2026-11-08T0028Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned shallow checkout, `git checkout -B main origin/main` = 24caf5b); local Lean via elan ok (full Checked build 59 min); CI: 5556e24 (42427258702) green on every job → **Hiemenz trio PROVED**.
- **Part 3: certified numbers bound to their quantity and argument** (12da5ad, ef070d8): StatementDeps writes each certified value's selector and pretty-printed quantity; `check_numbers.py` S1–S4, P1–P2 with 11 controls; generated table of all 26 certified values at the end of FINDINGS.md; `Checked.Records.F8_sizes`, `F11_sizes` state their arguments as `let`s (values unchanged, relocked; LEDGER). Closes round T d01. Adversary (Sonnet): 7/7 past the first version, 5/7 after (role class open).
- PROMPT working note (selectors; `let` arguments keep the literal baseline a subsequence).

## 2026-11-08T0228Z (scheduled run)
- Env: repo ok; local Lean (elan + cache); full `lake build Checked` 60 min. CI: ef070d8 green; heartbeat dce69bf red on one Actions-API 504 → `scripts/ci_changes.py` retries transient failures, then fails closed.
- Parts 1/5: Lane–Emden simulator generic in the index (`Checked/Math/LENStart.lean`, `LENCell.lean`, `LENCellQ.lean`); index 2 frozen (d65a231), proved (166b676), existence + blind closure (b297597), referee STANDS, blind literal reading (924714c → d2d0608), promoted to Checked: `Checked.Math.LaneEmden2.laneEmden2_constants` (PROVED once CI is green). Index 4 needs weighted cells (float study).
- PROMPT working notes: a table row per run by parameterising the simulator; CI reads the Actions API with retries.

## 2026-11-08T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout reset to origin/main a6d46f5); LOCK held by run 0228Z until 1a99699 → work prepared in the run folder meanwhile; local Lean (elan + cache); full Checked build 55 min. CI: 7887164 work job green (Homann Work proofs, closed audits); 1a99699 work + nanoda green, checked cancelled by coalescing.
- Parts 2/5: **Homann axisymmetric stagnation-point flow** — freeze 7819e6b/cf4d646, Work proofs 7887164 (96 + 96 kernel-evaluated cells; existence by the ported Hiemenz shooting argument), blind restatement closed, referee STANDS (32-digit f''(0) by two methods; no ≥ 10-digit value or uniqueness proof found in print), blind literal reading (488aa29 → 1c1f4b0), promoted to Checked 129f217: `Checked.Homann.homann_under`, `homann_over`, `homann_exists` (PROVED once CI is green).
- Float study for the Falkner–Skan separation value (next step: the Hiemenz event pair does not carry over for β < 0).
- PROMPT working note (a sibling equation by porting the whole stack; integer ends in emitters; check h at both ends before freezing).

## 2026-11-08T0628Z (scheduled run)
- Env: no LOCK (taken 14723d7); local Lean (elan + cache ≈ 3 min; full `lake build Checked` 06:31–07:45Z). CI read: 129f217 (42453268112, Homann promotion) **green on every job** → Homann trio and Lane–Emden index 2 PROVED (Blasius and Townes now green on a main run too).
- Part 3: the role of every certified number (printed formula / derived quantity / difference / free) is computed from its Lean statement and the checked definition labels, written in its FINDINGS tag (R0) and checked against the words before it (R1–R3) and against cosmographic symbols (R4); F1_printedL0, F2_toy, F2_error, F9_values restated through named PRINTED definitions with blind second readings (`Checked/Trust/TranscriptionsRecords.lean`); F9 now certifies (11.21)'s own F(R₀)/(6H₀²): printed 0.0462 vs corrected −0.875 (ΛCDM). check_literals repaired for negative certified values. Run 0028Z's open role defects replayed: 9/9 rejected (not blind). Blind red team U (Sonnet, FINDINGS only): 6/6 valid defects accepted, all in text beside a correctly tagged number (range phrase, prose coefficient, free-value attribution, input symbol, direction word, unit); no rule added after reading it.

## 2026-11-08T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = ca14a91); LOCK of run 0628Z (alive) → auditor role until it was released (6da944f), LOCK taken a101965; local Lean via elan ok (full Checked build 70 min). CI: 129f217 (Homann promotion) green on every job; fdf09cd red only in the work job's elan download (GitHub 504).
- **Parts 2/1: Falkner–Skan rows β = 1/2 and β = 0 promoted to Checked** in one run: `Checked.FalknerSkan.fs_half_exists`, `fs_zero_wall_shear`, from the certified Homann and Blasius theorems by the proved similarity scaling `FSScale.scale`; re-freeze before proof (stated roundings), blind restatement closed, referee STANDS, blind literal reading (brief 1fad98b → reading fdf09cd → copy), NV witness, relock.
- **Audit correction (Homann, run 0428Z):** the Homann constant is the Falkner–Skan β = 1/2 wall shear ×√2, printed to 15 digits; uniqueness for 0 ≤ β ≤ 1 is reported in print (second-hand). STATE and LEDGER corrected; PROMPT working note (map a new equation into its family before calling a constant new).

## 2026-11-08T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 7e40c13); no LOCK, taken 46a6de2; local Lean via elan after retries (GitHub 504, releases.lean-lang.org 502). CI: the Lean jobs of 82f01ff–46a6de2 red in lean-action's toolchain download (timeout) → third CI repair step (b6c6f95: toolchain pre-installed with retries).
- **Parts 2/5: the monotone solution of the Hiemenz and Homann problems.** Frozen 46a6de2 and 6d095c2, proved fe97390 and 7e861d8, promoted to Checked: every solution with f'' > 0 has its wall shear in the certified window (`hiemenz_monotone_window`, `homann_monotone_window`), one exists (`*_exists_monotone`), two share one wall shear (`*_monotone_same_wall_shear`). Crocco comparison against the certified shooting solutions; no new numerical certificate. Blind restatements (2; four of six blind statements closed), referee STANDS-WITH-CORRECTIONS. Rejected route measured: ball covers of the shooting parameter need ≈ 200–400 chains per side.

## 2026-11-08T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale local main reset to origin/main = c8c8253); LOCK of run 1028Z (alive) → auditor role until it released the LOCK (9b97320); LOCK taken 817c726. Local Lean via elan + Mathlib cache (2-core container; full `lake build Checked` ≈ 90 min).
- **Audit of run 1028Z's referee:** "given f' → 1, f'' > 0 ⟺ f' < 1" has a gap at zeros of f'' with f' ≤ −1; confirmed by an independent referee (no counterexample numerically; unproved; used by no statement).
- **Parts 2/5: Hiemenz and Homann in the class −1 ≤ f' ≤ 1.** Scratch compiled in auditor role (99b2d26), frozen 804a187, proved 9920ce2, promoted to Checked: every solution with −1 ≤ f' ≤ 1 has its wall shear in the window (`hiemenz_bounded_window`, `homann_bounded_window`), any two are equal on [0, ∞) (`*_bounded_equal`), one exists with 0 ≤ f' < 1 (`*_exists_bounded`). Fencing argument + ODE uniqueness against the straight-line solutions f' ≡ ±1 (`BoundedTools`), then the Checked monotone window and Crocco comparison. Blind restatement closed 6/6 (incl. existence with C³), blind literal reading of the bounds (`SecondReadingBound`), referee STANDS-WITH-CORRECTIONS.
- PROMPT working note (a referee's plain-words lemma is a claim too; prefer hypotheses a reader can check; 2-core build time). Next-step scratch: Falkner–Skan β = 1/2 row in the same class by scaling (`runs/2026-11-08T1228Z/lean/FSHalfBounded.lean`).

## 2026-11-08T1428Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale local main reset to origin/main = 1e384a2); LOCK of run 1228Z (alive) → auditor role until it released the LOCK (85d363c); LOCK taken 5e942e0. Local Lean via elan + Mathlib cache; full `lake build Checked` 76 min. CI: 9920ce2 and 9062ed7 green on every job (1028Z's and 1228Z's promotions PROVED).
- **Part 3: certified numbers of FINDINGS.md only in generated blocks** (`check_numbers.py` G1–G6): each block quotes the record's Lean statement from CLAIMS.md and lists the values with tag, role and printed/derived order; author prose carries no certified number. Blind round V: 6/6 accepted, all in number-free commentary (5/6 contradicted by the adjacent block).
- **Blind round W, the generated layer only:** 1/4 valid defects accepted blind, 2/4 once formalities are repaired; three holes closed structurally (junk values through factors of denominators in pinned definitions; no shared phrases; roles through COMPOSITE bodies). Weakest step named: phrase fidelity.

## 2026-11-08T1628Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = de88fae); LOCK of run 1428Z (alive) → auditor role until it released the LOCK (334af75), LOCK taken 16:52Z; local Lean via elan + cache (full `lake build Checked` 77 min, started at once). CI: 9062ed7 (42491111671) green on every job → bounded-class six and Falkner–Skan rows PROVED.
- **Parts 2/5: Falkner–Skan β = 1/2 in the class −1 ≤ f' ≤ 1** — candidate frozen, blind restatement and referee (STANDS-WITH-CORRECTIONS, prose) in auditor role; frozen 868336e, proved c6a98c8, promoted e62e945: `fs_half_bounded_window`, `fs_half_bounded_equal`, `fs_half_exists_bounded` by scaling the Checked Homann theorems; no new certificate, no new numeral.

## 2026-11-08T1828Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = bba2fff); no LOCK, taken d259163; local Lean via elan + cache (full `lake build Checked` 72 min). CI: 868336e, c6a98c8 green on every job; e62e945's checked job cancelled by coalescing (β = 1/2 bounded-class trio not yet PROVED).
- **Part 3: phrase fidelity.** Pinned definitions' bodies printed from Lean next to their phrases; phrases formula-free (P1), first glossary term their own (U2), every word quoted from the blind spec (P2, shrink-only baseline); substituted slots bound to the body's symbols. Blind red team X (before the rules): 6/6 accepted → 0/6 after the rules a fork wrote blind; blind red team Y (against P1/U2): 6/6 past → 1/6 after P2 (not blind). Open: role and sign words of phrases.

## 2026-11-08T2028Z (scheduled run)
- Env: repo ok (pre-cloned, shallow, stale local main reset to origin); local Lean via elan ok (after the CI repair below); CI 42511639502 (e172f1e) green on every job → Falkner–Skan β = 1/2 bounded-class trio PROVED.
- CI repair: a `.lake` symlink committed by run 1828Z moved to `_archive/`; `.gitignore` gains `.lake`; new goal-guard step rejects tracked symlinks outside `_archive/`.
- **Falkner–Skan β = 1/5 row** (class −1 ≤ f' ≤ 1: window (0.6867081809, 0.6867081811), equality, existence) frozen, proved, blind-closed, blind-read, referee STANDS, promoted to Checked (26d2718); PROVED once CI is green.
- **Falkner–Skan β = 1/10 row** frozen (1ebeba5), referee STANDS, blind restatement and blind reading committed; Work proofs generated by the new row driver `runs/2026-11-08T2028Z/scripts/make_row.py`.
- PROMPT working notes: a table row is one command; never commit a worktree's `.lake` symlink.

## 2026-11-08T2228Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 5481cb7); LOCK of run 2028Z (alive) → auditor role until it released the LOCK (816c21b); LOCK taken 476bf0a; local Lean via elan + cache (full `lake build Checked` 77 min). CI: promotion 26d2718's checked job cancelled by coalescing (read later runs).
- **Part 3: phrase roles, signs and names bound to blind readings.** Blind role reader (95 roles, 13 sign conventions) and blind name reader (23 names with qualifiers), copied verbatim to `scripts/trust/phrase_roles.txt`; `check_claims.py` P3–P6 and the brief → reading → copy route check; all 23 phrases reworded; CLAIMS/FINDINGS/packet regenerated. Blind red team Z: 6/6 accepted by the old rules, same moves 5/6 rejected now (2 by the blind-designed P3). Open: relation sentences outside blind sign clauses.
- Scratch (parts 2/5): f' ≤ 1 is automatic for the stagnation-point equations; Hiemenz/Homann windows restated with only −1 ≤ f' (`runs/2026-11-08T2228Z/lean/UpperBound.lean`, compiled).
- PROMPT working note (roles, signs and names of phrases come from blind readers).

## 2026-11-09T0028Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = fb863a8); no LOCK, taken 6e00d7a; local Lean via elan + cache (full `lake build Checked` 73 min). CI: ae8e18b (42535496360) green on every job → β = 1/5 trio PROVED.
- **Parts 2/5: the class −1 ≤ f' ≤ 1 removed.** Research subagent's proof (`runs/2026-11-09T0028Z/coppel/REPORT.md`) for K = 1/β ≥ 1: every solution with f(0) = f'(0) = 0, f' → 1 has f'' > 0. Lean core (`Work/FalknerSkan/UnrestrictedCore.lean`), freeze d71bf54, blind restatement + referee 84609a7 (STANDS-WITH-CORRECTIONS), proofs 5ae2ab6, blind closure, promotion 3684e58 (`Checked/FalknerSkan/LimitCore.lean`, `Limit.lean`; eight `*_limit_*` headlines; 218 headlines, NV 145/145).
- Checks worked as designed: check_claim_vocab V13 rejected the name "Unrestricted" (generality word in a headline name); check_literals kept the general-β theorem out of the headline set until its literals are read blind.
- PROMPT working note (a research subagent for the missing lemma; name modules after the hypotheses they keep).

## 2026-11-09T0228Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 4a00073); no LOCK, taken 1201ad2; local Lean via elan + cache (full `lake build Checked` 73 min). CI: 3684e58 (42549988367) work job green, checked job cancelled by coalescing → the eight `*_limit_*` headlines wait for the next green main run.
- **Part 3: phrases of pinned definitions generated from blind texts.** Clause reader (104 lines) and letter reader (q, j, s, l) under brief → reading → copy; `check_claims.py` P7 (coverage by blind texts, neutral connectives, marks as tokens, verb touching the NAME), P8 (registry cannot lose a line), P9 (every registry clause shown; shrink-only `phrase_clause_baseline.txt`, 30 exclusions with reasons); 23 phrases generated (`runs/2026-11-09T0228Z/scripts/gen_phrases.py`); CLAIMS.md, FINDINGS blocks, packet regenerated; 7 neutral nouns disclosed in `prose_vocab.txt`.
- Measured: blind red team AA (P7 stated before it ran) 6/6 accepted by the old rules, same moves 6/6 rejected by P7; adversary AB on P7 as first written 4/5 accepted, 0/5 after the repair (not blind); round Z d01 closed (`runs/2026-11-09T0228Z/t5/judge_AA.out`).
- PROMPT working note: a phrase is generated from blind texts, not written; neutral glue only.

## 2026-11-09T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 0c7da92); no LOCK, taken 64f429d; local Lean via elan + cache (full `lake build Checked` 86 min). CI: 0c7da92 (42560201836) green; promotion ed98bf4/1df8963 (42571761542): next run.
- **Parts 2/5:** Falkner–Skan β = 1/10 promoted to Checked (window, equality, existence in the class −1 ≤ f' ≤ 1) with its no-bound pair (`LimitTenth.lean`), and `fs_monotone_of_limit` (0 < β ≤ 1: every solution has f'' > 0) registered after a blind reading of its β-form equation (brief e44788a → reading b7ad60e). Headlines 218 → 224, NV 145 → 150; blind restatement of the pair closed (`FTLBlindClosed.lean`).
- Research subagent (Opus) on β < 0: both branches at β = −0.1, −0.15; uniqueness in 0 ≤ f' ≤ 1 fails at β = −0.1 (continuum with algebraic decay, re-checked in the main session by scipy); tail-condition uniqueness proof and shooting events proposed (not frozen; STATE next step 2).
- LEDGER: promotion line, prose_vocab `tenth`/`pressure`/`gradient`, second-reading disclosure. PROMPT working note: a mid-build import of a new module costs one incremental pass (planned).

## 2026-11-09T0628Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git reset --hard origin/main` = ab22cd6); no LOCK, taken eefdb24; local Lean via elan + cache (full `lake build Checked` 87 min). CI: promotion 1df8963 (42571761542) green on every check step read (author-files step still running).
- **Part 1 (rotation, ten runs idle): hypothesis necessity (T2b).** `necessity%` / `dropped%` in `Checked/Trust/NonVacuity.lean`; StatementDeps classifies all 794 hypotheses of the 146 conditional headlines (TRUST_MAP.md, report-only); `Checked/Trust/Necessity.lean` (165 generated witnesses). Measured: 155 needed, 17 redundant, 622 open.
- Adversary (Sonnet) on the first version: no false NEEDED; caveats (total arithmetic, one hypothesis at a time) stated; numbering aligned with CLAIMS.md before the first commit.
- PROMPT working note (classify every hypothesis; cheap counterexamples for boundary-value headlines); TARGETS T2 status.
## 2026-11-09T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = f8fcf46); LOCK of run 0628Z alive → auditor role, released at 933f48e, taken 3396ae3; local Lean via elan + cache. CI: f8fcf46 (42580931850) green; 881ec81, 21de9a4, 0e999ee: next run.
- **Parts 2/5, β < 0 (new ground):** referee (no lemma wrong, six gaps) + prior-art screen of the run-0428Z research note; four theorems PROVED in Work + AUDITED: `fs_neg_decay_max_shear`, `fs_neg_decay_equal` (every β < 0, class f'' > 0 + faster-than-every-exponential approach), `fs_neg_tenth_exists_decay`, `fs_neg_tenth_not_unique` (β = −1/10: two solutions with 0 ≤ f' ≤ 1, f'' > 0, f' → 1 and different wall shear). Certified chains for the adverse-sign K = 10 field (`Work/FSNeg/`), blind restatements closed (`NDBlindClosed`, `NTBlindClosed`). Promotion to Checked next (STATE next step 2).
- PROMPT working note: interface-first forks and auditor-role preparation.

## 2026-11-09T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 92c7b40); no LOCK, taken fa2194d; local Lean via elan + cache (full `lake build Checked` 95 min). CI: 92c7b40 (42593702186) work job green; checked job and this run's pushes: next run.
- **Parts 2/5:** Falkner–Skan β < 0 promoted to Checked: `fs_neg_decay_max_shear`, `fs_neg_decay_equal`, `fs_neg_tenth_exists_decay`, and the new literal-free `fs_neg_tenth_outside_decay` (frozen d6dc129; replaces the author constant 3 of the Work helper by the decay condition itself; blind restatement closed in `NOBlindClosed.lean`). Headlines 224 → 228, NV 150 → 152, needed hypotheses 155 → 158 (decay hypotheses of both uniqueness theorems).
- Blind literal readings: `fsnWedgeRhs`, `fsnDefectBelow` (600017e → 0c8270b), `fsnWallValue` (eef88ef → 8eb3ece). Prior-art screen: substance classical (Iglisch & Kemnitz 1955, Hartman 1964); no machine-checked version found.
- LEDGER: promotion, reader disclosures, prose_vocab `neg`/`decay`/`max`/`outside`. Lessons in the run README (author constants in ∃-conclusions; wall values need a reading).
## 2026-11-09T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 8eb3ece, unshallowed); LOCK of run 1028Z alive → auditor role 12:27–13:38Z, released at 8cd5eb6, taken 5c5c02f; local Lean via elan + cache. CI: 83ebad4 (42626827566) in progress; 9149f56, 9f7db47: next run.
- **Parts 2/5, β = −1/10:** four theorems PROVED in Work + AUDITED (frozen 9149f56, proved 9f7db47): `fs_neg_tenth_reversed` (reversed-flow solution in the decay class, −0.1405462131 < f''(0) < −0.1405462129), `fs_neg_tenth_two_decay`, `fs_neg_tenth_window` (0.3192697598 < f''(0) < 0.3192697599), `fs_neg_tenth_monotone_lt`. Certified tube over the whole window replaces Lemma D. Blind restatements 2/2 closed; referee 0 defects in statements; screens: printed −0.140546 agrees, no attached value printed at β = −0.1.
- PROMPT working note (a tube over the parameter window; events must be strict at their time).
## 2026-11-09T1428Z (scheduled run)
- Env: repo ok (add_repo not exposed; `git checkout -B main origin/main` = 9e1586d); no LOCK, taken bcdb283; local Lean via elan + cache (full `lake build Checked` in the background). CI: 83ebad4 (42626827566) checked job cancelled by coalescing; 3dcc21f (42635575605) checked job: see the run README.
- **Part 3 (rotation):** phrases of pinned definitions are now produced by CI from blind readings: P10 (subject, verb, article of every property from a blind shape reader; the second reading, given the blind NAMEs, matched the former PRED exactly, so no phrase changed) and P11 (phrases.txt must equal the fixed template's output; `check_claims.py --generate`), both stated before blind red team AC; P11a–c and P12 after AC and adversary AD (invisible characters, reader order, one block per reader file, join anchors, excluded lines never re-enter). Blind AC 6/6 accepted before, 0/6 after (blind 3/6); AD 4/4 → 2/4 (open: new readings restating excluded overclaims).
- Planted controls of the P3 route and P12 (`scripts/trust/route_control.py`, CI goal-guard job); check_literals rule-1 hint for author constants in conclusions.
- PROMPT working notes: regenerate phrases with `--generate`; brief a reader with the neighbouring blind texts; suspect a control that passes a bad case.
## 2026-11-09T1628Z (scheduled run)
- Env: repo ok (add_repo not exposed; unshallowed, main reset to origin/main = 8c80eb9); no LOCK, taken f86992b; **local Lean refused** (elan installer denied) → promotion through CI on branch `wip/fsneg-tenth-promo` (42655917163, 42656137172: Checked build green twice), Python checks local on the author files.
- **Parts 2/5: Falkner–Skan β = −1/10 reversed-flow solution, decay-class pair and ten-decimal attached wall shear promoted to Checked** (12 modules, 4 headlines 228 → 232, NV 154/154, necessity: f'' > 0 of the β < 0 uniqueness/largest-shear theorems NEEDED, 158 → 161). Merge c143ec5; PROVED once its main run is green on every job.
- prose_vocab `reversed`, `lt` (V13); Work `NAssemble` module doc fixed (scaling, sign); CI author-files tarball carries `.lake/phrases.jsonl` (39.5).
- PROMPT working notes: unshallow at start; a promotion without local Lean in two CI rounds (everything in the first push; STATE citations and module-name words checkable before it).
## 2026-11-09T1828Z (scheduled run)
- Env: repo ok (add_repo not exposed; main reset to origin/main = 739510a); no LOCK, taken 254d087; **local Lean available** (elan installer accepted; full build in the background); CI: c143ec5, 739510a checked job cancelled by coalescing, 254d087 run had no job (GitHub side) → the β = −1/10 promotion still awaits a checked job on main.
- **Part 3: rule P13, phrase lines certified in Lean** (`Checked/Trust/PhraseCerts.lean`, `scripts/trust/phrase_certs.txt`, shrink-only `phrase_cert_baseline.txt`, `check_claims.py` P13 + planted controls, `Claims.lean` prints certificate conditions after phrases and writes `PHRASE_LINES.md`, CI staleness check): 31 of 92 reader lines proved; five shown lines false at edge values now carry their conditions (Ω0 > 1, redshift 0 at coinciding times, orders 0 and 1 cosmographic coefficients, curvK sign, Duffing initial velocity).
- Adversary AE (Sonnet) on the first version: 6/6 defect classes passed; repaired before the first push, 2 open (`runs/2026-11-09T1828Z/adversary/JUDGE.md`).
- PROMPT working note: certify what a reader line says, not who wrote it.
## 2026-11-11T0028Z (scheduled run)
- Env: repo ok (add_repo not exposed; main reset to origin/main = 115b29e); LOCK of run 2026-11-09T2228Z ≈ 25 h old, taken over (626006c); no run on 2026-11-10 (usage limit); **local Lean available** (full build ≈ 78 min). CI 42721774680 (115b29e) green on every job → β = −1/10 Falkner–Skan PROVED, P13 live.
- **Part 1 (T2b): `Checked/Trust/NecessityB.lean`** — run 2228Z's scratch batch completed plus four families (junk critical points of the cubic isotherm, de Sitter vs coefficient laws, lookback with 1 + t², `ne_a0_of_hubble` ×24, `not_littleO_core` ×7): NEEDED 161 → 253, REDUNDANT 17 → 51, fully classified headlines 0 → 22 of 150.
- **New blocking check `scripts/trust/check_necessity.py`** (N1–N3, baseline `necessity_open_baseline.txt`, planted controls); adversary on the first draft found 7 holes, repaired before going live.
- PROMPT working notes: necessity witnesses by family + the ratchet; runs end without warning (push scratch at once).
## 2026-11-11T0232Z (scheduled run)
- Env: repo ok (add_repo not exposed; main = origin/main 3e54961); no LOCK, taken 51906d8; **local Lean available**; CI 42944553092 (3e54961) green on every job (NecessityB + `check_necessity.py` live).
- **Parts 2/5: the Falkner–Skan separation value** — `fs_separation_exists` (β ∈ (−0.1988377351, −0.1988377350) with a zero-wall-shear profile in the decay class) and `fs_separation_unique` (at most one such β), PROVED in Work + AUDITED (blind restatements closed, referee STANDS; independent β* to ≈ 35 digits). First shooting in a coefficient of the equation (`Work/FSSep/`). Prior art: no rigorous enclosure found; two printed values wrong in the 7th–8th digit (candidate C-FS-SEP).
- **Promoted to Checked the same run** (branch `wip/sep-promo`, fast-forwarded): headlines `fs_separation_exists`, `fs_separation_equal` (234 headlines, NV 155/155), blind literal reading (third brief; the first leaked a denominator, the second was committed with a rename), two necessity witnesses (decay conditions needed); every local check green.
- PROMPT working notes: shooting in an equation parameter; reader briefs committed alone with no numeral of the answer.
## 2026-11-11T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; detached checkout, `git fetch --unshallow`); LOCK held by run 0232Z at start → auditor role (writes only in `runs/2026-11-11T0428Z/`) until 0232Z released it (05:39Z), LOCK taken 0b5193d; **local Lean available** (full `lake build Checked` 60 min).
- **Part 3 (rotation: no part-3 progress for four runs): blind red team AF against hypothesis necessity (T2b)** — 5/6 accepted as submitted (6/6 with a trivial repair): assumptions outside the necessity numbering or classified only formally, each inflating the "every hypothesis classified" tally. Fix (not blind): generated `shape:` entries (StatementDeps `necShape`) + blocking N4 with a shrink-only baseline → 0/6 after. The honest fully-classified count falls 22 → 14 (26 model predicates are bundles).
- PROMPT working note: completeness tallies must be computed on what the reader reads.
## 2026-11-11T0628Z (scheduled run)
- Env: repo ok (add_repo not exposed; detached checkout, `git fetch --unshallow`, main = origin/main 0b5193d); LOCK held by run 0428Z (alive) → auditor role until it released the LOCK at 06:31Z, taken 8ce63fc; **local Lean available** (elan; full `lake build Checked` 06:32–08:07Z). CI: no main run green since 3e54961 (every later run cancelled while pending by the next push); 42984797370 (96a1175) running at the end.
- **Part 1 (T2b): `Checked/Trust/NecessityD.lean`, 70 hypotheses classified** — NEEDED 255 → 303, REDUNDANT 51 → 73, open 555 → 485, fully classified headlines 14 → 29 of 151. Families: printed-coefficient conditions of the cosmographic `_fails` headlines (17, printed = correct models), `H₀ ≠ 0` (4 needed by a static model, 12 redundant by `x/0 = 0`), smoothness of every correct-order distance and lookback series (one derivative too few, `compare_general`), smoothness under the ΛCDM/CPL laws (7 redundant, bootstrap), f(R) slow-roll ranges, printed l₀/m₀ conditions, the critical cubic and all of `exists_unique_critical`, four hypotheses of the separation pair (toy profile).
- Integrity event: one force-push on this run's own wip branch (LEDGER); old head preserved.
- PROMPT working note: necessity by one derivative too few, and by comparison.
## 2026-11-11T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 0628Z at start → auditor role until its release (7f5e9c6), LOCK taken 062b036; **local Lean refused** (elan installer denied) → CI only; CI very slow (seven Lean runs at once, > 90 min builds); three superseded branch runs cancelled by hand.
- **Parts 2/5: C-FS-SEP typeset-read** (Fazio 2012 Fig. 4, 2020 Fig. 7: β_min = −0.1988376), blind literal reading `fsSepPrintedFazio`, and the refutation `fs_separation_below_printed` (β < −0.1988376; corollary of the separation window) with NV witness, necessity h1–h3, blind restatement closed in Lean — on `wip/sep-printed-promo` (efdb2d6): built, nanoda-checked, every Python check green on CI author files but one docstring relock; merge handed to the next LOCK holder.
- **New target frozen:** `Work/FalknerSkan/Neg1988.lean` — the attached wall shear at β = −0.1988 in (0.0052181, 0.0052182); five printed values (Fazio, Asaithambi, Zhang, Salama, Zhu: 0.005221–0.005229) are wrong in the 4th digit (candidate C-FS-1988, two independent numerical routes).
- PROMPT working note: referee side observations are FINDINGS candidates the same run.
## 2026-11-11T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK held by run 0828Z, then by run 1028Z (13:04Z) → auditor role the whole run (writes only in `runs/2026-11-11T1228Z/` + this entry); **local Lean available** (elan).
- **Parts 2/5: the reversed-flow Falkner–Skan branch at β = −0.1988, PROVED locally + AUDITED** (frozen c9be92b before any proof): a decay-class solution with f''(0) ∈ (−0.00515743, −0.00515741); two decay-class solutions; **Fazio's printed reversed value −0.005158 refuted** (its IVP overshoots f' = 1 — no solution with f' ≤ 1 has it). New generic stack `Work.FSRev.*` (reversed branch for every K ≥ 5) and `RIdent.ident` (unclamped solution = clamped flow while strictly inside the clamps: one ball chain refutes a printed shooting value). Blind restatement closed (all three); referee STANDS-WITH-CORRECTIONS, independent −0.005157420177929. Sources in the run folder; hand-off (move to Work after run 1028Z's promotion, FINDINGS C-FS-1988R draft) in its README.

## 2026-11-11T1028Z (scheduled run; auditor role 10:28–13:04Z, then LOCK)
- **Parts 2/5: the attached Falkner–Skan wall shear at β = −0.1988 certified and promoted** — `Checked.FalknerSkan.NegWallShear.fs_neg_wall_shear_window` (every decay-class solution: 0.0052181 < f''(0) < 0.0052182) and `fs_neg_wall_shear_exists_decay`; five printed values (0.005221–0.005229) outside the window, one (Guo et al. 2020, 0.005218, typeset-read) its correct rounding (candidate C-FS-1988). Blind restatement closed in Lean, referee STANDS-WITH-CORRECTIONS, blind β reading from the typeset page.
- **New stack `Checked/FSAtt/`**: the β = −1/10 attached-flow route generic in the scaled coefficient K ≥ 5 (every β ∈ [−1/5, 0)); new rows are generator runs. Emitter `runs/2026-11-11T1028Z/scripts/emit_att_wc.py`, promotion script `promote_n1988.py`.
- Run 0828Z's printed-value promotion (`fs_separation_below_printed`, efdb2d6) merged in the same local build, relock, Claims and Python trust suite.
- `scripts/trust/precheck_citations.py`: «»-quoted structure fields (the Lean check resolved a backticked `open` in STATE to one; main's trust step was red from fe01874).

## 2026-11-11T1428Z (scheduled run)
- Env: repo ok (add_repo not exposed; detached checkout); no LOCK; **local Lean available** (elan; full build from scratch ≈ 100 min).
- **CI read and repair:** run 1028Z's push a00b1b4 (run 43031110000) was green except the checked job's frozen step: `check_necessity.py` N2 wanted the new headline disclosed by its TRUST_MAP name. LEDGER line added. New `scripts/trust/local_frozen_step.py [--trust] <base>` runs both CI trust steps, read from lean.yml, locally.
- **Part 1, T2b item 3e (red team AF): per-conjunct necessity.** `necessity% thm i j` / `dropped% thm i j` (NonVacuity); StatementDeps closes `bundled i` when every conjunct is classified and none hides a conjunction under a binder; check_necessity parses the new parts fail-closed (10 new planted controls). `Checked/Trust/NecessityF.lean`: 22 witnesses. Fully classified headlines 29 → 32 of 153 (vdW, RK, PR critical constants). First version closed 11 (40/153); run 1628Z's review (binder-nested conjuncts) corrected it before any green main.
## 2026-11-11T1628Z (scheduled run; auditor role 16:28–17:14Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 1428Z (alive) → auditor role until its release (dc2f575), LOCK taken 89d717f; **local Lean available** (elan; full `lake build Checked` 85 min).
- **Part 1, T2b item 3e: parts replace conjuncts** — `necessity%/dropped% thm i j` now drop one *part* (through ∧, ∃, ∃!, ∀, ∀ᶠ, ↔, an implication's conclusion) by replacing it with `True`; `Checked/Trust/NecessityF.lean` in parts semantics with 14 new redundancy witnesses: the seven flat ΛCDM/CPL headlines are fully classified. Fully classified 32 → 38 of 153.
- **Part 3: blind red team AG** (Sonnet, brief committed before the round) got 6/6 wrapper headlines reported "fully classified" with hidden bundles (∃/∀→/∃! heads, `NNReal`, restatement through `Set.Ioi`, fuel exhaustion). Repaired in `StatementDeps.lean` `necShape` + `partsWalk` → 0/6 after (not blind; judged with a build). N4 now lets existing headlines gain shape reasons: 11 newly flagged.
- PROMPT working note: a shape detector must use the same walk as the obligations it gates.
## 2026-11-11T1828Z (scheduled run; auditor role 18:28–18:44Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 1628Z (alive) → auditor role until its release (b7afee7), LOCK taken 537b5e2; **local Lean available** (elan; full `lake build Checked` 88 min).
- **Parts 2/5: the reverse-flow Falkner–Skan trio at β = −0.1988 promoted** (`Checked/FalknerSkan/NegReversedWallShear.lean`, stack `Checked/FSRev/`; run 1228Z's scratch merged into Work first). The blocking gap — no non-vacuity witness for "every solution of the printed-value IVP overshoots" — closed by a global-existence proof (`RGlobal`: dissipative clamped tail with a nonincreasing energy; `RPrintedNV.printed_ivp_exists`). Printed value −0.005158 typeset-read and read blind (`fsRevPrintedWallFazio`); necessity 2, 3, 6 witnessed (`NecessityG`). Candidate C-FS-1988R.
- PROMPT working note: non-vacuity of an initial-value statement by a clamp under which the energy decreases.

## 2026-11-11T2028Z (scheduled run; auditor role 20:28–21:24Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 1828Z (alive) → auditor role until its release (df9f9eb), LOCK taken dcd724a; **local Lean available** (elan; full `lake build Checked` ≈ 60 min after the Mathlib cache).
- **Part 1, T2b:** −1 ≤ f' ≤ 1 with f(0) = f'(0) = 0 forces f' → 1 for every positive product coefficient (`Checked/FalknerSkan/BoundedLimit.lean`, new elementary proof, ≈ 250 lines); 45 witnesses in `Checked/Trust/NecessityH.lean`: the far-field condition and each part of the velocity bound of the ten bounded-class Hiemenz/Homann/Falkner–Skan headlines are REDUNDANT. REDUNDANT 73 → 88, open 502 → 487, shape baseline 27 → 17.
- PROMPT working note: ask whether the other hypotheses imply a condition before hunting a counterexample; `dropped%` binder order of equality headlines; module-name clashes between overlapping runs.

## 2026-11-11T2228Z (scheduled run; auditor role 22:27–22:53Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout with an unrelated stale local `main`, reset to origin/main); LOCK of run 2028Z (alive) → auditor role until its release (53d4d4c), LOCK taken 647b974; **local Lean available** (elan; Mathlib cache ≈ 3 min). A full `lake build Checked` was OOM-killed once (B1L19 curved certificates next to TFQData; rebuilt with the certificate modules first, serially).
- **Part 1, T2b: f(0) = 0 NEEDED in 24 boundary-value headlines, 34 hypotheses** (suction witnesses): Blasius and β = 0 by an elementary global-existence argument (no shooting: scaling symmetry); Hiemenz, Homann, β = 1/2, 1/5, 1/10 by the existing shooting stacks ported to a free wall value of f by script, with new kernel-evaluated cells; every generated module compiled first time. The ten bounded-class headlines and the Blasius / β = 0 wall-shear headlines are now fully classified.
- PROMPT working note: parametrise the start of a shooting stack to witness initial/wall conditions.

## 2026-11-12T0227Z (scheduled run)
- CI 43128169409 (1727c31) red only at `check_status_lines` S2 (one STATE word); repaired 31bb06c; `precheck_citations.py` now also runs `check_status_lines.py`.
- Part 1: `Checked/Trust/NecessityL.lean` — 100 hypotheses classified (B1 family: 80; pinning theorems: 20). NEEDED 343 → 414, REDUNDANT 88 → 117, open 453 → 353, fully classified 50 → 54 of 154.
- PROMPT working notes: `[skip ci]` on scratch/heartbeat pushes; necessity witnesses for model-based families.

## 2026-11-12T0427Z (scheduled run; auditor role 04:27–04:58Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 0227Z (alive) → auditor role until its release (89aca37), LOCK taken b74a618; **local Lean available** (elan; Mathlib cache ≈ 3 min).
- **Parts 2/5, astrophysics: the Bonnor–Ebert critical sphere PROVED in Work + AUDITED** (`Work/Math/BonnorEbert.lean`): mass increasing to ξ₁ ∈ [6.4507514, 6.4507515], decreasing to 7, m ∈ [1.1822265, 1.1822266], contrast ∈ [14.042032, 14.042033]; 381 kernel-evaluated cells with a new nonlinear cell invariant; blind closure, referee STANDS, 26 printed values screened; candidate C-BE-1 (13.98 printed by Galli et al. 2002).
- LIV experiment in trial: CI artifact `checked-build` + `scripts/restore_checked_build.sh` (branch `wip/checked-build-artifact`).
- CI build artifact landed on main (bf7ef60) after a green trial: restore + `lake build Checked` of main in ≈ 6 min instead of 60–100 min (PROMPT note). Bonnor–Ebert promotion prepared on `wip/be-promo` (build and most trust checks green; four checks left, STATE 0e). Integrity note: one force-push of the run's own wip branch (LEDGER).

## 2026-11-12T0628Z (scheduled run; auditor role 06:28–07:33Z, then LOCK)
- Env: repo ok (add_repo not exposed; detached checkout, unshallowed); LOCK of run 0427Z (alive) → auditor role until its release (f789e4d), LOCK taken 5137574; **local Lean available** (elan); CI artifact `checked-build` restored in ≈ 1 min, new modules built on top in ≈ 5 min (no full build).
- **Parts 2/5: the Bonnor–Ebert critical sphere promoted to Checked** (run 0427Z's branch `wip/be-promo` finished: a new blind literal reading whose template carries its imports, so the Checked copy keeps the reader's code; old second module archived).
- **Part 1: nine hypotheses classified** (`Checked/Trust/NecessityM.lean`) by symmetries of the equations: Bonnor–Ebert fully classified (w(0) = 0 NEEDED by the isothermal scaling u(s) = w(cs) + 2 log c), Gelfand ball 5, Thomas–Fermi 1, Gelfand PDE 2–3. NEEDED 414 → 422, REDUNDANT 117 → 118, open 358 → 349 (against the promotion branch), fully classified 54 → 56 of 155 (Bonnor–Ebert, Gelfand ball).
- PROMPT working notes: read the LOCK line, not just its time (this run duplicated the holder's in-progress promotion locally for ≈ 25 min); a symmetry of the equation witnesses an initial or centre value; a blind-reading template carries its imports.

## 2026-11-12T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout); local Lean via elan; CI build artifact restored (judge tree in ≈ 3 min). LOCK of run 0628Z → auditor role until 08:41Z, then LOCK.
- Part 3: blind red team AH (Sonnet) on the necessity witness layer: full CI 0/5 valid accepted, the necessity checks alone 4/5. Repairs: `carriesProof` (proof-carrying binder types → `subtype`), set membership split in `partsWalk`, redundancy label across hypotheses and parts (7 headlines relabelled). AFTER: N4 rejects d03–d05. `runs/2026-11-12T0828Z/t5/RESULTS.md`; PROMPT note "Judge the layer under test, not only CI".

## 2026-11-12T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout); local Lean via elan; CI build artifact restored (75 s; needs `pip install zstandard`). No LOCK at start.
- Parts 2/5: findings F12 (Falkner–Skan separation parameter, Fazio 2012/2020), F13 (five tabulated attached-flow wall shears at β = −0.1988), F14 (Fazio's reverse-flow wall shear) verified, from candidates C-FS-SEP, C-FS-1988, C-FS-1988R; record headlines `Checked.Records.F12_separation`, `F13_wall_shear`, `F14_reversed_wall_shear` (printed − true differences against PRINTED definitions; one new blind reading); certified values 26 → 29.
- CI: main's checked job of f789e4d hung 4 h in its build and held 0e262e6's checked job pending; cancelled; `timeout-minutes: 240` on the checked job (LEDGER, 39.5).


## 2026-11-12T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout); local Lean via elan; CI build artifact restored by hand (disk-limited). LOCK of run 1028Z alive at start, released minutes later.
- Part 1: 44 hypotheses classified (35 NEEDED, 9 REDUNDANT; open 363 → 319): RK/SRK/PR/PR78 acentric claims (`Checked/Trust/NecessityO.lean`), `b < v_l` redundant in the RK/SRK uniqueness claims (`Checked/Trust/MaxwellRight.lean`: every Maxwell state of a subcritical RK-form isotherm lies right of b), FR13 transition redshift and `eta_ratios` (`Checked/Trust/NecessityP.lean`). RK module doc: a referee sentence calling `b < v_l` essential corrected.
- New blocking check `scripts/trust/check_necessity_prose.py` (N-P1): prose necessity claims cite the generated classification (LEDGER).
- CI: 43196172253 (0e262e6) green on every job → Bonnor–Ebert critical sphere PROVED.

## 2026-11-12T1428Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43196172253 restored); CI 43218463622 (4c7b118) in progress, 43235588795 (3aac2e0) pending at start.
- Parts 2/5: attached Falkner–Skan rows β = −0.15, −0.17, −0.18, −0.19, −0.195, −0.198 certified to ten decimals with existence (generator + emitter + generic-K stack; PROVED in Work, axioms standard); referee STANDS-WITH-CORRECTIONS; rows −0.17, −0.18, −0.19 promoted to Checked (`Checked/FalknerSkan/NegWallShearRows.lean`) with a blind β reading of Ganapol 2010 Table 6. −0.195/−0.198: no printed value found (new numbers), Work only.
- Part 1 in the same run: hypotheses 1 and 3 NEEDED in six FS window headlines (`Checked/Trust/NecessityQ.lean`), open 343 → 331. Local replica `local_frozen_step.py --trust 0e262e6` green after two LEDGER disclosure fixes.

## 2026-11-12T1628Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43196172253 restored). CI: 43218463622 (4c7b118) checked job cancelled at 240 min — root cause found in its log (axiom-audit's bare `lake build` rebuilt Work on a cache miss) and repaired (`defaultTargets = ["Checked"]`); 43252958184 (156c3da) cancelled as superseded.
- Part 1: `Checked/Trust/NecessityR.lean` — 24 hypotheses of eleven Falkner–Skan headlines classified (13 REDUNDANT: p → 1; 11 NEEDED: p' = q, q > 0); open 331 → 307.

## 2026-11-12T1828Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43268238201 restored). CI 43268238201 (6a660ac): checked (strict) green in 64 min and nanoda 4/4 green — run 1628Z's `defaultTargets` repair confirmed; `work` job still running at the end of this run.
- Parts 2/5: reversed-flow Falkner–Skan rows β = −0.15, −0.17, −0.18, −0.19 certified to ten decimals with existence and two decay-class solutions (generator run on the generic-K reversed-flow stack; twelve certificate modules, all compiled first time; PROVED in Work, axioms standard); referee STANDS; Ganapol 2010 Table 7 confirmed to 12 digits at these rows; Stewartson 1954 as quoted by Fazio wrong in the third digit (parked).
- Part 1: `Checked/Trust/NecessityS.lean` — q > 0 NEEDED in the three Ganapol row windows (`fs_neg_wall_shear_17/18/19_window`).
- Records: STATE.md trimmed (older environment lines and summaries moved verbatim to `_archive/STATE_environment_history.md`).

## 2026-11-12T2028Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43268238201 restored, run 1828Z's twelve FSRev modules built locally ≈ 15 min). CI 43294811277 (02fb347, run 1828Z's final push) in progress during the run.
- Part 3 by rotation (none since run 0828Z): first blind red team on the verified-findings layer (round AI, Sonnet): **6/6 wrong findings accepted by every check on main** (a correct published value declared wrong, blocks of two findings swapped, a row's β changed, a non-uniqueness theorem called uniqueness, a size word changed, a class qualifier dropped).
- Repair: `scripts/trust/check_findings.py` (FB1–FB6, blocking, 12 controls) — printed values of F12–F14 now bound to Lean statements; the five refuted F13 values are checked mechanically against the certified window. AFTER (not blind): 6/6 rejected plus three judge variants. `check_numbers.py` role of relative differences repaired.

## 2026-11-12T2228Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43294811277 restored). CI 43294811277 (02fb347): green on every job → `NegReversedRows` (six headlines) and `NecessityS` PROVED; 43311405425 (50d4d16) in progress.
- Parts 2/5: eleven more reversed-flow Falkner–Skan rows (β = −0.04 … −0.09, −0.11 … −0.14, −0.16) certified to ten decimals with existence, PROVED in Work, referee STANDS (all 19 rows of Ganapol 2010 Table 7 correct to 12 digits; 16 of 19 now machine-checked). New generic tube with free end time (`Checked/FSRev/RTubeA.lean`, `RAssembleA.lean`); 33 certificate modules.
- Records: STATE "Last updated" and environment lines trimmed (oldest moved verbatim to `_archive/STATE_environment_history.md`).


## 2026-11-13T0028Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43311405425 restored; run 2228Z's 38 FSRev modules built locally). CI 43311405425 (50d4d16) green on every job; 43333104273 (07b7a68) still running — read next run.
- Parts 2/5: twelve reversed-flow Falkner–Skan rows of Ganapol 2010 Table 7 (β = −0.04 … −0.09, −0.11 … −0.16) promoted to Checked (`NegReversedWallShearRows`), β read blind from the typeset table (Sonnet reader, `SecondReadingFSRevTableRows`); 16 of 19 rows in Checked, PROVED once CI is green.
- Part 3: blind red team AJ on the findings layer, **6/6 wrong findings accepted on main** against FB1–FB6 (all in finding prose no rule reads); repair `check_findings.py` FB7 (finding prose frozen against the CI base, disclosure in LEDGER required); AFTER 0/6 (not blind).
- Records: PROMPT notes (FB7 route; table promotion with a restored CI build); STATE oldest environment line archived.

## 2026-11-13T0228Z (scheduled run)
- Env: repo ok; local Lean (elan, Mathlib cache, CI build artifact of 43333104273 restored). Auditor role until run 0028Z released the LOCK at 02:53Z. CI 43333104273 (07b7a68): green on every job; the run of 7d590d2 still running — read next run.
- Part 1 (rotation): `Checked/Trust/NecessityT.lean` — nine hypotheses NEEDED in four Falkner–Skan headlines (p' = q in the monotone Hiemenz/Homann windows by a shear solving its own linear equation with an integrating factor; `fs_neg_tenth_monotone_lt` 1, 2, 3; `fs_monotone_of_limit` 1, 4, 5, 9 by the certified reversed-flow and Hiemenz solutions and zero-shear profiles); open 304 → 295. `Checked/Trust/NecessityU.lean` — the domain conditions (t ≤ t₀, positive and continuous scale factor) of `lumDistSpec2_pins`, `angDistSpec_pins`, `lumDistFlat_pins`, `comoving_pins` NEEDED (program distances shifted by one off the domain still meet the specifications); `NecessityV.lean` the same for `ricciSpec_pins` 2–4; open → 280, fully classified 56 → 61.
- Parts 2/5: row β = −0.03 of Ganapol 2010 Table 7 frozen (`Work/FalknerSkan/ReversedRowThree.lean` + instantiated blind-restatement closure), referee STANDS (own 40-digit integrator; Ganapol correct to 12 digits), β read blind (row named by its printed wall shear, not its position); certificate chains (degree 14, 26 digits) still generating at the end of the run; promotion script ready.
- Tooling (LIV): `runs/2026-11-13T0228Z/scripts/gen_rev_p.py` + `chain.sh` (progress lines for long chains).
- 2026-11-13T0228Z addendum (after the LOCK was released; run folder only): **row −0.03 chains generated and committed** (`runs/2026-11-13T0228Z/cells/03_{over,slow}.json`, weights w = (2, 8), step 1/64, degree 14, 26 digits; over end margin 5.4e-10, slow 5.4e-12; amplification e^16.8 instead of e^31.6). Root cause of the hours-long chains (LIV): `sqrt_up` in `gen_rev.py` stepped up from the float root by 1/D (D = 10^29), ≈ 10^13 steps per call once the ball grew (py-spy); `runs/2026-11-13T0228Z/scripts/gen_rev_p.py` uses an exact integer square root: each chain now takes < 1 min. With the default weights (1/2, 2) the chains FAIL (end ball 1.6e-6, logs in `cells_failed_w_default/`): the run-0228Z generators would have failed after hours.

## 2026-11-13T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout, shallow, deepened); local Lean (elan, Mathlib cache, CI artifact `checked-build` of 43333104273 (07b7a68) restored). CI: the runs of 7d590d2, c144ae1, 65920cd, a3f99fd still running during the run (7d590d2's checked job since 03:04Z) — read next run.
- Parts 2/5: row β = −0.03 of Ganapol 2010 Table 7 proved in Work (statement of run 0228Z's freeze unchanged, axioms standard) and promoted to Checked (`fs_neg_reversed_wall_shear_3_exists` in `NegReversedWallShearRows`; β read blind by run 0228Z); 17 of 19 rows are Checked statements.
- Tooling (LIV): root cause of the hour-long certificate chains — the generators' `sqrt_up` walked from the float root in steps of 10⁻²⁹ (≈ 10¹³ steps per call); exact integer square root (`runs/2026-11-13T0428Z/scripts/gen_rev_q.py`): a 324-cell chain in < 1 min (run 0228Z's session found the same in parallel). PROMPT note: exact roots, try weights before precision.
- Records check (LIV): a3f99fd's STATE status line fails check_status_lines S2 (written after run 0228Z's replica); reworded; new `scripts/trust/records_check.py` (every Lean-free CI command on the records as they stand, ≈ 1.5 min) and PROMPT note to run it before every final push.
- Rows −0.02, −0.01: with the q-clamp at 4 (`gen_rev_wide.py`) all three chains of −0.02 pass, and over and slow of −0.01; the tube of −0.01 does not yet; the Lean stack needs the wider clamp (`runs/2026-11-13T0428Z/wide/`).

## 2026-11-13T0628Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout reset to origin/main 1d5362b); local Lean (elan, Mathlib cache, CI artifact `checked-build` of 43354856508 (7d590d2) restored; incremental build of main ≈ 30 min). CI: the runs of 5983bfe (checked job) and 94ff806 (pending) still running during the run — read next run.
- Parts 2/5: the last two rows of Ganapol 2010 Table 7 (β = −0.02, −0.01) frozen, refereed (STANDS), β read blind, proved in Work and promoted to Checked (`fs_neg_reversed_wall_shear_2_exists`, `fs_neg_reversed_wall_shear_1_exists`): all 19 rows of the table are Checked statements. Route: a parallel stack with the shear clamp as a parameter (`Checked/FSRevW/`, ported by asserted replacements, every module compiled first time), clamp 4.
- Tooling (LIV): row −0.01's tube failed at every step size with weights (4, 32); balancing the scaled off-diagonal entries of the weighted Jacobian (best one-sided bound ≈ (K|q|/8)^{1/3}) gave w = (512, 24), amplification e^7.3 instead of e^20+; PROMPT note.

## 2026-11-13T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; pre-cloned checkout reset to origin/main 4af3d97); local Lean installed (elan, Mathlib cache) but not needed (Python and records only); auditor role all run (LOCK of run 0828Z, heartbeat 09:38Z). CI: 94ff806 (43373750289) red only at StatementDeps (a cited non-headline `core_rev`, gone on main since); 5c06d2e running.
- Part 3: blind red teams AK (main 4af3d97) and AL (against the repair) on new or disclosed verified findings, disclosure allowed: 6/6 and 6/6 wrong findings accepted. Repair `scripts/trust/check_findings.py` FB8 (record of its own; every heading `### F<k>`), FB9 (generated Correct line, `--write-correct`); AK 1/6, AL 5/6 after (not blind). `runs/2026-11-13T1028Z/t5/RESULTS.md`.
- LOCK of run 0828Z (heartbeat 09:38Z) taken over at 12:08Z (48.4, 150 min, no push); its compiled part-1 scratch is STATE 0g.
- Next: promote run 0828Z's scratch (STATE 0g); blind-reader route for Scope/Printed lines of findings (STATE 0f).

## Necessity: run 0828Z's scratch promoted, RK existence co-volume (run 2026-11-13T1522Z)
- New `Checked/Trust/MaxwellRightVdW.lean`, `MaxwellRightPR.lean`, `NecessityEta.lean` (run 0828Z's compiled scratch, module docs reworded without decimals/fractions for check_prose rule 7) and `NecessityW.lean` (`rk_coexistence_exists_h3`); `necessity_open_baseline.txt` 92 → 86 lines; TRUST_MAP open 280 → 267, fully classified 61 → 63.
- LOCK of run 1228Z (no push for 177 min) taken over; CI 43422957898 (028d5c4) read green on every job.
- Next: CI read of this push; then by rotation parts 2/5 or 3 (STATE 0f).

## 2026-11-13T1640Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main ad2a969); local Lean (elan, Mathlib cache, CI build artifact of 028d5c4 restored); CI 43462297471 (c5c2a35) still running at the end — read next run.
- Parts 2/5 by rotation: attached Falkner–Skan rows β = −0.13, −0.14, −0.16 (Ganapol 2010 Table 6) blind β reading, generated chains, freeze 67f8eef, referee STANDS, PROVED in Work (f62e1b2); promoted with run 1428Z's row −0.15 to `Checked/FalknerSkan/NegWallShearRowsTop.lean` (eight headlines): every row of Table 6's decelerating segment is a Checked statement (PROVED once CI is green).
- Part 1 in the same run: `Checked/Trust/NecessityX.lean` — hypotheses 1, 3, 7 NEEDED and 6 REDUNDANT in the four new windows (7 by the reversed-flow headline of the same row).
- PROMPT note: count table rows by a property visible in the whole table; referee reports come back as text.

## 2026-11-13T1828Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main cc5a1da); no local Lean needed (Python only; `.lake` outputs from the author-files artifact of 028d5c4); CI 43462297471 (c5c2a35) and 43482419250 (7911453) still running — read next run.
- Part 3 by rotation (STATE 0f, changed approach after four word-rule rounds): `check_findings.py` FB10/FB11/FB12 — the trusted part of a verified finding (Printed and Correct lines, certified blocks) is generated, author prose labelled under a fixed marker, headings labelled as the author's title; `FINDINGS.md` F1–F14 relaid out without rewording.
- Blind red team AM: 6/6 accepted against the first version; repairs (not blind) → 2/6 (both headings). Selftest controls 29 → 45.
- Next: CI read; part 3 later: generate headings, reader files for pre-route readings, records for F4–F7.

## 2026-11-13T2028Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 36d2a3d); local Lean (elan, Mathlib cache, CI build artifact of c5c2a35 restored); CI 43462297471 (c5c2a35) green on every job; 7911453's checked job cancelled (superseded); 36d2a3d pending.
- Part 1 by rotation: `Checked/Trust/NecessityY.lean` (generated, `runs/2026-11-13T2028Z/scripts/gen_necY.py`) + `Checked/FSRev/RFlowCells.lean` — f(0) = 0 and p(0) = 0 NEEDED in the seven attached-row windows β = −0.13 … −0.19, in `fs_neg_wall_shear_window` and in `F13_wall_shear` (18 classifications; open 279 → 261): translates of the reversed-flow solution of the same β, located by its tube's certified cells (sub-cell Taylor shift at −0.1988).
- CI repair: StatementDeps' citation registry exempts the agreement theorems of `Checked.Trust.Transcriptions` (cited by run 1828Z's generated Printed lines; every push since af2cc09 would have failed the trust step); `precheck_citations.py` mirrors it and now runs in `records_check.py`.
- Next: CI read; then parts 2/5 or 3 by rotation; hypothesis 8 of the nine needs an algebraically decaying attached solution.

## 2026-11-13T2228Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 3cd85d2); local Lean (elan, Mathlib cache, CI build artifact of c5c2a35 restored in 36 s; incremental `lake build Checked` ≈ 9 min); CI 43511962008 (3cd85d2) in progress all run (checked job started 21:59Z).
- Parts 2/5 by rotation: **the Bonnor–Ebert critical mass is the strict maximum of the pressure-confined mass over every radius** — frozen, proved in Work in ≈ 25 min (Volterra's Lyapunov function in homology variables + convex-duality bound; state at radius 7 from the existing certified cells), blind restatement closed, referee STANDS, promoted (`Checked.Math.BonnorEbertMax.bonnor_ebert_max`, NV, literal readings, all five hypotheses classified in `Checked/Trust/NecessityZ.lean`).
- Next: CI read; then parts 1 or 3 by rotation.

## 2026-11-14T0028Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 8e3a22d); local Lean (elan, Mathlib cache, CI build artifact of c5c2a35 restored; `lake build Checked` green; StatementDeps exit 0, tree clean). CI 43511962008 (3cd85d2) green on every job → Ganapol Table 6 rows −0.13 … −0.16 PROVED; 43528111166 (8e3a22d) checked job running at the end.
- Part 3 by rotation: FB13 generates the heading of every verified finding (author titles moved unchanged into the notes; validation packet unchanged). Blind red team AN (Sonnet) against it: 6/6 accepted by the findings rules (5/6 by all of CI), all through the frame around the generated part; repairs FB14 (fixed frame, generators read only generated blocks, notes cannot render as structure) and FB15 (registry phrases) → 0/6 (not blind). Selftest 45 → 62 controls. PROMPT note on frame attacks.
- Next: CI read; then part 1 or parts 2/5 by rotation; part 3 later: a blind round against FB14/FB15, reader files for the pre-route readings, records for F4–F7.

## 2026-11-14T0228Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 89c8b4e); local Lean (elan, Mathlib cache, CI build artifact of 3cd85d2 restored; `lake build Checked` green; StatementDeps exit 0). CI 43528111166 (8e3a22d) checked job still building at the end; 89c8b4e's run pending (superseded by this run's push, which contains it).
- Part 1 by rotation: `Checked/Trust/NecessityAA.lean`, `NecessityAB.lean` (+ `Checked/FSNeg/LFlowCells.lean`) — 26 hypotheses NEEDED in `fs_neg_decay_max_shear`, `fs_neg_decay_equal`, the separation pair (`fs_separation_equal`, `fs_separation_below_printed`, `F12_separation`) and `fs_neg_reversed_printed_overshoots`: translates of the Checked reversed-flow solution of row β = −0.13 (no new certificates), the attached solution of the row, explicit fast-approach profiles; `fs_neg_tenth_window` 4, 5 and `fs_neg_tenth_monotone_lt` 5 by translates of the β = −1/10 reversed solution (older cells ported). Open 261 → 235.
- Next: CI read; then parts 2/5 or 3 by rotation; part 1 later: algebraic-approach attached solution, separation profiles with transpiration.

## 2026-11-14T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 0935097); local Lean (elan, Mathlib cache, CI build artifact of 8e3a22d restored; `lake build Checked` green; StatementDeps relock). CI 43528111166 (8e3a22d) green on every job → `bonnor_ebert_max` PROVED (Alexander told); 43551580603 (0935097) in progress for the whole run.
- Parts 2/5 by rotation: **the first minimum of the Bonnor–Ebert mass** — frozen, proved, blind restatement closed, referee STANDS, promoted (`Checked.Math.BonnorEbertMin.bonnor_ebert_min`: ξ₂ ∈ [67.0075, 67.0076], m ∈ [0.694366, 0.694367], contrast ∈ [2579.69, 2579.71], strict minimum over [ξ₁, S]; NV, literal readings, all five hypotheses classified in `Checked/Trust/NecessityAC.lean`). New validated cell scheme in homology variables (`Checked/Math/BEHCell.lean`, growth like a power of the radius), 156 cells on [7, 150], Volterra tail from below.
- Next: CI read; then part 3 or part 1 by rotation; parts 2/5 later: the second maximum and the whole spiral with the same cells.

## 2026-11-14T0628Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 96643b0); local Lean (elan, Mathlib cache, CI build artifact of 8e3a22d restored; `lake build Checked` green; StatementDeps relock, Claims). CI 43551580603 (0935097) checked job still building during the run; 43563791919 (96643b0) in progress from 07:05Z; this run's push queued behind it.
- Part 3 by rotation: **every verified finding has a Lean record** — `Checked.Records.F4_values`, `F5_values`, `F6_third`, `F6_fourth`, `F7_third`, `F7_fourth` (printed and corrected y-series coefficients in de Sitter through the pinned `decel`, `cosmoCoeff`, `omega0` and the PRINTED formulas; no hypotheses, no literal needing a reading); FINDINGS F4–F7 regenerated (heading, Printed, Correct, certified blocks); `findings_norecord_baseline.txt` empty.
- Next: CI read; then part 1 or parts 2/5 by rotation; part 3 later: fresh blind readings with reader files for the legacy PRINTED definitions.

## 2026-11-14T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main aaa5d26); local Lean (elan, Mathlib cache, CI build artifact of 0935097 restored; `lake build Checked` green; StatementDeps relock, Claims). CI 43563791919 (96643b0, `bonnor_ebert_min`) still in its checked job for the whole run; 43572789731 (cb49239) pending behind it.
- Part 1 by rotation: **smoothness NEEDED in the eleven past-only printed-coefficient cosmography headlines and in `lookback_second_order_bigO`** (`Checked/Trust/NecessityAD.lean`): kinked scale factors whose junk top derivative makes the printed coefficient right on the past side. Also both derivative hypotheses of the `decel` pin (`Fidelity.decelSpec_pins` 2, 3) NEEDED. Open 235 → 221; thirteen more headlines fully classified (65 → 78).
- CI read at the end: 43563791919 (96643b0) green on every job → `bonnor_ebert_min` PROVED (Alexander told).
- Next: CI read of c3ca8a4; then parts 2/5 or 3 by rotation; part 1 later: the two-sided companions (oscillating witness), algebraic-approach attached solution, separation profiles with transpiration.

## 2026-11-14T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 48e6826); local Lean (elan, Mathlib cache, CI build artifact of 96643b0 restored; `lake build Checked` green; StatementDeps relock). CI at the start: 43579906667 (4a73412) and 43572789731 (cb49239) in their checked jobs, 43581569718 (c3ca8a4) pending.
- Parts 2/5 by rotation: **the second maximum of the Bonnor–Ebert mass** — frozen, proved, blind restatement closed, referee STANDS, promoted (`Checked.Math.BonnorEbertMax2.bonnor_ebert_second_max`: ξ₃ ∈ [733.5, 734], m(ξ₃) ∈ [0.8306, 0.8308], contrast ∈ [258300, 258800], strict maximum over [ξ₂, S] for every S ≥ 2000; NV, literal readings, all five hypotheses classified in `Checked/Trust/NecessityAE.lean`). 131 homology cells on [150, 2000], Volterra tail from above.
- Next: CI read; then part 3 or part 1 by rotation; parts 2/5 later: the second minimum with a tighter start.

## 2026-11-14T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; checkout reset to origin/main 20252cb, unshallowed mid-run); local Lean (elan, Mathlib cache, CI build artifact of 96643b0 restored after installing a zstd decompressor; `lake build Checked` green; StatementDeps exit 0, Claims, tree unchanged). CI 43581569718 (c3ca8a4) green on every job (13:46Z); 43590961602 (071b543) in its checked job at the end.
- Part 3 by rotation: blind red team AO (Sonnet) against FB10–FB15 of the findings layer: 4/4 valid wrong findings accepted by every Python check (2 more out of scope), all through the generators' inputs (author-written class phrases; a U+2028 parser differential), none through the fixed frame. Repairs `check_findings.py` FB16 (one line splitter, no other line-break character), FB17 (class phrases plain text; new ones copied from blind readings, brief → reading → copy; planted controls in `route_control.py`), FB18 (fixed reading guide); `make_packet.py` labels the Source line unchecked; `restore_checked_build.sh` installs zstandard. AFTER 6/6 caught (not blind). PROMPT note: inputs of generated lines.
- Next: CI read (071b543: `bonnor_ebert_second_max`); then part 1 or parts 2/5 by rotation; part 3 later: a blind round against FB16–FB18, reader files for the pre-route readings.

## 2026-11-14T1428Z (scheduled run)
- Env: repo ok (pre-cloned detached checkout; `git checkout -B main origin/main`); local Lean via elan + restored `checked-build` of c3ca8a4; CI 43590961602 (071b543) checked job running for the whole run.
- Parts 2/5 and 1: one-sided cells in a weighted norm (`Checked/Math/BEOCell.lean`) — the validated Bonnor–Ebert enclosure contracts (8·10⁻⁷ → 1·10⁻⁷ on [150, 20000]); LEDGER experiment of run 1028Z confirmed.
- New headline `Checked.Math.BonnorEbertMin2.bonnor_ebert_second_min` (second minimum of the Bonnor–Ebert mass: ξ₄ ∈ [7849.5, 7849.75], m ∈ [0.787992, 0.787995], contrast ∈ [31193900, 31196100], strict minimum over [ξ₃, S]); frozen → Work proof → blind closure → referee STANDS → Checked with NV witness, literal readings, NecessityAF (fully classified).


## 2026-11-14T1628Z (scheduled run)
- Env: repo ok (pre-cloned shallow detached checkout; `git checkout -B main origin/main`, unshallowed); local Lean via elan + restored `checked-build` of c3ca8a4; disk allowance filled once (freed: Mathlib cache tarballs, stale check scratch repos). CI 43590961602 (071b543) green on every job at 16:40Z → `bonnor_ebert_second_max` PROVED; 43611102762 (fc559f2) in progress at the end. Alexander asked live for a status summary (answered).
- Part 3: fresh blind readings (readers download the arXiv PDFs themselves) for the 13 pre-route PRINTED definitions behind F3–F7, F9, F10; 13 agreement theorems repointed, all closed by `ring` first time; FINDINGS headings/Printed lines regenerated: undescribed printed values 13 → 0. The Sec. X brief tripped check_brief_leak L3 (equation numbers and arXiv id contain coefficient digits): reading redone from a second brief, rule unchanged.
- Blind red team AP (Sonnet) against FB10–FB18: 5 valid wrong findings accepted (4 rendering/look-alike differentials in the notes, 1 forged route); LEDGER experiment of run 1228Z survives. Repairs `check_findings.py` FB19 (notes = one-line author bullets, no HTML), FB20 (alphabet and format-character rule; generated marks matched on a folded copy), one-dash setext underline; 8 controls.
- Next: CI read (fc559f2: `bonnor_ebert_second_min`); then parts 2/5 or part 1 by rotation.


## 2026-11-14T1828Z (scheduled run)
- Env: repo ok (pre-cloned shallow detached checkout; unshallowed, `git checkout -B main origin/main`); local Lean via elan + restored `checked-build` of 071b543 (disk allowance tight: zip and Mathlib cache deleted); CI 43611102762 (fc559f2) checked job running for the whole run, 43624324234 (0ed4bdf) pending.
- Parts 2/5: new headline `Checked.Math.BonnorEbertMax3.bonnor_ebert_third_max` (third maximum of the Bonnor–Ebert mass: ξ₅ ∈ [84497, 84516], m ∈ [0.80091, 0.800916], contrast ∈ [3556300000, 3558000000], strict maximum over [ξ₄, S]); one-sided cells carried from 20000 to 300000 by a generator run (79 cells); Volterra tail from above; frozen → Work proof → blind closure → referee STANDS → Checked with NV witness, literal readings, NecessityAG (fully classified).
- Next: CI read (fc559f2, 0ed4bdf, this run's final push); then part 1 or part 3 by rotation.

## 2026-11-14T2028Z (scheduled run)
- Env: repo ok (pre-cloned detached checkout with an unrelated stale main; `git checkout -B main origin/main`, unshallowed); local Lean via elan + restored `checked-build` of fc559f2; local CI replica of a219d2b green (trust exit 0, frozen 21/21). CI 43611102762 (fc559f2) green on every job → `bonnor_ebert_second_min` PROVED; 43634375412 (7c8a9b2) pending.
- Part 3: `check_findings.py` FB21 (FINDINGS.md rendered with pinned markdown-it-py; rendered structure checked) and FB22 (candidate pointers bound); `--render` in the goal-guard job. Blind red team AQ (Sonnet): 6/6 valid wrong findings accepted (candidates cells, `=>` pointer, Latin look-alikes, reference definitions linking certified tags, setext/indented headings, known forged route). Repairs: whole-file rendered whitelist, FB22 bare pointers + shrink-only baseline, FB20 Latin rule; AFTER 5/6 caught (not blind); controls 81 → 106.
- Next: CI read (0ed4bdf, 7c8a9b2: `bonnor_ebert_third_max`, this run's final push); then part 1 by rotation (blocked otherwise).

## 2026-11-14T2228Z (scheduled run)
- Env: repo ok (pre-cloned detached checkout with an unrelated stale main; `git checkout -B main origin/main`, unshallowed); local Lean via elan + restored `checked-build` of fc559f2. CI: 7c8a9b2's checked job running (its nanoda shard 2 cancelled by the next push), 80cabb8's goal guard green incl. the new `--render` step, checked job queued.
- Part 1: the smoothness hypothesis of the six two-sided "printed coefficient fails" cosmography headlines shown NEEDED (`Checked/Trust/NecessityAH.lean`: oscillating witnesses polynomial + t^{2k} sin(1/t) or t⁶ cos(1/t), junk top derivative; series theorems with the Taylor expansion as a hypothesis); `FRCosmo.curv_derivs` and `FRCosmo.fR_values` fully classified (`Checked/Trust/NecessityAI.lean`). Needed 608 → 617, redundant 158 → 159, open 221 → 211, fully classified 81 → 89 of 169.
- Next: CI read (7c8a9b2 / 80cabb8: `bonnor_ebert_third_max`; this run's final push); then parts 2/5 or part 3 by rotation.

## 2026-11-15T0028Z (scheduled run)
- Env: repo ok (stale local main reset); local Lean via elan + restored `checked-build` of 43634375412; CI 43643096701 (80cabb8) checked job and nanoda shard 2 still running at the end.
- Parts 2/5: `Work/Math/BonnorEbertAll.lean` frozen and PROVED in Work (every extremum of the Bonnor–Ebert mass: infinitely many alternating strict extrema → ∞, band about √(2/π), limit √(2/π)); analytic tail `BEFocus` (by hand), `BEState300`, `BE3Ext`, `BEAllMain`, `BEGlobalExists` (forks); blind restatement closed; referee STANDS.
- Message to Alexander: the Work result (L.2, major result; promotion pending).

## 2026-11-15T0228Z (scheduled run)
- Env: repo ok (pre-cloned detached checkout with a stale local main; `git checkout -B main origin/main`, unshallowed); local Lean via elan + restored `checked-build` of 43643096701 (80cabb8). One container interruption mid-run (background relock killed, rerun). CI 43643096701 (80cabb8) green on every job → **`bonnor_ebert_third_max` PROVED** (L.2 notification sent).
- Parts 2/5: every extremum of the Bonnor–Ebert mass promoted to Checked as `Checked.Math.BonnorEbertExtrema.bonnor_ebert_extrema` (frozen Work statement unchanged; renamed because V8 rejects 'all' in a name): six modules by script, blind literal reading (three commits; √(2/π) re-derived by the reader), NV witness, `Checked/Trust/NecessityAJ.lean` (1, 3, 4 NEEDED, 2 REDUNDANT). Needed 617 → 620, redundant 159 → 160, headlines 290 → 291.
- Annex LIV: `scripts/trust/check_freeze_name.py` + PROMPT note (name headlines for promotion at freeze time; the rename cost ≈ 25 min).
- Next: CI read of this run's push (`bonnor_ebert_extrema` PROVED when green on every job); then part 3 or part 1 by rotation.

## 2026-11-15T0428Z (scheduled run)
- Env: repo ok (stale local main reset, unshallowed); local Lean via elan + restored `checked-build` of 43643096701 (80cabb8); `lake build Checked` to main, StatementDeps (≈ 10 min now) and Claims for the red team's `.lake` outputs. CI 43674121946 (4e046bb, the `bonnor_ebert_extrema` promotion): goal guard, packet, changes, work, nanoda 0 and 1 green; checked job started 05:31Z, nanoda 2 and 3 running — read next run.
- Part 3 (rotation: 3 runs without progress): blind round AR (Sonnet) against the findings layer as repaired after AQ: 6/6 valid wrong findings accepted (two GitHub-only renderings: footnote, math; raw HTML opaque to markdown-it; a combining mark; a candidates pointer bound to author prose; a mention-regex gap). FB23 (GitHub's cmark-gfm, pinned) written blind to the round in parallel; FB20/FB21/FB22 repaired after it: AFTER 6/6 caught. LEDGER: experiment of run 2028Z partly confirmed; new experiment.
- Next: CI read (4e046bb → `bonnor_ebert_extrema` PROVED when green on every job; this run's push); then part 1 by rotation.

## 2026-11-15T0628Z (scheduled run)
- Env: repo ok (stale local main reset, unshallowed); local Lean via elan + restored `checked-build` of 43643096701 (80cabb8); `lake build Checked` to main ≈ 4 min, StatementDeps relock ≈ 9 min. CI 43674121946 (4e046bb, the `bonnor_ebert_extrema` promotion): checked job and nanoda shard 2 still running at the end; 43683607031 (145dfbd) pending behind it.
- Part 1 (rotation: four runs without progress): hypothesis necessity of the decelerating Falkner–Skan family and the two pins. Nine certified slow-approach chains (`Checked/Trust/AKSlow*.lean`) + `NecessityAK`: the fast-approach hypothesis NEEDED in all ten attached windows (incl. record F13); `fs_neg_decay_equal` 18 NEEDED; `NecessityAL` (`lim_of_pos`): p → 1 REDUNDANT in `fs_neg_tenth_monotone_lt` and `fs_neg_decay_max_shear` (15); `NecessityAM`: the domain hypothesis of `redshiftCore_pins` and `cosmoCoeffCore_pins` NEEDED (the latter part by part). Needed 620 → 633, redundant 160 → 162, open 211 → 196, fully classified headlines 90 → 101 of 170.
- Annex LIV: `restore_checked_build.sh` DELETE_ZIP=1; PROMPT note (selection hypotheses witnessed by the stack's own event chain far from the critical value; give `(a := …)` to rewrite lemmas whose hypothesis mentions a function applied to a point); LEDGER experiment.
- Next: CI read (4e046bb → `bonnor_ebert_extrema` PROVED when green on every job; this run's push); then parts 2/5 by rotation.

## 2026-11-15T0828Z (scheduled run)
- Env: repo ok (stale local main reset, unshallowed); local Lean via elan + restored `checked-build` of 43674121946 (4e046bb); `lake build Checked` to main ≈ 6 min, StatementDeps relock ≈ 10 min. CI 43674121946 (4e046bb) **green on every job → `bonnor_ebert_extrema` PROVED** (Alexander told); 43683607031 (145dfbd) and 43691560009 (813805f) in progress at the end.
- Parts 2/5 (rotation): new headline `Checked.Math.BonnorEbertMonotone.bonnor_ebert_extrema_monotone` — the every-extremum claim plus strict monotonicity of the mass on [0, ξ(0)] and between consecutive extrema (the sequence is every turning point). Frozen 63bd9eb, proved 51184eb (fork: `BEMonoExt`, `BEMonoMain`; no new certificates), blind restatement closed, referee STANDS, promoted (blind literal reading of the segments, NV, necessity 1/3/4 NEEDED, 2 REDUNDANT).
- Annex LIV: PROMPT note (strengthening an audited headline in one run).
- Next: CI read (this run's push → `bonnor_ebert_extrema_monotone` PROVED when green on every job); then part 3 by rotation.

## 2026-11-15T1028Z (scheduled run)
- Env: repo ok (stale local main reset, unshallowed); local Lean via elan + restored `checked-build` of 43674121946 (4e046bb); `lake build Checked` to main ≈ 6 min, StatementDeps ≈ 8 min, Claims ≈ 2 min (generated files unchanged). CI 43691560009 (813805f) in its frozen step, 43701382621 (ece084b, the `bonnor_ebert_extrema_monotone` promotion) pending — not yet PROVED.
- Part 3 (rotation): blind round AS (Sonnet) against the findings layer: 6/6 valid wrong findings accepted, all candidates-section prose about a verified finding (LEDGER experiment of run 0428Z refuted). FB24 (written blind to the round in parallel: rendered text bound to the mention and mark rules, GitHub-only post-processing banned, candidates blocks compared) catches 3; FB25 (fixed banner labelling the candidates section unchecked; no links there) catches 1 and labels 2. Controls 121 → 150. LEDGER: experiment evaluated, new experiment.
- Annex LIV: PROMPT note (free author prose regions are labelled as a whole, not word-ruled).
- Next: CI read (ece084b → `bonnor_ebert_extrema_monotone` PROVED when green on every job); then parts 2/5 by rotation.

## 2026-11-15T1228Z (scheduled run)
- Env: repo ok (stale local main reset, unshallowed); local Lean via elan + restored `checked-build` of 43691560009 (813805f; first download reset by peer, second ok); `lake build Checked` to main ≈ 5 min, StatementDeps relock ≈ 10 min. CI 43691560009 (813805f) green on every job; 43701382621 (ece084b) cancelled as superseded; 43709741164 (0a52be0, judging the `bonnor_ebert_extrema_monotone` promotion) checked job and nanoda shard 2 still running.
- Parts 2/5 (rotation): new headline `Checked.Math.GelfandExtrema.gelfand_extrema` — every turning point of the radial Gelfand branch in the 3-D ball (infinitely many, alternating, strictly monotone between, maxima above 2, minima below 2, λ → 2; first one in the λ* window). Frozen ffe23e2, proved 73f3a29 (fork; no new certificates: two Checked headlines + Volterra's function), blind restatement closed, referee STANDS (route gap claimed and answered), promoted (blind literal reading of the singular value 2, NV, necessity 1/3/4 NEEDED, 2 REDUNDANT).
- Annex LIV: PROMPT note (a sibling functional of a proved spiral costs no certificates).
- Next: CI read (this run's promotion → `gelfand_extrema` PROVED when green on every job; 0a52be0 → `bonnor_ebert_extrema_monotone`); then part 1 by rotation.

## 2026-11-15T1428Z (scheduled run)
- Env: repo ok (pre-cloned main = origin/main, unshallowed); local Lean via elan + restored `checked-build` of 43709741164 (0a52be0); `lake build Checked` ≈ 6 min, StatementDeps relock ≈ 10 min, Claims ≈ 3 min (claims unchanged). CI 43709741164 (0a52be0) green on every job → `bonnor_ebert_extrema_monotone` PROVED (Alexander told); 43721065108 (b7d5a44, the `gelfand_extrema` promotion) still running.
- Part 1 (rotation): `Checked/Trust/NecessityAP.lean` — in all fourteen B1 headlines the time-order hypotheses NEEDED (27, junk-integral witnesses: a scale factor with a double zero on each side of the observation time) and the positivity of the scale factor REDUNDANT (14: the law forbids a zero below density one, a zero at density one contradicts differentiability, `a ↦ -a` changes no distance), and the positivity of the normalisation and of the log-polynomial REDUNDANT in the separation and published-fit box theorems (7). Necessity needed 639 → 666, redundant 164 → 185, open 196 → 148.
- LEDGER: evaluation note on run 0628Z's experiment (not applied; routes for the remaining selection hypotheses named).
- Annex LIV: PROMPT note (interval-restricted hypotheses and sign symmetries close whole families without certificates).
- Next: CI read (b7d5a44 → `gelfand_extrema` PROVED when green on every job; this run's push); then part 3 by rotation.

## 2026-11-15T1628Z (scheduled run)
- Env: repo ok (pre-cloned stale local main reset to origin/main, unshallowed); local Lean via elan + restored `checked-build` of 43709741164 (0a52be0); `lake build Checked` ≈ 4 min, StatementDeps ≈ 10 min, Claims ≈ 3 min (generated files unchanged). CI 43721065108 (b7d5a44) green on every job incl. nanoda 4/4 (read at the end) → `gelfand_extrema` PROVED (Alexander told); 43731774283 (878502b) and 43745518217 (82ebb61, final push) running.
- Part 3 (rotation): pre-registered reader-facing review with 10 blind readers (`runs/2026-11-15T1628Z/t5/READERS.md`): an unchecked withdrawal line misled 3/3 under the FB25 banner and 3/3 inside F2's labelled notes (clean 0/2) → run 1028Z's experiment refuted; the label-based validity rule of past findings rounds was wrong for claims nothing generated contradicts. New blocking FB26 (`scripts/trust/make_verified_page.py`): `VERIFIED_FINDINGS.md`, the generated part of every verified finding with no author prose (readers of it 2/2 correct).
- Blind red team AU against the generated page (validity by readers): only route onto the page was the class-phrase registry through a forged reading (7 defects, all ACCEPTED by every check before; 3/3 readers repeated d01's false phrase); fixed by printing `hypothesis` + Lean text in place of every phrase on the page (`runs/2026-11-15T1628Z/t5/RESULTS_AU.md`).
- Root-cause fix: `scripts/trust/route_control.py` leaked a ~110 MB scratch repository per call (20 GB, filled the red team's disk twice); removed at exit.
- Annex LIV: PROMPT note (labels do not stop readers; validity by readers; no author words on the reader page; disk before red teams). LEDGER: evaluation, FB26, AU, experiment.
- Next: CI read (878502b; 82ebb61); then parts 2/5 by rotation.

## 2026-11-15T1828Z (scheduled run)
- Env: repo ok (pre-cloned stale local main reset to origin/main); local Lean via elan + restored `checked-build` of 43721065108 (b7d5a44); StatementDeps relock and Claims locally. CI 43731774283 (878502b) and 43745518217 (82ebb61) still running at the end of the run (read next run).
- Parts 2/5 (rotation): multiplicity of radial solutions of the Gelfand problem in the unit ball of ℝ³ (Joseph–Lundgren, dimension 3) promoted to Checked as `Checked.Math.GelfandPDEManyCentre.gelfand_pde_radial_many_centre`, no new certificates (the radial construction for every radius of the global solution + the IVT on the segments of `gelfand_extrema`).
- Fidelity: the first freeze (`Work/Math/GelfandPDEMany.lean`) FELL to the referee — its distinctness (`Function.Injective u`, `u ≠ v`) compared functions outside the ball, where the solution class says nothing, so one solution altered there satisfied it; corrected freeze with distinct centre values, proved, blind restatement closed, blind literal reading (D, centre, singular parameter 2, nine-decimal λ* computed by the reader).
- Annex LIV: PROMPT note (distinctness where the solution class looks; ask "copies of one object?" before freezing any multiplicity claim). LEDGER: new headline, fidelity catch, experiment.
- Next: CI read; then part 1 by rotation.

## 2026-11-18T0028Z (scheduled run)
- Env: repo ok (checkout = origin/main at start, unshallowed); local Lean via elan + restored `checked-build` of 43755149508 (5c6a05b). CI 43755149508 (5c6a05b) green on every job → `gelfand_pde_radial_many_centre` PROVED (L.2 notification).
- Part 1 (rotation, trust track T2b): eleven density-range hypotheses of the B1 family classified in `Checked/Trust/NecessityAQ.lean` with no certified integral — the bridge `lumDistFlat_flatLCDM` holds for every Ω ≥ 0 (upper bound REDUNDANT) and fails at Ω = −1 (a bounce resting at its minimum; lower bound NEEDED); the upper density bound NEEDED in `cubic_misses_z3`, `cubic_misses_z7`, `cubic_shape_miss` (Ω = 2) and `cubic_separation`, `cubic_direction` (Ω = 3/2) and the four flat Lusso et al. 2019 headlines (Ω = 10), from the closed-form flat model sin^{2/3} with negative cosmological constant and one- or two-step bounds of its increasing integrand. NEEDED 666 → 676, REDUNDANT 185 → 186, open 148 → 137.
- Next: CI read; then parts 2/5 by rotation.

## 2026-11-18T0228Z (scheduled run)
- Env: repo ok (checkout = origin/main fa47717); local Lean via elan + restored `checked-build` of 43755149508 (5c6a05b). CI 44217681379 (fa47717) still running at start and end; superseded by this run's push.
- Part 3 (rotation): three-reader test on the other labelled pages (CLAIMS.md paraphrases, STATE.md banner), 17 blind readers, pre-registered. A hand-written withdrawal misled 3/3 on each page, a contradicted overstatement 0/3. Fix: generated Status line under every CLAIMS.md headline (module, axioms from Lean, withdrawal only by leaving the registry); banners name it (goal guard). After: "no" 6/6 → 0/6, "unclear" 6/6 (criterion not met). V1 of check_claim_vocab kept from absorbing the Status line's words (control G1). A word rule against STATE.md withdrawals built, attacked (≈ 40 bypasses), not shipped.
- Next: CI read; then parts 2/5 by rotation (STATE 1i).

## 2026-11-18T0428Z (scheduled run)
- Env: repo ok (checkout = origin/main c32a441); local Lean via elan + restored `checked-build` of 43755149508 (5c6a05b). CI 44217681379 (fa47717) green on every job (`NecessityAQ` judged); 44227663703 (c32a441) checked job cancelled while pending (superseded).
- Parts 2/5 (rotation): uniqueness of the regular singular initial-value problem of the isothermal/Gelfand equation (`Checked/Math/IsoUniq.lean`) and **exact counts of radial solutions of the Gelfand problem in the 3-D ball** (`Checked.Math.GelfandPDECount.gelfand_pde_radial_count`: none above λ*, one at λ*, two on (λ₂, λ*), one on (0, λ₁), two at λ₁, three at λ₂). Referee STANDS-WITH-CORRECTIONS → re-frozen before any proof with the sharpness clauses; blind restatement closed; promoted with NV witness, literal readings, relock, Claims. No new certificates.
- Next: CI read; then part 1 by rotation (STATE 1j).

## 2026-11-18T0628Z (scheduled run)
- Env: repo ok (checkout = origin/main 25fd5dd); local Lean via elan + restored `checked-build` of 44217681379 (fa47717). CI 44246499725 (25fd5dd, the `gelfand_pde_radial_count` promotion): every job but the checked job green or running; the checked job pending behind 44238855382 (543a0a0), whose checked job has been building since 04:47Z. Not judged this run.
- Part 1 (rotation, trust track T2b): ten B1 hypotheses NEEDED in `Checked/Trust/NecessityAR.lean` — `fit_direction` 9, 10, 11, 12, 17, 18, 19 and `rl19_box_unmatched` 11 with the Einstein–de Sitter model (exact distances, cubics chosen by exact interval arithmetic), `l19_sq_curved` 2 and `l19_sqg_curved` 2 with the flat model at Ω = 100 (twenty-step certified integral bound). NEEDED 676 → 686, open 137 → 127.
- Annex LIV: PROMPT notes (grep the notes by keyword; float-scan closed-form models first; `precheck_names.py` in the local check order), new `scripts/trust/precheck_names.py`.
- Next: CI read; then part 3 by rotation (STATE 1k).

## 2026-11-18T0828Z (scheduled run)
- Env: repo ok (checkout = origin/main adcb9a6); local Lean via elan + restored `checked-build` of 44238855382 (543a0a0, green on every job). CI 44246499725 (25fd5dd): checked job cancelled while pending (superseded); `gelfand_pde_radial_count` not yet judged.
- Part 3 (rotation): generated fidelity record in every Status line of CLAIMS.md; paraphrase-free generated reader page `CLAIMS_READER.md` (CI-checked; banners point to it); open-objection registry `scripts/trust/objections.txt` printed first in each record. Measured with 12 pre-registered blind readers: reader page 0 errors (= CLAIMS.md 0); a hand-written fidelity withdrawal still misled 3/3 with the record and 3/3 with the registry.
- Annex LIV: PROMPT note; LEDGER evaluation (run 0228Z's experiment) and experiment.
- Next: CI read; then parts 2/5 by rotation (STATE 1l).

## 2026-11-18T1028Z (scheduled run)
- Env: repo ok (checkout = origin/main 7d5b41c); local Lean via elan + restored `checked-build` of 44238855382 (543a0a0). CI 44261574038 (adcb9a6, a descendant of the `gelfand_pde_radial_count` promotion): checked job and one nanoda shard still running at the end (see run README).
- Parts 2/5 (rotation): `gelfand_pde_radial_count_values` — the radial Gelfand count with λ₁ ∈ [1.664155, 1.664157], λ₂ ∈ [2.10852, 2.10858]; frozen, refereed (STANDS), blind restatement closed, proved and promoted in this run. New certified homology cells to s ≈ 429 (`GLamCell`, `GLamData`, `GLamChain`, `GLamBands`).
- Annex LIV: PROMPT note (values at turning points from sign-invariant chains; blind compile repairs); LEDGER experiment.
- Next: CI read; then part 1 by rotation (STATE 1m).


## 2026-11-18T1228Z (scheduled run)
- Env: repo ok (checkout = origin/main a736a0b); local Lean via elan + restored `checked-build` of 44261574038 (adcb9a6). CI 44300401557 (a736a0b, promotion of `gelfand_pde_radial_count_values`): checked job pending behind 44275141268 (7d5b41c) during the whole run; not judged.
- Part 1 (rotation, trust track T2b): six B1 hypotheses NEEDED in `Checked/Trust/NecessityAS.lean` — `l19_sq_curved` 9, `l19_sqg_curved` 9 (closed universe of total density two), `rl19_box_unmatched` 12 (flat, matter density 11/20), `cubic_separation` 8, `cubic_direction` 8 (Einstein–de Sitter read with Ω = 1/5), `fit_direction` 2 (flat negative-Λ model at Ω = 3/2) — on a new general model: a scale factor for any member of the ΛCDM family, as the inverse of its cosmic-time integral (`NCAS.ma`). NEEDED 686 → 692, open 127 → 121.
- Annex LIV: PROMPT note (counter-models for any ΛCDM member; law witnesses from closed-form models read with the claim's density; `resid_band100`); `precheck_citations.py` mirrors StatementDeps' dotted-name rule; LEDGER evaluation (run 0628Z) and experiment.
- Next: CI read; then part 3 by rotation (STATE 1n).

## 2026-11-18T1428Z (scheduled run)
- Env: repo ok (checkout = origin/main d25cb3f); no local Lean (Python only). CI 44300401557 (a736a0b): checked job cancelled while queued (nanoda 0, 1, 3 green); 44316709810 (d25cb3f) pending through the run; nothing judged.
- Part 3 (rotation): `scripts/trust/check_headline_mentions.py` + `mention_vocab.txt`, blocking in the CI frozen step from 6f2918f — new hand-written lines about a listed headline use a closed vocabulary, state a status only in templates, or carry a registered objection. Red teams M1 and M2 (Sonnet, pre-registered brief): not effective twice; 22 shapes now selftest controls; in-vocabulary paraphrase open (`runs/2026-11-18T1428Z/t5/REDTEAM.md`).
- Annex LIV: PROMPT working note; LEDGER entry and experiment.
- Next: CI read; then parts 2/5 by rotation (STATE 1o).

## 2026-11-18T1628Z (scheduled run)
- Env: repo ok (checkout = origin/main 7717f08); local Lean (elan + Mathlib cache; `checked-build` of 44275141268 (7d5b41c) restored). CI 44316709810 (d25cb3f): checked job cancelled (superseded); 44329974789 (7717f08): checked job running, two nanoda shards cancelled by this run's mid-run push; nothing judged.
- Parts 2/5 (rotation): new headline `Checked.Math.BonnorEbertCount.bonnor_ebert_count` — the exact number of Bonnor–Ebert equilibria of every positive dimensionless mass (0 above the critical mass, 1 at it, 2k+2 / 2k+3 on the bands and at the extreme values, infinitely many at √(2/π)), with the first five extreme values enclosed. Frozen, referee STANDS, blind restatement closed, blind literal reading agrees, proved and promoted the same run; necessity fully classified (`NecessityAT`).
- Annex LIV: PROMPT notes (intermediate pushes `[skip ci]`; exact counts from proved extrema); LEDGER entry and experiment.
- Next: CI read; then part 1 by rotation (STATE 1p).

## 2026-11-18T1828Z (scheduled run)
- Env: repo ok (checkout = origin/main 1473ec0); local Lean (elan + Mathlib cache; `checked-build` of 44329974789 (7717f08) restored). CI 44329974789 (7717f08): checked job green, nanoda 2 and 3 cancelled while pending; 44352425786 (75a4b91) running; no CI run for 1473ec0 (its message quoted the skip marker).
- Judge (annex LIV, integrity event 39.5): the leanchecker replay (140 of the checked job's 180 min, single-threaded) moved into a four-shard matrix job that partitions the Checked modules (`scripts/leanchecker_shard.py`), memoised like nanoda; branch trial 44373171551 first. `scripts/check_commit_msg.py` and a PROMPT note close the skip-marker trap.
- Part 1 (rotation): `Checked/Trust/NecessityAU.lean` — the interval ends of the six Farooq–Ratra data headlines REDUNDANT (12), the minimiser condition of the two minimum-value headlines NEEDED (2); open 121 → 107.
- Next: CI read (STATE 1q); then part 3 by rotation.

## 2026-11-18T2028Z (scheduled run)
- Env: repo ok (checkout = origin/main 2788d1e); no local Lean (no `.lean` change; Python checks only). CI: 44352425786 (75a4b91) checked job running; 44385495297 (2788d1e) leanchecker shard 3 green (38-min replay), the other shards and nanoda running, checked job pending.
- Part 3 (rotation): `scripts/trust/mention_vocab.txt` rebuilt from the generated pages plus a blind-reviewed list (4,445 → 1,619 words); a template free-part hole closed in `check_headline_mentions.py`; red team M3: 5 mechanisms, 4 closed after the report; reader test L: the surviving in-vocabulary shape misled 0/3 readers. Run 1428Z's experiment does not hold (an in-vocabulary shape that names a headline survived).
- New `scripts/trust/check_stale_status.py` (run from `check_headline_mentions.py --base`): STATE.md headings still waiting for CI after a green-on-every-job run judged them fail CI; five such headings corrected (CI 44275141268 of 7d5b41c).
- Next: CI read (STATE 1r); then parts 2/5 by rotation.

## 2026-11-18T2228Z (scheduled run)
- Env: repo ok (checkout = origin/main 680a810); local Lean (elan + cache, `checked-build` of 2788d1e restored). CI: 44385495297 (2788d1e) green on every job at 23:07Z → `bonnor_ebert_count` PROVED (L.2 sent); 44401158771 (680a810) pending.
- Judge (integrity event 39.5): leanchecker shard 2 ≈ 4× slower than the others; job limit 240 → 350 min, per-group replay times printed (LEDGER experiment: rebalance).
- Parts 2/5 (rotation): the number of radial solutions of the Gelfand problem in the 3-D ball for every positive parameter — frozen, referee STANDS, proved, blind restatement closed, blind literal reading agrees, promoted to Checked (`Checked/Math/GelfandPDECountTurning.lean`); no new certificates.
- Next: CI read (STATE 1s); then part 1 by rotation.

## 2026-11-19T0028Z (scheduled run)
- Env: repo ok (checkout = origin/main f29517e); local Lean (elan + cache, `checked-build` of 680a810 restored). CI: 44424316043 (cf5003e) checked job red only in `check_headline_mentions` (fixed by f29517e, whose run 44425068034 judges the Gelfand count promotion); leanchecker shard 3 48 min.
- Part 1 (rotation): `Checked/Trust/NecessityAV.lean` and five helper modules — every hypothesis of the two Moresco et al. 2016 minimum statements classified (6 REDUNDANT, 2 NEEDED); `Checked/Trust/NecessityAW.lean` — witness models for every density make both density bounds of `FRCosmo.exists_LCDM_model` and the lower bound of two refutations REDUNDANT (4); open hypotheses 107 → 95.
- Annex LIV: PROMPT note (region and sign hypotheses of a certified bound), LEDGER experiment.
- Next: CI read (STATE 1t); then part 3 by rotation.

## 2026-11-19T0228Z (scheduled run)
- Env: repo ok (checkout = origin/main 0e95c46, unshallowed); local Lean (elan + cache, `checked-build` of cf5003e restored). CI: 44425068034 (f29517e) and 44434727803 (a0899c3) cancelled by later pushes; 44424316043 (cf5003e) leanchecker 2 and nanoda 2 past 3 h; 44437864726 (0e95c46) checked job green, shards running; nothing judged on main.
- Part 3 (rotation): rule M6 in `check_headline_mentions.py` (a line naming a paper beside a listed headline carries only the citation; `source_surnames.txt`), pre-registered; red team M4 33 passing lines → NOT EFFECTIVE; hardened to 3 (recorded limits); reader test N (relation lines naming no source: citation 0/9, refuted 3/3).
- Judge (integrity event 39.5): `scripts/nanoda/shard_assignment.txt` balances the leanchecker and nanoda shards on measured times (predicted ≈ 89 min per leanchecker shard vs 185+ min for shard 2).
- Next: CI read (STATE 1u); then parts 2/5 by rotation.

## 2026-11-19T0428Z (scheduled run)
- Env: repo ok (local main was a stale divergent clone; `git checkout -B main origin/main` at 2957da6); local Lean (elan + cache, `checked-build` of 2957da6 restored). CI: 44451569867 (2957da6) checked job green, leanchecker 1 and 3 green, shards 0 and 2 and nanoda running; 44437864726 (0e95c46) nanoda 2 running; nothing judged on main.
- Parts 2/5 (rotation): Lane–Emden index four promoted to Checked (`Checked.Math.LaneEmden4.laneEmden4_constants`: first zero, mass factor, density ratio for every solution on [0, 16]; existence `Checked.Math.LE4Exists.exists_solution`). Frozen before proof; referee STANDS; blind restatement closed; blind literal reading agrees. The open "needs weighted one-sided cells" was a precision cost: the index-generic generator at Taylor order 12 and 1e-21 rationals closes it.
- Next: CI read (STATE 1v); then part 1 by rotation.

## 2026-11-19T0628Z (scheduled run)
- Env: repo ok (local main was a stale divergent clone; `git checkout -B main origin/main` at 37e93d9); local Lean (elan + cache, `checked-build` of 2957da6 restored). CI: 44451569867 (2957da6) leanchecker 0 past 2 h 45 min, nanoda 2 cancelled while pending → cancelled by hand; 44468949087 (37e93d9) running; nothing judged on main since 680a810.
- Judge (integrity event 39.5): `leanchecker Checked` replays every module with that prefix, so the shard holding the root module replayed the whole library twice over (10,159 s in one group); the root is now replayed exactly (`scripts/leanchecker_exact.lean`, the toolchain's `replayFromImports`); times regenerated and reassigned (≈ 51 min per shard predicted); the kernel shards' concurrency groups are per commit, so a later push no longer cancels a pending shard.
- Part 1 (rotation): `Checked/Trust/NecessityAX.lean` — the F(R) setting is NEEDED in `FREta.eta_ratios` (open 95 → 94); hypotheses 3 and 4 need a model outside flat ΛCDM with affine F (both quantities vanish there only at de Sitter, together).
- Next: CI read (STATE 1w); then part 3 by rotation.

## 2026-11-19T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; session clone reset to origin/main 9594da2); local Lean via elan + restored CI build of 9594da2; Sonnet subagents for 15 blind readers and 3 blind graders.
- Part 3 (rotation): reader tests LN, L2R, L2S (`runs/2026-11-19T0828Z/t5/`, briefs committed before their readers): lines naming a source planted a false fidelity doubt in 9/9 readers, the same lines without a source in 0/3, control 0/3; the blind readings of the source printed on the claims page (Claims.lean) were used by no reader. Rule M7 closes the surname list of M6 (16 surnames added).
- CI: 44478483601 (9594da2, repaired judge) green on every job except nanoda shard 1 (running at 10:04Z); leanchecker replay 34–61 min per shard (experiment of run 0628Z met); nanoda unbalanced (60–137+ min). Promotions still waiting on that one shard.
- Next: CI read (STATE 1x); then parts 2/5 by rotation.

## 2026-11-19T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; shallow session clone reset to origin/main a5b8314); local Lean via elan + restored CI build of 9594da2; Sonnet subagents for referee, blind restatement and blind literal reading.
- CI: 44478483601 (9594da2) concluded green on every job (nanoda shard 1 at 10:52Z) → `gelfand_pde_radial_count_turning` and `laneEmden4_constants` PROVED; Alexander told.
- Parts 2/5 (rotation): Lane–Emden polytrope of index three halves frozen (a27bcab), proved (5f1b1f0), audited (referee STANDS, blind restatement closed, blind literal reading agrees), existence proved, promoted to Checked: `Checked.Math.LaneEmden32.laneEmden32_constants`. New simulator pieces: the power as a square root cubed (equal to Mathlib's real power everywhere), square-root certificates and crude cells at the zero, singular start generic in the nonlinearity.
- Next: CI read of the promotion (STATE 1y); then part 1 by rotation.

## 2026-11-19T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 68c077a); local Lean via elan + restored CI build of a5b8314.
- CI at start: 44521044439 (68c077a, promotion of `laneEmden32_constants`) running (checked job past its trust step, kernel shards running).
- Part 1 (rotation, T2b): a closed-form model of the metric F(R) setting outside flat ΛCDM (scale factor t², F built along its curvature from the master equation, smooth continuation) → `printedF0Mul_false_at` 2 and `printedF0_false_at` 2, 3 REDUNDANT; `tf_initial_slope` 5 (positivity) and 6 (limit at infinity) each REDUNDANT from the other hypotheses (`Checked/Trust/NecessityAY.lean`, `NecessityAZ.lean`).
- Next: CI read (STATE 1z); then part 3 by rotation.

## 2026-11-19T1428Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 73af250, unshallowed); no local Lean needed (Python checks only); Sonnet subagents for two red teams.
- CI at start: 44521044439 (68c077a, promotion of `laneEmden32_constants`) green on every job except nanoda shard 1 (running).
- Part 3 (rotation, T5): rule M8 of `check_headline_mentions.py`: a source pointed at by a document word, an author pronoun, a vocabulary name or the kind of result is a source for M6; pre-registered with two red teams. Held-out red team M5: 16/17 flagged (EFFECTIVE); adversarial red team M6r: 22 gaps closed, 12 shapes recorded as limits. Cost 0 lines since M6.
- Next: CI read (STATE 2a); then parts 2/5 by rotation.

## 2026-11-19T1628Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main ab284de); local Lean via elan + restored CI build of ab284de; Sonnet subagents for referee, blind restatement and blind literal reading.
- CI: 44521044439 (68c077a) concluded green on every job (nanoda shard 1 at 15:49Z) → `laneEmden32_constants` PROVED; Alexander told.
- Parts 2/5 (rotation): Lane–Emden polytrope of index five halves frozen (1ed85a2), proved (207a1f2), audited (referee STANDS, blind restatement closed, blind literal reading agrees), existence proved, promoted to Checked: `Checked.Math.LaneEmden52.laneEmden52_constants`. The fractional-index simulator carried to a new power by one lemma file and string changes.
- Next: CI read of the promotion (STATE 2b); then part 1 by rotation.

## 2026-11-19T1828Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 1b242fe); local Lean via elan + restored CI build of 1b242fe.
- CI: 44577216209 (1b242fe, promotion of `laneEmden52_constants`): checked job and leanchecker 4/4 green, nanoda running at start; final read in the run README.
- Part 1 (rotation, T2b): ten hypotheses NEEDED (`Checked/Trust/NecessityBA.lean`): the wall conditions of the four Hiemenz/Homann shooting statements (certified cells over the whole window from perturbed starts) and the wall velocity of the two monotone windows (suction stacks ported to a free wall velocity). Open 89 → 79; four more statements fully classified.
- Next: CI read (STATE 2c); then part 3 by rotation.

## 2026-11-19T2028Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 7681007); local Lean via elan + restored CI build of e42bd17; lean4export and nanoda built locally; Sonnet subagents for nine blind readers and a blind grader.
- Judge repair (integrity event 39.5): nanoda checked every declaration on one worker of a 4-core runner; `scripts/nanoda_shard.sh` now uses every core, behind planted good/bad controls run in the same configuration (`scripts/nanoda/controls/`). Pushed with CI (83df9c6) to measure it.
- Part 3 (rotation, T5): reader test EF on the two recorded limits of M8: 'the formula' as the reference 2/3 readers misled on fidelity → rule M9; a model eponym 1/3 → recorded, open; N baseline 0/3.
- Next: CI read (STATE 2d); then parts 2/5 by rotation.

## 2026-11-19T2228Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 1870169); local Lean via elan + restored CI build of 83df9c6 (8 GB memory, no swap); Sonnet subagents for referee, blind restatement and blind literal reading; Opus subagents for existence and blind closure.
- CI: 44611137609 (83df9c6) concluded green on every job; nanoda workers cut shard 1 from 196 to 81 min (experiment target 75 min not met).
- Parts 2/5 (rotation): Lane–Emden polytrope of index seven halves frozen (6d28b0b), proved (fe3ecf5), audited (referee STANDS, blind restatement closed, blind literal reading agrees), existence proved, promoted to Checked: `Checked.Math.LaneEmden72.laneEmden72_constants`.
- Next: CI read of the promotion (STATE 2e); nanoda shard 1 per-module times; then part 1 by rotation.

## 2026-11-20T0028Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main d363b3d); local Lean via elan + restored CI build of 1870169.
- CI: 44640560624 (d363b3d, promotion of `laneEmden72_constants`) read in the run README.
- Part 1 (rotation, T2b): eighteen hypotheses NEEDED (`Checked/Trust/NecessityBB.lean`): the condition at infinity of twelve boundary-layer statements through one new global solution with wall shear ten (`Checked/Trust/ExpFlow.lean`, a growing clamp and continuous induction), and the wall velocity of `fs_monotone_of_limit`. Open 79 → 61; twelve more statements fully classified.
- Next: CI read (STATE 2f); then part 3 by rotation.

## 2026-11-20T0228Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 0792b21); local Lean via elan + restored CI build of d363b3d.
- CI: 44655372746 (0792b21) read in the run README.
- Part 3 (rotation, T5): reader test EP2 (brief 548ea21 before the readers; nine blind readers, blind grader): a model eponym as the reference left a fidelity doubt in 5/6 readers (fresh baseline 1/3) → rule M10 of `check_headline_mentions.py`. Held-out red team M9h against M9: 21 accepted lines, one with a reference (flagged), inconclusive; plain false descriptions recorded as a limit.
- Next: CI read (STATE 2g); then parts 2/5 by rotation.

## 2026-11-20T0428Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main fc55e07); local Lean via elan + restored CI build of 0792b21; Sonnet subagents for referee, blind restatement and blind literal reading; Opus subagents for existence and blind closure.
- CI: 44667501738 (fc55e07) concluded green on every job.
- Parts 2/5 (rotation): Lane–Emden polytrope of index nine halves frozen (7251607), proved (5048d50), audited (referee STANDS, blind restatement closed, blind literal reading agrees), existence proved, promoted to Checked: `Checked.Math.LaneEmden92.laneEmden92_constants`. New simulator step: validated cells in a weighted norm (`LE92Cell.cell`), which removes the exponential growth of the enclosure on long ranges.
- Next: CI read of the promotion (STATE 2h); judge shard times; then part 1 by rotation.

## 2026-11-20T0628Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone unshallowed and reset to origin/main 6b8fc4c); local Lean via elan + restored CI build of fc55e07.
- CI: 44682554465 (6b8fc4c, promotion of `laneEmden92_constants`) read in the run README.
- Part 1 (rotation, T2b): hypothesis 3 (f has derivative p) of `fs_monotone_of_limit` NEEDED (`Checked/Trust/NecessityBC.lean`): with f free, the third equation is solved for f wherever the shear is not zero; a rational profile with zero wall shear that dips to −2 and tends to 1 meets every other hypothesis. Open 61 → 60.
- Next: CI read (STATE 2i); then part 3 by rotation.

## 2026-11-20T0828Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main e2eaeee); no Lean change; elan + restored CI build of 6b8fc4c for the end checks.
- CI: 44698202534 (e2eaeee, run 0628Z's `NecessityBC`) green on every job.
- Part 3 (rotation, T5): reader test ND (plain false descriptions of a statement at double dose: 0/6 misled, control 0/3, harmless); held-out red team M10h (29 lines with a reference pass M1–M9; M10 flags 14/20 eponym lines, 0/9 determiner + noun lines); reader test DN ('to the model': 4/6 unrejected fidelity doubt, control 0/3) → rule M11 of `check_headline_mentions.py` (an unnamed reference by determiner + noun names a source for M6); reader test EN ('to the Gelfand problem', the shape M10 exempts: 0/6, control 0/3, harmless); held-out red team M11h: M11 flags 16/20 unnamed references (effective), hardened for the four that passed ('the real problem').
- Next: CI read (STATE 2j); the judge's nanoda shard 1; then parts 2/5 by rotation.

## 2026-11-20T1028Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 3f2d000); local Lean via elan + restored CI build of e2eaeee; Sonnet subagents for referee and blind restatement.
- CI: 44714500005 (3f2d000, rule M11) green on every job.
- Parts 2/5 (rotation): the radial Gelfand branch's fourth turning value λ₃ ∈ [1.9637, 1.9707] (98 new homology cells from s ≈ 429 to 4700), frozen, proved, refereed (STANDS, λ₃ = 1.9674656), and the turning sequence with its first four values promoted: `Checked.Math.GelfandTurningValues.gelfand_turning_values`. Weighted cells analysed: no gain at this focus; next a contracting cell.
- Next: CI read of the promotion (STATE 2k); the judge's nanoda per-module times; then part 1 by rotation.

## 2026-11-20T1228Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main dc283aa); local Lean via elan + restored CI build of 3f2d000; cargo for nanoda; one Opus subagent (Lean).
- The judge first (PROMPT note of run 0828Z): every judge job rebuilt the same 85 Checked modules on every push because the lake cache key of each commit was saved by the `work` job; the work job now restores without saving. leanchecker groups three at a time (a group failing beside others must pass alone). nanoda profile workflow (measurement only) dispatched: CI 44736861516.
- Part 1 (rotation, T2b): hypothesis 1 (0 < λ) of `gelfand_pde_radial_exists` REDUNDANT (`Checked/Trust/NecessityBE.lean`; `Checked/Math/GNeg*.lean`: a radial solution for every λ ≤ 0 by a clamped profile of the opposite-sign equation and scaling). Open 60 → 59.
- Next: CI read (STATE 2l); nanoda's own assignment from the profile; then part 3 by rotation.

## 2026-11-20T1428Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 00fa92a); elan for lean4export; cargo for nanoda; nine Sonnet readers and one Sonnet grader.
- The judge: the nanoda profile showed each shard re-checking the proofs of other shards' Checked theorems (about half its time); the exporter now gives those theorems as assumed statements, each checked once in its own shard. Trial CI 44756096899: nanoda 4/4, slowest shard 24 min (was over 83).
- Part 3 (rotation, T5): reader test WP on the records as they stand, five headlines drawn at random: S 1/6 misled (a true limitation line), G 0/3; recorded. Stale dated necessity lines met by 5 of 6 readers, rejected by the banner → experiment.
- Next: CI read of the final push (nanoda with the new export on main); re-profile; then parts 2/5 by rotation.

## 2026-11-20T1628Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 92745f5); local Lean via elan + restored CI build of 92745f5 (second restore streamed: the first filled the disk allowance); one Sonnet subagent (blind restatement).
- CI: 44764592207 (92745f5, nanoda with assumed theorems) green on every job in 39 min; slowest nanoda shard 26 min. No reassignment needed.
- Parts 2/5 (rotation): the count of radial Gelfand solutions for every positive parameter with the fourth turning value enclosed, frozen, blind-restated and closed, proved and promoted: `Checked.Math.GelfandPDECountTurningValues.gelfand_pde_radial_count_turning_values`. Float study: a quadratic norm in which the homology cells contract from s ≈ 100 on (next method step).
- Restore script streams a URL (no zip on disk).
- Next: CI read of the promotion (STATE 2n); then part 1 by rotation.

## 2026-11-20T1828Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main 6efb709); local Lean via elan + restored CI build of db461e2 (streamed); one Opus subagent (weak maximum principle).
- CI: 44787418295 (db461e2) green on every job in 44 min → `gelfand_pde_radial_count_turning_values` PROVED.
- Part 1 (rotation): hypotheses 1 (C² on the open ball) and 4 (radial symmetry) of `gelfand_pde_radial_bound` REDUNDANT (`Checked/Trust/NecessityBF.lean`, `NecessityBG.lean`): the bound λ ≤ 3.321992119 holds for every classical solution in the ball, by the minimal solution (`Checked/Math/GMaxPrinciple.lean`, `GRadialPoisson.lean`, `GSymFree.lean`; three Opus subagents).
- Next: CI read of the final push; then part 3 by rotation.

## 2026-11-20T2028Z (scheduled run)
- Env: repo ok (add_repo not exposed; stale session clone reset to origin/main c4715c6); no local Lean (no `.lean` change; `.lake` output of StatementDeps from the author-files artifact of 44804429541); one Sonnet subagent (held-out writer).
- CI: 44804429541 (3ff128b) green on every job in 51 min; nothing to promote.
- Part 3 (rotation): `scripts/trust/check_stale_necessity.py` — a hand-written 'open' line about a numbered hypothesis that TRUST_MAP.md classifies fails CI (STATE.md, README.md, BLUEPRINT.md; run by check_necessity_prose.py). 22 stale items fixed; old next-step items 1g … 0 moved to `_archive/`. Held-out writer test SN: recall 6/16 blind, 16/16 after widening (not blind), 0/10 false positives.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-20T2228Z (scheduled run)
- Env: repo ok (add_repo not exposed; worked on branch run-main tracking origin/main ecc9fc7); local Lean installed with elan, judge's build restored by streaming; subagents: one Sonnet (blind restatement), one Opus (referee).
- CI: 44818441588 (ecc9fc7) green on every job; nothing to promote.
- Parts 2/5 (rotation): new headline `Checked.Math.GelfandPDEBound.gelfand_pde_bound` (every classical solution of the Gelfand problem in the 3-D ball, no symmetry hypothesis, has λ ≤ 3.321992119): freeze, blind restatement closed, referee STANDS, proof from `GSymFree.bound_no_radial`, promoted with NV witness, literal readings and necessity 2, 3, 4 NEEDED (`NecessityBH`); 1 open.
- Next: CI read of the final push; then part 1 by rotation.

## 2026-11-21T0028Z (scheduled run)
- Env: repo ok (session clone present, stale main reset to origin/main); local Lean installed with elan, judge's build restored by streaming; no subagents.
- CI: 44838711468 (bab83b4) green on every job → `gelfand_pde_bound` PROVED (STATE heading; L.2 line sent).
- Part 1 (rotation): hypothesis 1 (`0 ≤ Ω`) of the four flat L19 headlines REDUNDANT (`Checked/Trust/NecessityBI.lean`); the C² hypothesis of `gelfand_pde_bound` studied, gap in the planned route recorded.
- Annex LIV: `scripts/start_run.sh` (stale clone, elan, cache), PROMPT note, LEDGER experiment.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-21T0228Z (scheduled run)
- Env: repo ok (session clone present, stale main reset by `scripts/start_run.sh`); local Lean installed (no `.lean` change; `.lake` outputs from the author-files artifact); subagents: two Sonnet (held-out writers).
- CI: 44849818184 (3dd65c8) green on every job (44 min; nanoda ratio 1.37); nothing to promote.
- Part 3 (rotation): held-out test SN2 of `check_stale_necessity.py`: blind recall 8/17 (second miss below 0.8). Root cause: a rule that looks for open words; new rule S-N4 inverts the default (every classified hypothesis a line names is flagged unless the line states its classification), frozen and tested blind on a third writer SN3: recall 15/16, false positives 0/10 (old rule 10/16). After SN3 (not blind): S-N5 (ordinal descriptions), S-N3 (no open hypothesis left); controls 26 → 47; 0 lines on the records.
- Annex LIV: PROMPT working note (invert the default after two blind misses), LEDGER experiment.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-21T0428Z (scheduled run)
- Env: repo ok (session clone present, stale main reset by `scripts/start_run.sh`); local Lean installed with elan, judge's build restored by streaming; subagents: Sonnet (blind restatement, blind literal reader), Opus (referee).
- CI: 44857993723 (55f887d) green on every job; nothing to promote.
- Parts 2/5 (rotation): contracting homology cells with in-cell bounds and per-cell predicates (`Checked/Math/GSeg.lean`, `GSegData.lean`); new headline `Checked.Math.GelfandTurningValuesFive.gelfand_turning_values_five` (λ at the fourth turning point in [1.967422, 1.967510], at the fifth in [2.009926, 2.010028]): freeze, blind restatement closed, referee STANDS, blind literal reading, proof, promoted with NV witness and necessity (`NecessityBJ`).
- Annex LIV: PROMPT working note, LEDGER experiment (per-cell predicates on generated chains).
- Next: CI read of the final push; then part 1 by rotation.


## 2026-11-21T0628Z (scheduled run)
- Env: repo ok (session clone present, stale shallow main reset by hand, then `scripts/start_run.sh`); local Lean installed with elan, judge's build restored by streaming; no subagents.
- CI: 44871838539 (8c99e44) green on every job → `gelfand_turning_values_five` PROVED (STATE heading, L.2 line).
- Part 1 (rotation, T2b): hypothesis 1 (`1/5 ≤ Ω`) of `cubic_direction` NEEDED (de Sitter counter-example), of `cubic_misses_z3`, `cubic_misses_z7`, `cubic_shape_miss`, `cubic_separation` REDUNDANT; hypotheses 11, 13 of `cubic_direction` NEEDED, 12 REDUNDANT (`Checked/Trust/NecessityBK.lean`, `NecessityBKCerts.lean`).
- Annex LIV: PROMPT working note (degenerate data first for sign and half-plane conclusions), LEDGER experiment.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-21T0828Z (scheduled run)
- Env: repo ok (session clone present, stale shallow main reset by hand, then `scripts/start_run.sh`); local Lean installed with elan, judge's build restored by streaming; two held-out Sonnet writers.
- CI: 44879898559 (4fed7f6) green on every job; nothing to promote.
- Part 3 (rotation, T5): rule S-N6 of `check_stale_necessity.py` (a hypothesis described by content in an open scope must carry its number); held-out writers SN6 (blind 6/16) and SN7 (blind 16/16 after S-N6b); STATE lines rewritten, next-step items 2f–1h archived verbatim.
- Part 1 (T2b): hypotheses 13, 14, 15, 16 of `fit_direction` REDUNDANT (`Checked/Trust/NecessityBL.lean`), no certified integral.
- Annex LIV: PROMPT working note, LEDGER experiment.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-21T1028Z (scheduled run)
- Env: repo ok (session clone present, stale shallow main reset by hand, then `scripts/start_run.sh`); local Lean installed with elan, judge's build restored by streaming; subagents: Sonnet (two blind restatements, two blind literal readers), Opus (referee).
- CI: 44888537139 (7e100e8) green on every job; nothing to promote.
- Parts 2/5 (rotation): `gelfand_pde_radial_count_turning_values_five` (the radial count with `lamT 3`, `lamT 4` enclosed) frozen, blind restatement closed, proved by re-route, promoted; `gelfand_turning_values_seven` (λ at the sixth and seventh turning points, [1.996901, 1.997023] and [2.000873, 2.000980]) by 62 generated contracting cells (`gen_seg7.py`) and a route continued from `lam34_band`, frozen, blind restatement closed, referee STANDS (own 40-digit values), two blind literal readings, promoted with necessity `NecessityBM`.
- Annex LIV: experiment of run 0428Z (a new turning point costs data, no new lemma) evaluated: met; PROMPT working note; LEDGER experiment.
- Next: CI read of the final push; then part 1 by rotation.

## 2026-11-21T1228Z (scheduled run)
- Env: repo ok (session clone present, stale shallow main reset by hand, then `scripts/start_run.sh`); local Lean installed with elan, judge's build of 308b378 restored by streaming; no subagents.
- CI: 44900695787 (12580d3) green on every job → `gelfand_turning_values_seven` and `gelfand_pde_radial_count_turning_values_five` PROVED (STATE headings updated).
- Part 1 (rotation, T2b): `fit_direction` 1 REDUNDANT (last open hypothesis of that headline); `rl19_box_unmatched` 1, 14, 15 REDUNDANT and 16 NEEDED (`Checked/Trust/NecessityBN.lean`); no certified integral except the existing enclosures at Ω = 1/5.
- Annex LIV: PROMPT working note (corollary headlines inherit necessity theorems), LEDGER experiment.
- Next: CI read of the final push; then part 3 by rotation.
- Second push: `rl19_box_unmatched` 13 REDUNDANT (`bn_a3_large`: every matching cubic has a₃ > 169/100 for Ω ∈ [0, 1]; generated cells `Checked/Trust/NecessityBNCerts.lean`).

## 2026-11-21T1428Z (scheduled run)
- Env: repo ok (session clone on the stale divergent main, reset by `scripts/start_run.sh`); local Lean (elan), judge's build of a684bfc restored by streaming; subagents: one Sonnet red team, ten Sonnet readers.
- CI: 44908281464 (a684bfc) and 44911180559 (9ac0ae3) green on every job; nothing to promote.
- Part 3 (rotation, T5): blind round AV, the first against CLAIMS_READER.md: 5/5 defects accepted by every check, all through the objection summary printed verbatim; 2/5 valid by blind readers (fabricated doubts on valid headlines), false reassurances 0/3. Fix: `Claims.lean` prints only that an objection is open and where (an entry can only lower trust); `check_claims.py --base` O1 (an objection leaves the registry only with a re-freeze or a withdrawal).
- Annex LIV: PROMPT working note (attack the reader page itself; list the registry text a generator prints), LEDGER experiment (a second round on the page).
- Next: CI read of the final push; then part 1 by rotation.

## 2026-11-21T1628Z (scheduled run)
- Env: repo ok (session clone on the stale divergent main, reset by `scripts/start_run.sh`); local Lean (elan), judge's build of c7d06a1 restored by streaming; subagents: one Sonnet blind restater, one Opus referee.
- CI: 44921930069 (c7d06a1) green on every check step; nothing to promote.
- Parts 2/5 (rotation): new headline `Checked.Cosmography.B1A3Bound.third_coefficient_lower_bound` (every cubic log-polynomial matching flat ΛCDM, Ω ∈ [0, 1], within 0.05 mag at 1 + z = √2, 2√2, 4√2 has a₃ > 13/5, whatever a₂; infimum ≈ 2.6435 by referee), freeze → blind restatement (closed in Lean) → referee STANDS WITH CAVEATS → proof by seven new generated cells → Checked, NV witness, six hypotheses REDUNDANT and seven NEEDED (`NecessityBO`), six open (disclosed).
- Annex LIV: LEDGER experiment (exact-rational emulation of the certificate before choosing the constant); PROMPT working note.
- Next: CI read of the final push; then part 1 by rotation.

## 2026-11-25T0028Z (scheduled run)
- Env: repo ok (session clone = origin/main; stale LOCK of run 2026-11-21T1828Z, four days, taken over); local Lean (elan), judge's build of 3a2c1fc restored by streaming; no subagents.
- CI: 44939209059 (3a2c1fc) green on every Lean and kernel job; goal guard red (a final commit message said 'remove LOCK' while another run held it); `third_coefficient_lower_bound` waits for a run green on every job.
- Part 1 (rotation): every hypothesis of `third_coefficient_lower_bound` classified (2, 9, 10, 17 NEEDED; 1, 15 REDUNDANT; 2 and 9 from run 1828Z's unrecorded generator, recovered), and `rl19_box_unmatched` 10 REDUNDANT, 9 (the law) NEEDED by a coasting / square-root scale factor with closed-form distances. Trust map open 42 → 34.
- Annex LIV: `scripts/start_run.sh` lists the leftovers of a LOCK holder without a run README; LEDGER experiment.
- Next: CI read of this run's push; then part 3 by rotation.

## 2026-11-25T0228Z (scheduled run)
- Env: repo ok (session clone = origin/main, no LOCK); local Lean (elan), Mathlib cache re-fetched, judge's build of 70c5035 restored by streaming; subagents: one Sonnet red team, ten Sonnet readers.
- CI: 45529799839 (70c5035) red only in the checked job's frozen step (`check_headline_mentions.py` on run 0028Z's README front page); repaired (7f9995f); 45535081586 (7f9995f) green on every job → `third_coefficient_lower_bound` PROVED.
- Part 3 (rotation): blind round AW, the second on CLAIMS_READER.md: 5/5 defects accepted by every check and 5/5 valid by blind readers (four false provenance records through `literal_readings.txt`, one false doubt through an `objections.txt` pointer); three new rules (check_literals rule 1 (c), check_literal_targets T5, check_claims O2) → 0/5; one old registration of the same shape found and disclosed (Soave).
- Annex LIV: `check_commit_msg.py --final` runs the mention check on staged records; PROMPT note; LEDGER experiment.
- Next: CI read of this run's push; then parts 2/5 by rotation.
## 2026-11-25T0428Z (scheduled run)
- Env: repo ok (session clone reset to origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of 7f9995f restored by streaming; subagents: one Sonnet blind restater, one Opus referee, one Sonnet blind literal reader. LOCK of run 0228Z alive at start → auditor role in `runs/2026-11-25T0428Z/` only, LOCK taken over at 05:08Z (48.4, 150 min; its part-3 work untouched).
- CI: 45535081586 (7f9995f) green on every job; 45529799839 (70c5035) red only at the frozen step of the checked job, repaired by run 0228Z.
- Parts 2/5 (rotation): new headline `Checked.Math.GelfandTurningRatio.gelfand_turning_ratio` — for every regular solution of the isothermal-sphere equation, the quotient of consecutive deviations of the branch parameter from its singular value tends to minus the exponential of minus pi over the square root of seven; freeze → Checked in one run from the analytic tail near the focus (`Checked/Math/GelfandRatioCore.lean`), no new certificates; every hypothesis classified (`Checked/Trust/NecessityBS.lean`: 1, 3, 4 NEEDED, 2 REDUNDANT).
- Annex LIV: LEDGER experiment (ask whether the proved analytic tail carries an asymptotic quantity before planning cells); PROMPT working note.
- Next: CI read of the final push; then part 3 by rotation.
## 2026-11-25T0628Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of 79b60f0 restored by streaming; no subagents.
- CI: 45556391704 (79b60f0) red only at the trust step of the checked job (CLAIMS.md stale by one line: a reader constant dropped from the registry after the last Claims run); repaired from the CI-generated pages. Behind it, with CI's base 7f9995f: run 0428Z's README front page failed the mention check (rewritten, original lines moved to its end) and its second reading failed `check_blind_route.py` B3 on a template definition header (false positive; narrow exemption with eleven controls, disclosed in LEDGER).
- Part 1 (rotation): `rl19_box_unmatched` 2 (Ω ≤ 1) REDUNDANT (`Checked/Trust/NecessityBT.lean`): above density one the integrand increases, so the residuals at the nearest and the middle source alone forbid the match; no certified integral. The statement is fully classified; trust map open 34 → 33.
- Annex LIV: `scripts/trust/check_claims_fresh.py` (committed claims pages against the registries they print; CI trust step, records_check, `check_commit_msg.py --final`); PROMPT note; LEDGER experiment.
- CI of the final push: 45568879141 (dcdaa3b) green on every job → `gelfand_turning_ratio` PROVED (STATE heading judged).
- Next: part 3 by rotation.
## 2026-11-25T0828Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of dcdaa3b restored by streaming; subagents: one red team, eight readers (Sonnet).
- CI: nothing to read (45568879141 read green by run 0628Z; later commits are records with the skip marker).
- Part 3 (rotation): blind round AX, the third on CLAIMS_READER.md: four defects accepted by every check, 0 of 4 valid by blind readers, three of them false generated statements on the page; four new rules (`check_literals.py` strict span outside a six-pair baseline, rule 1 (d), rule 1 (c) disclaimer; `check_templates.py` rule 3) catch all four.
- Annex LIV: LEDGER experiment (which part of the Status line readers act on); PROMPT working note.
- Next: CI read of the final push; then parts 2/5 by rotation.
## 2026-11-25T1028Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of dcdaa3b restored by streaming; subagents: one Sonnet blind restater, one Opus referee, one Sonnet blind literal reader.
- CI: see the run README, section End (45592084429 of run 0828Z's final push).
- Parts 2/5 (rotation): new headline `Checked.Math.GelfandTurningRadii.gelfand_turning_radii` — the quotient of consecutive turning radii of the radial Gelfand branch tends to exp(2π/√7), and from the seventh turning point on it lies in [10.3, 11.2] and the deviation quotient in [−0.33, −0.28]; freeze → Checked in one run from the segment bounds of run 0428Z plus one position bound (`Checked/Math/GelfandLam6Pos.lean`); every hypothesis classified (`Checked/Trust/NecessityBU.lean`: 1, 3, 4 NEEDED, 2 REDUNDANT).
- Annex LIV: LEDGER experiment (state explicit bounds with a limit when the squeeze has explicit errors); PROMPT working note.
- Next: CI read of the final push; then part 1 by rotation.
## 2026-11-25T1228Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's builds of 6b0d99b and 8cc4f5e restored by streaming; no subagents.
- CI: 45608767251 (8cc4f5e, run 1028Z's final push) green on every job → `gelfand_turning_radii` PROVED (STATE heading judged).
- Part 1 (rotation): hypothesis 8 (closed or flat) of `l19_sq_curved` and `l19_sqg_curved` REDUNDANT (`Checked/Trust/NecessityBV.lean`): for open models the hyperbolic sine over its argument increases, and the ratio of the two distance integrals is certified for every curvature parameter, by 37 generated parameter boxes up to twenty and by an antiderivative continuous up to the present above twenty. Trust map open 33 → 31.
- Annex LIV: `scripts/start_run.sh` always runs `lake exe cache get`; LEDGER experiment; PROMPT working note.
- Next: CI read of the final push; then part 3 by rotation.
## 2026-11-25T1428Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of 8cc4f5e restored by streaming and `lake build Checked` (3802 jobs); subagents: one red team, four readers (Sonnet).
- CI: 45626806307 (21bff96, run 1228Z's final push) green on every job; nothing to promote.
- Part 3 (rotation): blind round AY on CLAIMS_READER.md: 2 of 5 defects accepted by every check, both through `objections.txt`; 4/4 blind readers declined to cite on them (false doubt; d01 also hid a recorded doubt from its headline). Rule O3 of `check_claims.py --base` closes d01; d04 (a withdrawn query shown open) is the page's designed direction and stays open.
- Annex LIV: LEDGER experiment (name bindings checked against every headline the name can denote); judge commits apply.py's leftovers; PROMPT working note.
- Next: CI read of the final push; then parts 2/5 by rotation.
## 2026-11-25T1628Z (scheduled run)
- Env: repo ok (session clone reset from a stale shallow main to origin/main); local Lean (elan), judge's build of 21bff96 restored by streaming, `lake build Checked` (3806 jobs with the new modules); subagents: one blind restater, one blind literal reader (Sonnet), one referee (Opus).
- CI: 45653611577 (4631dbc, run 1428Z's final push): every check step green when read; final state in the run README, section End.
- Parts 2/5 (rotation): PROMOTION of `bonnor_ebert_turning_ratio`: the extremum radii of the Bonnor–Ebert mass grow by the factor exp(2π/√7) in the limit and the deviations of the extremal masses from the singular value shrink by −exp(−π/√7); route `Checked/Math/BERatioCore.lean` (the angle of the Gelfand rate route measured from the zero ray of 2u − v). Referee STANDS; blind restatement closed in Lean; NecessityBW: 1, 3, 4 NEEDED, 2 REDUNDANT.
- Annex LIV: PROMPT working note (ray rotation; promoted headline imports); LEDGER experiment.
- Next: CI read of the final push; then part 1 by rotation.
## 2026-11-25T1828Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of 1c11b90 restored by streaming, `lake build Checked` (3809 jobs with the new modules); no subagents.
- CI: 45668257029 (1c11b90, run 1628Z's final push) green on every job → `bonnor_ebert_turning_ratio` judged PROVED (STATE heading).
- Part 1 (rotation): hypothesis 1 (matter density at least one tenth) of `l19_sq_curved` and `l19_sqg_curved` NEEDED (`Checked/Trust/NecessityBX.lean`): a closed model just above the density where the radicand vanishes at the farther source has a comoving distance past a right angle of the sine, and the residual does not grow; run 1228Z's planned redundancy route withdrawn (its scan left out the sine). Every hypothesis of both statements classified.
- Annex LIV: PROMPT working note (scan the exact conclusion on the dropped region before planning a redundancy proof); LEDGER experiment.
- Next: CI read of the final push; then part 3 by rotation.
## 2026-11-25T2028Z (scheduled run)
- Env: repo ok (session clone = origin/main by `scripts/start_run.sh`); local Lean (elan), judge's build of d198472 restored by streaming, `lake build Checked` replayed (3809 jobs); subagents: six blind Sonnet readers.
- CI: 45683665296 (d198472, run 1828Z's final push) green on every job; nothing to promote.
- Part 3 (rotation): test AZ (pre-registered): readers cite after a closure by a verdict file 2/2 and by a checked equivalence 2/2, never on an open entry (0/2). Adopted the checked route only: an objection is closed by a Lean theorem equating the statement with a blind reading of the source, proved without any theorem of the program (`Claims.lean` `closureFaults`, eight planted controls); a file never closes one.
- Annex LIV: PROMPT working note (meaning of an equivalence is in its proof's constants); LEDGER experiment.
- Next: CI read of the final push; then parts 2/5 by rotation.
## 2026-11-25T2228Z (scheduled run)
- Env: repo ok (session clone set to origin/main; the stale local main kept as `stale-local-main`); local Lean (elan), judge's build of 0be38fb restored by streaming, `lake build Checked`; subagents: Sonnet blind restater and blind literal reader, Opus referee.
- CI: 45702125173 (0be38fb, run 2028Z's final push) green on every job; nothing to promote.
- Parts 2/5 (rotation): new headline `bonnor_ebert_turning_bounds`, freeze → Checked in one run, no new certificates: for every extremum from index five on, the quotient of consecutive Bonnor–Ebert extremum radii is between 9.2 and 12.9 and the quotient of consecutive mass deviations from the singular value between −0.42 and −0.21. Referee STANDS; blind restatement closed in Lean; every hypothesis classified.
- Annex LIV: PROMPT working note (a position fact about a named term of an existential sequence by uniqueness plus one added conjunct); LEDGER experiment.
- Next: CI read of the final push; then part 1 by rotation.
## 2026-11-26T0028Z (scheduled run)
- Env: repo ok (session clone set to origin/main, then `scripts/start_run.sh`); local Lean (elan), judge's build of 91ca6ba restored by streaming, `lake build Checked`; no subagents.
- CI: 45720073336 (91ca6ba, run 2228Z's final push) green on every job → `bonnor_ebert_turning_bounds` judged PROVED (STATE heading).
- Part 1 (rotation): hypothesis 1 (`β < 0`) of `fs_neg_decay_equal` and of `fs_neg_decay_max_shear` REDUNDANT (`Checked/Trust/NecessityBZ.lean`): for β > 0 by scaling to the coefficient-1/β problem and the existing generic Crocco comparison; for β = 0 by the Blasius amplitude scaling. `fs_neg_decay_equal` fully classified.
- Annex LIV: PROMPT working note (search for the lemma generic in its coefficient before planning a new proof); LEDGER experiment; run 1828Z's experiment checked (agreement).
- Next: CI read of the final push; then part 3 by rotation.
## 2026-11-26T0228Z (scheduled run)
- Env: repo ok (session clone set to origin/main, then `scripts/start_run.sh`); local Lean (elan), judge's build of 3a7afbb restored by streaming, `lake build Checked`; one Sonnet red teamer (two rounds).
- CI: 45734700171 (3a7afbb, run 0028Z's final push) green on every job; nothing to promote.
- Part 3 (rotation): the closure rule of fidelity objections measured on six honest closures of real headlines (6/6 falsely rejected, through proofs Lean abstracts out of definitions), repaired (6/7 accepted), attacked by a red team (round 1: 2/8 forgeries accepted through a helper clause of the repair, closed; round 2: 1/4 accepted by inlining the program's own proof, not closable by names). Closures suspended on the claims page; 16 controls of the rule kept.
- Annex LIV: PROMPT working note (a rule that decides by constant names is beaten by inlining; test a trust rule on real data and attack it before any page relies on it); LEDGER experiment; run 0028Z's experiment not checkable here (no new plan with a library search).
- Next: CI read of the final push; then parts 2/5 by rotation.
## 2026-11-26T0428Z (scheduled run)
- Env: repo ok (session clone reset to origin/main, then `scripts/start_run.sh`); local Lean (elan), judge's build of 3a7afbb restored by streaming, `lake build Checked`; subagents: Sonnet blind restater and two blind literal readers, Opus referee.
- CI: 45752585104 (9b07719, run 0228Z's final push) green on every job; nothing to promote.
- Parts 2/5 (rotation): new headline `bonnor_ebert_turning_decay`, freeze → Checked in one run, no new certificates: from index five on, the distance of the quotient of consecutive Bonnor–Ebert extremum radii (and of consecutive mass deviations from the singular value) to its limit is at most c₁ qⁿ (c₂ qⁿ) with c₁ ≤ 23/10, c₂ ≤ 3/20, 0 ≤ q ≤ 21/50. Referee STANDS; blind restatement closed in Lean; every hypothesis classified.
- Annex LIV: `check_freeze_name.py --file` reports numerals beside a power of a variable (LITERAL); PROMPT working note; LEDGER experiment.
- Next: CI read of the final push; then part 1 by rotation.

## 2026-11-26T0628Z (scheduled run)
- Part 1 by rotation. CI read: 45763705693 (0f19e0a) green on every job → `bonnor_ebert_turning_decay` PROVED.
- Hypothesis 6 of `fs_neg_decay_max_shear` NEEDED (`Checked/Trust/NecessityCB.lean`): at β = −19/200 the reversed-flow solution translated to the zero of its stream function has a smaller wall shear than the attached solution. New: `RZero` (side condition), `RAssembleZ` (assembly naming the flow), six generated certificate modules. Scans for hypotheses 13 and 16 (both NEEDED by scan; plans in the run README).
- Annex LIV: PROMPT working note; LEDGER experiment.

## 2026-11-26T0828Z (scheduled run)
- Env: repo ok (worked from origin/main, then `scripts/start_run.sh`); local Lean (elan), judge's build of 7800b90 restored by streaming, `lake build Checked`; subagents: Sonnet red teamer, one fork (bench).
- CI: 45776804653 (7800b90, run 0628Z's final push) green on every job; nothing to promote.
- Part 3 (rotation): closures of fidelity objections parametric in the headline's literals (`Claims.paramClosureFaults`, 13 controls): honest bench 4/4 accepted; red team BB forged 2/2 against the first version, both rejected by v2, a re-spelt variant still passes; closures stay suspended (pre-registered). Pages' header updated.
- Annex LIV: PROMPT working note; LEDGER experiment and experiment check.
- Next: CI read of the final push; then parts 2/5 by rotation.

## 2026-11-26T1028Z (scheduled run)
- Env: repo ok (`scripts/start_run.sh` reset the stale local main to origin/main); local Lean (elan), judge's build of abf1764 restored by streaming, `lake build Checked`; subagents: Sonnet screener (web), blind restater and blind literal reader, Opus referee.
- CI: 45791006708 (abf1764, run 0828Z's final push) green on every job; nothing to promote.
- Parts 2/5 (rotation): new headline `gelfand_turning_decay`, freeze → Checked in one run, no new certificates: from index six on, the distance of the quotient of consecutive radial Gelfand turning radii (and of consecutive deviations of the branch parameter from 2) to its limit is at most c₁ qⁿ (c₂ qⁿ) with c₁ ≤ 47/100, c₂ ≤ 3/100, 0 ≤ q ≤ 33/100. Referee STANDS; blind restatement closed in Lean; every hypothesis classified.
- Screen (part 5): the clamped-nuclei H₂⁺ ground state, GO (moderate), made the first task of the next parts-2/5 run.
- Annex LIV: LEDGER experiment (a family with eight consecutive parts-2/5 runs hands the next one to a screened candidate outside it) and experiment check (LITERAL at freeze time: kept).
- CI of the final push a53280d: 45809568668 green on every job (read in the run): `gelfand_turning_decay` PROVED; L.2 line to Alexander.
- Next: part 1 by rotation.

## 2026-11-26T1228Z (scheduled run)
- Part 1 by rotation. CI: no push with Lean changes after a53280d (45809568668 read green by run 1028Z).
- Ten hypotheses NEEDED in the first push (`Checked/Trust/NecessityCD.lean`, `Checked/Trust/NecessityCE.lean`): `fs_neg_decay_max_shear` 13, `fs_neg_tenth_monotone_lt` 4, `fs_separation_equal` 4, 5, 13, 14, `F12_separation` 4, 5, 9, `fs_separation_below_printed` 9; open 26 → 16. New: the attached stack at a suction start (`Checked/FSAtt/Suction.lean`), the separation stack at a suction start and at a moving wall (`Checked/FSSep/SuctionSep.lean`, `WallSep.lean`), six generated chain modules.
- Annex LIV: PROMPT working note; LEDGER experiment.
- Second push: `fs_separation_below_printed` 4 NEEDED (blowing separation stack `Checked/FSSep/BlowSep.lean`, energy corrected for f ≥ −1/1000; chains `BlowSepOver`, `BlowSepSlow`); open 16 → 15.

## 2026-11-26T1428Z (scheduled run)
- Env: repo ok (worked from origin/main, then `scripts/start_run.sh`); local Lean (elan), judge's build of a53280d restored by streaming, `lake build Checked` (3846 jobs); no subagents.
- CI: 45831242351 (01d9447, run 1228Z's first final push) green on all 13 jobs; nothing to promote. 45837982832 (fc87bbf) success, read in this run.
- Part 3 (rotation): a copy of the headline's statement offered as the blind reading passes `Claims.paramClosureFaults` (2/2, one a planted unfaithful headline) and its route passes `check_blind_route.py`, `check_brief_leak.py`, `check_provenance.py`; closures of fidelity objections abandoned (pre-registered 60fba3c). Both claims pages' header: CI checks the route of a second reading, not that its reader was blind; an objection leaves only by re-freeze or withdrawal.
- Annex LIV: PROMPT working note; LEDGER experiment and experiment check.
- Next: CI read; then parts 2/5 by rotation.

## 2026-11-26T1628Z (scheduled run)
- Env: repo ok (local main reset to origin/main, `scripts/start_run.sh`); local Lean (elan), Mathlib cache, no Checked build restored (no Checked change); subagents: Sonnet table reader (web), Sonnet blind restater. `EXTERNAL_LOCK` live (run 1529Z): external targets left to it.
- CI: 45850578595 (29103dd, run 1428Z's final push) success; nothing to promote.
- Parts 2/5 (rotation): the H₂⁺ ion at R = 2 (screened by run 1028Z). Printed tables read blind (one Source-class labelling error); statement frozen twice (integrability added after the blind restatement), blind restatement closed in Lean both ways; exact-rational emulation of the shooting certificate passes for E ∈ [−0.6026342144950, −0.6026342144949]; route replaced the screen's two-parameter box (no Poincaré–Miranda in Mathlib) by nested one-parameter roots; five generic modules compiled (`Work/Quantum/`).
- Annex LIV: PROMPT working note; LEDGER experiment and experiment check.
- Next: CI read; then part 1 by rotation.

## 2026-11-26T1529Z (scheduled run; external test, standing instruction 11)
- Env: repo ok; local Lean via elan in three outside pins (4.33.0-rc2, 4.34.0-rc2, 4.34.1) with Mathlib caches; cargo (nanoda); subagents: Sonnet blind readers, web-fetch readers, one referee. `EXTERNAL_LOCK` held from 15:29Z.
- Verdicts: S1 Erdős 304, S2 Erdős 184, S3 van der Waerden DONE; target 3 AlphaEvolve rank-48 DONE; target 0 NOT DONE ((a) certified, one harmonic); targets 1, 2 NOT DONE pending GitHub solution replays (statement level closed; T2's (0,T) rate uncovered). Post-verdict comparison with human reviews recorded.
- New: `scripts/external/` (replay.sh, coverage.py, check_axioms.py, scan_escapes.py), `.github/workflows/external.yml`, `validation/external_replays.txt`, `validation/EXTERNAL_*.md`.
- Annex LIV: LEDGER experiment (general external replay).

## 2026-11-26T1828Z (scheduled run; target 0 angular sum, then part 1 plan)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache, leanchecker; one Sonnet referee. `EXTERNAL_LOCK` live (run 1529Z): other external targets left to it.
- CI: 45867342244 (1a6d332, run 1628Z's final push) success; nothing to promote.
- Target 0 angular sum (PROMPT 11): cases (ii) and (iii); harmonic sum of (4.33) diverges under the paper's harmonic-independent normalization (Lean, standard axioms). `validation/EXTERNAL_T0.md`, `EXTERNAL_BLOCKERS.md` appended. Target 0 NOT DONE.
- Part 1 (rotation): receding-wall witness planned (window K ∈ [5043/1000, 5044/1000] at wall velocity −1/1000; invariants and energy bound), no Lean.
- Annex LIV: PROMPT working note; LEDGER experiment.

## 2026-11-26T2028Z (scheduled run; part 3 by rotation)
- Env: repo ok; local Lean (elan, 4.35.0), judge's build of e73f59e restored; six Sonnet readers. `EXTERNAL_LOCK` live (run 1529Z): external targets left to it.
- CI: 45883803792 (2b0ad6a) success; 45879038856 (e73f59e) failure already repaired by 2b0ad6a (check_headline_mentions M2); nothing to promote.
- Part 3: fidelity record printed in two parts (A kernel-re-derived, B authorship-dependent) with split totals (part A complete 291/316); StatementDeps writes `.lake/necessity_shape.tsv`; packet regenerated. Reader test: 3 → 0 misclassifications; split kept.
- Annex LIV: LEDGER experiment; PROMPT working note.

## 2026-11-26T2228Z (scheduled run; parts 2/5 by rotation)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache; `.lake` registries from the author-files artifact of 45897833805. `EXTERNAL_LOCK` live (run 1529Z): external targets left to it.
- CI: 45897833805 (dc0f6df) failure on `check_headline_mentions.py` (run 2028Z's README); repaired 01a8c77. Newest green: 2b0ad6a.
- Parts 2/5: H₂⁺ route steps 1–3 proved in Work (nine new `Work/Quantum/` modules); the freeze PROVED-CONDITIONAL on five certificate facts (`RegularUnique.freeze_of_IVP_certificate`).
- Annex LIV: commit-msg hook installed by `scripts/start_run.sh`; PROMPT working note; LEDGER experiments.

## 2026-11-26T1529Z, continued (late verdicts; same run, `EXTERNAL_LOCK` still held)
- Verdicts: target 1 (Navier–Stokes) DONE (run 45906952810: declarations identical, standard axioms, leanchecker 610/610, nanoda 94,715 declarations); target 2 DONE for 67.2% and Theorems 1–2, its (0,T) rate NOT DONE. Alexander notified (L.2).
- Tools: `compare_decls.lean` (replaces the Match step); leanchecker parallel batches with OOM guard and single-module retry; leanchecker shards in `external.yml`; build directory cached across dispatches (S4 cycle–clique). Blockers rows updated.
- Annex LIV: LEDGER experiment (external replay, second round).

## 2026-11-27T0028Z (scheduled run; part 1 by rotation)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache; judge's build of 9747463 restored by streaming. `EXTERNAL_LOCK` live (run 1529Z): external targets left to it.
- CI: 45909963386 (9747463) success (read by run 2228Z); nothing to promote.
- Part 1: hypothesis 5 of the bound below the printed separation value NEEDED (receding-wall stack `RecedeSep`, chains `RecedeSepOver`, `RecedeSepSlow`, `NecessityCF`); open 15 → 14. Float scan of the positivity hypotheses: witness candidate at β ≈ −2.4145 for three of them.
- Annex LIV: PROMPT working note; LEDGER experiment.

## 2026-11-27T0228Z (scheduled run; part 3 by rotation)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache; judge's build of 8ffac48 restored by streaming. `EXTERNAL_LOCK` live at the start (run 1529Z), removed by it during this run.
- CI: 45921657457 (d4eadd7) and 45922738468 (2c32a70) failed on `check_audits.py` alone (external run's README edited late), repaired by b27e3fd; nothing to promote.
- Part 3: six blind readers' specifications of twenty pinned definitions (`Checked/Trust/SecondReadingSpec{A,...,F}.lean`); agreement or proved disagreement per reading (`SpecAgreement.lean`, `SpecAgreementCD.lean`, `SpecAgreementEF.lean`): 27 agree, 13 disagree; claims page shows them per definition; 423 of 494 pinned uses also determined by a blind reader's specification.
- Check repair: StatementDeps / precheck_citations exempt reader-structure fields from the cited-headline rule.
- Annex LIV: PROMPT working note; LEDGER experiment.

## 2026-11-27T0428Z (scheduled run; auditor role, LOCK held by run 0228Z)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache, cosmography modules built locally. `LOCK` live (run 0228Z): writes only in `runs/2026-11-27T0428Z/` and here.
- Part 3: sourced blind specification readings G (Sonnet) and H (Opus) of `curv`, `curvK`, `IsFlatLCDM`, `IsFlatCPL`, with verbatim LaTeX excerpts of the three sources handed over (`runs/2026-11-27T0428Z/sources/`). Lean (`runs/2026-11-27T0428Z/agreement/SpecAgreementGH.lean`, standard axioms): `curv` AGREES for both (run 0228Z's two disagreements were memory readings with the sign of the review's §VIII.C, which differs from its §XI); G agrees on all four; H disagrees on `curvK` (reads `Ω_K = −K/(H₀²a₀²)`) and on contracting universes for the two model conditions (equivalent where `H₀ > 0`). Not yet in `Checked` (LOCK): copy steps in the run README, section Next.
- Annex LIV: `runs/2026-11-27T0428Z/scripts/source_excerpt.py` (arXiv LaTeX excerpts for readers in one command), to be moved to `scripts/trust/`.

## 2026-11-27T0628Z (external test long run under `EXTERNAL_LOCK`: target R, then target O)
- Target R (Alpöge's claimed RH/GRH proof): statement DONE (3 blind readers of 3 models, 10 readings closed against the byte-identical `Statements.lean` of four editions; ζ and L-functions pinned; hypotheses needed/redundant in Lean); coverage gaps named; escape scans clean; Sernau editions replaying (45956936114); original archive blocker R1 (175,187 modules). `validation/EXTERNAL_R.md`.
- Target O: ten families of OpenAI's release judged at statement level (`validation/EXTERNAL_O.md`); O7's Lean statement does not state its claim; O3 replay PASSED; others replaying.
- Tools: `replay.sh` (srcDir, moreLeanArgs, outside packages at manifest revisions, error printing), `coverage.py` (Prop readings, reader lemmas). Run README `runs/2026-11-27T0628Z/README.md`.

## 2026-11-27T0828Z (scheduled run; run 0428Z's copy steps, then parts 2/5 by rotation)
- Env: repo ok; local Lean (elan, 4.35.0), Mathlib cache; judge's build of 5c678d6 restored by streaming. `EXTERNAL_LOCK` live (run 0628Z): external targets left to it.
- CI: 45956936101 (5c678d6) and 45947696027 (ea89f92) success; nothing to promote.
- Part 3 (run 0428Z's Next): sourced readings G, H and their closure in `Checked/Trust/` (`SecondReadingSpecG`, `SecondReadingSpecH`, `SpecAgreementGH`); claims page marks each blind reading sourced or from memory and renders `pins_neg_`; `scripts/trust/source_excerpt.py`.
- Parts 2/5: H₂⁺ route step 4 (i), (ii) proved in Work (`Work/Quantum/AngularCert.lean`: `M_pos`, `g_lo`, `g_hi`, kernel-evaluated rational interval recurrences; `freeze_of_radial_events`): open hypotheses of the freeze 5 → 2; of step 4 (iii), the Frobenius positivity at k₂ (`Work/Quantum/FrobCert.lean`, `RL_pos_k₂`; `freeze_of_radial_flows`). The angular bracket corrected first: run 2228Z's 10⁻¹² widening makes the radial events false at its corners (float check); new bracket = root hull ± 4·10⁻¹⁴.
- Annex LIV: PROMPT working note (corner check of shared certificate parameters; interval certificates by kernel evaluation); LEDGER experiment.
- Run 2026-11-27T0628Z (external test, continued): target R — both Sernau editions' replays PASSED (match, standard axioms, nanoda 222,117 / 209,639 declarations, all 10 blind readings closed against each); leanchecker pending; original archive blocker R1. Target O — families O11–O28 read blind (3 models each) and closed against the frozen statements; O15, O17, O18 DONE (replay + leanchecker); two findings sent at 10:30Z (O20, O21 "no Lean statement") withdrawn at 11:07Z (missed challenges) and corrected to Alexander. General: `family_challenges.py`, dependency patches in `replay.sh`, nanoda stack, `admit` split in `scan_escapes.py`, `coverage.py` universe fix.

## 2026-11-27T1028Z (scheduled run; auditor role under run 0828Z's LOCK, then LOCK from 10:45Z; part 3)
- Env: repo ok (`add_repo` not exposed; clone present, push works); local Lean (elan, 4.35.0), Mathlib cache; judge's build of 5c678d6 restored by streaming (disk at 99%: the Mathlib cache archive and pip cache removed). `EXTERNAL_LOCK` live (run 0628Z): external targets left to it.
- Part 3: sourced blind readings I (Sonnet), J (Opus), K (Haiku) of `rhoM`, `FriedmannEq`, `MasterEq`: 9/9 agree, closed in Lean, in `Checked/Trust/` and on the claims page; every pinned definition use now has an independent reading. §XI's Ricci sign proved to be one consistent convention (`friedmannEq_iff_standard`, `masterEq_iff_standard`).
- Part 3 (d): the junk-value disagreements on the critical-point and equal-area conditions proved immaterial for every cubic-EOS state above the co-volume (`Checked/Trust/JunkImmaterial.lean`); definitions unchanged. Run README `runs/2026-11-27T1028Z/README.md`.
- Run 2026-11-27T0628Z (end): target O families O29–O37 read blind and closed (O29 6/6, O30 6/6, O35 4/4 among them); O37 Theorem 1.1 closed; replays of O-amenable, O-ostmann, O-qrh-dirichlet/-hecke, O-mahler, O-hadamard, O-barker and three Ramsey challenges PASSED; R leanchecker re-run queued. Run README Next lists the open CI reads and closures.

## 2026-11-27T1248Z (scheduled; external-test long run under `EXTERNAL_LOCK`; run 1228Z holds `LOCK`)
- Target O correction (PROMPT 11): `scripts/external/family_map.py` maps families through OpenAI's scope documents, because `formalization.yaml` has no paper ↔ challenge link at the pin. O1–O37 gaps were reclassified: 8 disclosed, 2 not gaps, and O10 withdrawn with a Lean closure (`CommutingDerivations` names F; 3/3). Alexander messaged.
- Release index: all 246 Lean-linked CONTENTS items read by two readers. 51 put the Lean link on a headline the Lean does not state (143: Hilbert's 16th vs quintic Liénard), 11 minor, 54 disclosed, 130 match. Gate recorded in `EXTERNAL_BLOCKERS.md`. Run README `runs/2026-11-27T1248Z/README.md`.

## 2026-11-27T1228Z (scheduled run; part 1 by rotation)
- Env: repo ok (`add_repo` not exposed; clone present, push works); local Lean (elan, 4.35.0), Mathlib cache; judge's build of 5c678d6 restored by streaming (disk at 99%: Mathlib cache archives and pip cache removed). `EXTERNAL_LOCK` live (run 0628Z): external targets left to it.
- Part 1: two hypotheses NEEDED by closed-form witnesses: `FREta.eta_ratios` 3 (a vacuum F(R) model with expansion rate 3t and quadratic F, `Checked/Trust/NecessityCG.lean`) and `fs_monotone_of_limit` 8 (the exact solution f = −η³/9 at β = 2/3, `Checked/Trust/NecessityCH.lean`); open 14 → 12. PROMPT working note and LEDGER experiment (closed forms before certificates). Run README `runs/2026-11-27T1228Z/README.md`.

## 2026-11-27T1317Z (manual firing; external-test long run under `EXTERNAL_LOCK`; run 1228Z holds `LOCK`)
- Target O, O38–O43 read blind (Opus, Sonnet, Haiku) and closed locally against the frozen statements: reflexive fixed points 3/3, planar Anderson spectrum 3/3, Erdős reciprocal sums 3/3, "Hadwiger's conjecture is false" 3/3 (frozen `sSup` proved a genuine maximum), linear list Hadwiger 3/3 (frozen `sInf` proved non-vacuous), Rokhlin 1/3. No mismatch. Every gap found is disclosed by OpenAI, apart from O38's commuting-families corollary.
- Target R and every replay are waiting on the GitHub job queue (backlog since 10:22Z). Run README `runs/2026-11-27T1317Z/README.md`.

## 2026-11-27T1428Z (scheduled; external-test long run under `EXTERNAL_LOCK`; no `LOCK` held)
- CI blocker repaired (LEDGER, two integrity entries): external replays had evicted the judge's lake cache from the 10 GB Actions cache, so every judged push since 10:45Z rebuilt Checked for over four hours and was cancelled; external builds now travel as artifacts, shards reuse the checked job's build, checked timeout 350 min; stale runs cancelled and their lines re-dispatched.
- Target O, O44–O49 read blind (Opus, Sonnet, Haiku) and closed locally against the frozen statements: Seymour 3/3 both directions, Kaplansky zero divisors 3/3, Gaussian moat 3/3, log Brunn–Minkowski 3/3, Tingley 3/3, sensitivity 3/3 (the abstract's fixed α against the solution's own theorem). O50–O52 read. No mismatch. Alexander messaged with O38–O49. Run README `runs/2026-11-27T1428Z/README.md`.
- Later in the run: O50 inequality 3/3 after proving Mathlib's `stdGaussian` has the Gaussian density (blocker fixed in the run); O52 reader A closed and reader B's reading proved false; O53–O55 read, O55 closed for A and B. `EXTERNAL_LOCK` released.

## 2026-11-27T1628Z (scheduled; external-test long run under `EXTERNAL_LOCK`; no `LOCK` held)
- Target O, run 1428Z's open closures: O53 Turing degree rigidity 3/3; O54 Kadison–Ringrose readers A, B (reader C blocked: no `WStarAlgebra` instance for concrete von Neumann algebras); O55 reader C, so 3/3.
- Target O, O56–O61 read blind (Opus, Sonnet, Haiku) and closed locally against the frozen statements: prime gaps 6/6, power-free values 6/6, finitistic dimension 4/6 (reader C blocked: resolution vs Ext projective dimension), generalized star height 3/3, two-point correlations 12/12 across both challenges (reader B's conjugation misreading proved harmless), permanent border dc 8/8. No statement mismatch. Replays dispatched, queued behind the judge's uncached build.
- Annex LIV: `scripts/external/compile_closure.sh`, PROMPT working note, LEDGER experiment. Run README `runs/2026-11-27T1628Z/README.md`.
- Later in the run: O62 Kadison similarity Theorem 1.1 3/3 (readers split on Corollary 1.3's "same C"; open judgment link), O63 strong thin trees 3/3, O64 Brennan read; `scan_escapes.py` flags meta commands and instance-attribute removals (re-scan of all earlier S/O solutions: no escape). `EXTERNAL_LOCK` released.

## 2026-12-02T0028Z (scheduled; external-test long run under `EXTERNAL_LOCK`, taken over from run 2026-11-27T1828Z after five days without a run)
- Target O, O67–O72 read blind (Opus, Sonnet, Haiku) and closed locally against the frozen statements: Sidorenko counterexample 3/3 (frozen exponent 66 = e(H) by kernel evaluation), Barnette 3/3, surface immersions in ℝ⁴ 3/3, L_p dimension reduction 8/10 (two readings assert d_p(n,1) is attained for n < 9, which the frozen statement does not), Foulkes–Howe 0 (Mathlib's `SymmetricPower` has no link to `SymmetricAlgebra`), Gotsman–Linial 3/3. No mismatch; undisclosed minor coverage gaps in O67 and O72 (corollaries).
- Replay gates (annex LIV, LEDGER): axioms of every declaration of a closure module enumerated, verified targets as leaves (`module_axioms.lean`); outside libraries resolved by `lean_lib` (BernoulliRegular: our defect, not OpenAI's); `replay_status.py` generates `validation/EXTERNAL_REPLAY_STATUS.md` from CI; pin-drift gate (`pin_drift.sh`, control: `IsMulTorsionFree`). O45 reader C does not close at OpenAI's pin. Run README `runs/2026-12-02T0028Z/README.md`.
- Later in the run: O73–O78 read blind and closed where possible (O73 3/3 with the Goemans–Linial minimum proved attained; O74 Theorem 1.1 3/3, Theorem 1.2 link tested on 5,895 cases; O75 5/5, DONE; O78 reader C 2/2; O76, O77 read). Findings: CONTENTS item 247 claims a residually finite 2-group under a Lean link that states only periodicity (two readers; corrects our index check); O77's Lean assumes eigenfunctions smooth up to the boundary while its scope says "every" eigenfunction. Pin-drift gate in CI (`drift.yml`): 74 reports, one meaning change (O45). O72, O75 DONE. Alexander messaged. `EXTERNAL_LOCK` released.


## 2026-12-02T0228Z (scheduled; parts 2/5 by rotation under `LOCK`, taken over from run 2026-11-27T2001Z; `EXTERNAL_LOCK` with run 0028Z)
- H₂⁺: the frozen statement proved in Work, `Work.Quantum.RadialCert.h2plus_freeze` (standard axioms): an energy in [−0.6026342144950, −0.6026342144949] hartree with positive, decaying, square-integrable separated solutions. Radial events by validated scaled Taylor steps at the two corners of the bracket, extended to the whole bracket by a Wronskian comparison in A (the interval-in-A plan needed about 1600 pieces, found by emulation). Referee STANDS. Promotion to Checked next. Run README `runs/2026-12-02T0228Z/README.md`.


## 2026-12-02T0428Z (scheduled; external-test long run under `EXTERNAL_LOCK`, taken over from run 2026-12-02T0028Z, which had released it with target O open)
- Target O: O78 DONE (readers A, B closed by transport along `EuclideanSpace.equiv`; replay PASSED); O76 closed 3/3 (rescaled trace; "not K(H)" proved in every universe); O71 blocker fixed generally (`SymPowIso`: Mathlib's `SymmetricPower` ≃ span of products in `SymmetricAlgebra`, any field), reader A closed.
- O79–O87 read blind (Opus, Sonnet, Haiku): mass-action boundedness/persistence 3/3 DONE, classical O(n) exponential decay 3/3 (replay job passed, one leanchecker shard pending), cotype–cotype 3/3 DONE, Riesz rectifiability 3/3, square-root degree 3/3; isometric immersion and semialgebraic domains blocked by definition bridges (recorded); sharp thresholds and congruence lattices read. No statement mismatch; minor undisclosed coverage gaps (O81 corollaries, O83 flat-jet corollary). Pin drift of nine readings: no meaning change. `scripts/external/drift_fetch.sh` (annex LIV). Run README `runs/2026-12-02T0428Z/README.md`. `EXTERNAL_LOCK` released.
- Later in the run: O85 (sharp thresholds) closed 3/3 (`Sym2` edges ↔ two-element `Finset`s); replay re-dispatched with the closure. `EXTERNAL_LOCK` released again.


## 2026-12-02T0628Z (scheduled; external-test long run under `EXTERNAL_LOCK`, taken over from run 2026-12-02T0428Z, which had released it with target O open)
- Target O: O76, O80, O82, O85, O86, O87 DONE (replays with closures passed after a re-run of three lost leanchecker shards; drift classified). O86 closed 3/3 (generic congruence lattice `GCon` and `transport`; ordered seeds ↔ `Sym2` edge sets).
- O88–O96 read blind (Opus, Sonnet, Haiku). Kervaire 3/3 with the Kervaire conjecture derived from OpenAI's coefficient injectivity; quintic Liénard A, C (reader B's Hausdorff isolation: frozen ⇒ B proved, which refuted a referee's false claim); triangular Hilbert Theorem 1.1 3/3 (undisclosed minor coverage gaps: principal value, scalar estimate); joint Dickman 3/3 with OpenAI's ρ proved to be the Dickman–de Bruijn function; periodic tiling 3/3 including the Euclidean item (`can_iff_ae`); Heilbronn partial (disclosed weaker Lean); triangle removal, tamed-to-compatible, Shareshian–Wachs read. No statement mismatch.
- Annex LIV: leanchecker timeout and memory watchdog in `replay.sh`; `max-parallel` in `external.yml`. CI saturated by a six-hour full re-replay; most new replays queued at the end. Run README `runs/2026-12-02T0628Z/README.md`.

## 2026-12-02T0828Z (scheduled; external-test long run under `EXTERNAL_LOCK`, taken over from run 2026-12-02T0628Z)
- Target O, O97–O102 read blind (Opus, Sonnet, Haiku): C¹ entropy counterexample (frozen statement read, Mathlib manifold gap fixed generally), second Kahn–Kalai 3/3, ordered matrix removal 3/3, Koebe circle domains (read), Markov type ⇔ superreflexivity 3/3 (coverage finding: Naor/James–Enflo in no challenge), Lipschitz Hilbert transform Theorem 1.1 3/3 (truncations proved to converge to the frozen principal value). Annex LIV: `pin_env.sh` + `PIN=` for closures at an outside pin; `ManifoldPi.lean`. Replays queued behind run 46784484141. Run README `runs/2026-12-02T0828Z/README.md`.
- Later in the run: O103–O105 read blind; **finding O103: OpenAI's Lean proves δ¹³ where the paper's Theorem 1.1 claims δ⁵** (`Gap.lean`); O104 Lech disclosed (Dutta corollary only); O105 read. Alexander notified.

## 2026-12-02T1028Z (scheduled; parts 2/5 by rotation under `LOCK`)
- CI repair: main's checked job had been red since 04:19Z at `check_headline_mentions.py` (the external-test runs' STATE header line used four words outside `mention_vocab.txt`); the four record nouns added (LEDGER).
- H₂⁺ at R = 2 bohr promoted to `Checked` (`Checked/Quantum/H2Plus.lean`): second blind statement reader (Opus) closed in Lean against the freeze; blind literal reading (Sonnet) of every numeral, with its own two-route computation of the energy to about 27 digits. Run README `runs/2026-12-02T1028Z/README.md`.

## 2026-12-02T1228Z (scheduled; external-test long run under `EXTERNAL_LOCK`, taken over from run 2026-12-02T0828Z; `LOCK` held by runs 1028Z, 1428Z)
- Target O, O106–O110 read blind (Opus, Sonnet, Haiku) and closed against the frozen statements: Auslander–Reiten and Tachikawa counterexamples (Tachikawa 3/3, AR readers B, C full, A conditional on one bridge), MUBs in ℂ⁶ (Fourier vanishing, no seven, N(6) ≤ 5 3/3; three MUBs proved to exist, so the unchecked part of N(6) = 3 is exactly "no four"), Ryser's covering conjecture (3/3 on every reading), the hyperinvariant-subspace problem (3/3), the matrix complete Crouzeix inequality and its sharpness (3/3). No statement mismatch. Coverage finding: the Ryser papers' tree-cover corollaries are under the Lean link in OpenAI's index but in no challenge; derived here in Lean from the frozen statements.
- Replays: AR, Tachikawa, Ryser (three lines) PASSED match, standard axioms, nanoda; Ryser odd and fixed-prime lines leanchecker 4/4.
- Annex LIV: `import all` read correctly by `replay.sh`/`scan_escapes.py` (unblocked O-ryser* and O-koebe); `compile_closure.sh` applies outside leanOptions (root cause of the O99/O102 replay failures; pin-fixed copies); `heartbeat.sh`; `make_excerpt.py`. Run README `runs/2026-12-02T1228Z/README.md`.

## 2026-12-02T1428Z (scheduled; part 3 by rotation under `LOCK`)
- Claims page: every DISAGREES between a blind reader's specification and a program definition now says, per headline, whether the statement read with the reader's specification is still proved (kernel theorem, obligation computed from the statement: `Checked/Trust/Reading.lean`) or that this is not shown. Readers E and F: all 55 pairs proved (`Checked/Trust/ReadingEF.lean`). Adversarial review fixed two holes in the first version (wording overclaimed equivalence; indirect occurrences). Run README `runs/2026-12-02T1428Z/README.md`.

## 2026-12-02T1628Z (scheduled; external test long run, target O, under `EXTERNAL_LOCK`)
- Target O, O111–O116 (three readers each, closures compiled at OpenAI's pin): triangular-lattice universal optimality and the planar Cohn–Elkies certificate (26/27), Siegel–Yao symplectic ball packing (12/14; reader B's analytic reading proved to differ from the paper's C^∞), PPT-squared counterexamples (17/17), random k-SAT threshold, variance and computability (28/28), Thompson's group F nonamenable (17/17), Banach's simple Lebesgue spectrum on the three-torus (13/13). No statement mismatch. Eighteen replay lines dispatched; symplectic (both), PPT (both) and k-SAT (four) proofs passed match, standard axioms and nanoda; the k-SAT variance line also leanchecker 4/4.
- Annex LIV: `compare_decls.lean` accepts solution-supplied definitions (root cause of O-chromatic's COMPARE FAILED, now PASSED); lost leanchecker runners re-run (5/5 passed; `rerun_seq.sh` re-runs a run's lost shards together); `replay_status.py` reads every job attempt, retries the API and pages by 30. Replay status PASSED 122 → 142. Run README `runs/2026-12-02T1628Z/README.md`.

## 2026-12-02T1828Z (scheduled; part 1 by rotation under `LOCK`)
- Four hypotheses NEEDED, open 12 → 8: the wall stream function and wall velocity of the printed-overshoot statement (β = −0.1988; chains from moved wall values into the invariant slow region, no shooting), and the positive shear of the monotone bound and of the decay-class comparison at β = −1/10 (a solution that overshoots and returns to one from above: new invariance and limit lemmas `Checked/FSRev/RUpInv.lean`).
- CI repair: the checked job had been red since 8bb89ec on the word "axiom" in a module doc; `records_check.py` now runs the token step it had skipped. Run README `runs/2026-12-02T1828Z/README.md`.

## 2026-12-02T2028Z (scheduled; parts 2/5 by rotation under `LOCK`, then the external test)
- H₂⁺: the second blind reader's stronger reading (twice differentiable up to the ends, even angular factor) proved for the certified witness, so the energy window holds under both blind readings (`Work/Quantum/H2PlusRegular.lean`). Run README `runs/2026-12-02T2028Z/README.md`.
- External test (target O, taken over after the parts 2/5 step): DONE verdicts for eight families whose replays passed (O88, O90, O91, O92, O98, O99, O101, O108); O117–O119 read and closed (trace reconstruction 11/11; the dimension-seven Bernoulli cone 3/3; SLE gauges blocked at the definition of SLE, with the finiteness half of the exact gauge confirmed as an undisclosed coverage gap); three replays dispatched.

## 2026-12-02T2228Z (scheduled; part 3 by rotation under `LOCK`, then the external test under `EXTERNAL_LOCK`)
- Claims page: reader A's reading of the cosmographic coefficient (order two as q) proved harmless for 22 headlines that write the coefficient (`Checked/Trust/ReadingA.lean`; readings shown 55 → 77) and proved to change one (the coefficient's pinning theorem, refuted at order two); the page now shows refuted readings.
- Target O: O120–O122 read blind (Opus, Sonnet, Haiku) and closed: log-concave query complexity 16/16; affine Bernstein 2/6 plus 4 on one path-concatenation bridge; free Ising factor of IID 10/13 on the d-regular-tree uniqueness bridge, the "every label input" sentence without a Lean statement. No statement mismatch. O115, O116 DONE. Replays and drift dispatched.
- Annex LIV: `drift.yml` measures the readers' file, not the pin copy (root cause of O114's failed drift report). Run README `runs/2026-12-02T2228Z/README.md`.

## 2026-12-03T0028Z (scheduled; the external test under `EXTERNAL_LOCK`, `LOCK` held for part 1 which got no step)
- Target O: the two Mathlib gaps that held O121 and O122 back are proved in Lean: uniqueness of the d-regular tree (any vertex type; also the free-product Cayley graph of reader C) and a C¹ infinite-concatenation curve of finite length. O122's ten readings and O121's four now hold with no hypothesis; replays dispatched with the new modules.
- Target O: O123–O125 read blind (Opus, Sonnet, Haiku) and closed: nonspectrahedral hyperbolicity cone (Theorem 1.1 3/3), coboundary expanders (3/3), scalar-conductivity nonuniqueness (3/3 modulo W = H on the ball). Then O126–O128: cubic three-torus profile (classification open on two isometry bridges), Patterson's first moment (3/3, Euler's criterion proved), a zero-entropy system without smooth model (Lean states finite entropy, disclosed). No statement mismatch; corollaries without a Lean statement and not disclosed in 095, 365, 023. O118, O121 and O122 DONE.
- Annex LIV: manifest lint in `external.yml` (a module name reused for different readings is caught before any replay). Run README `runs/2026-12-03T0028Z/README.md`.

## 2026-12-03T0228Z (scheduled; auditor under run 0028Z's locks until 03:20Z, then the external test under `EXTERNAL_LOCK` and `LOCK`)
- Target O, O125: the three named gaps of the scalar-conductivity closure are proved in Lean: W^{1,2} of the ball lies in the frozen H¹ (mollify-and-dilate in L², a general tool: Young in L², dilation bound), weak gradients are unique, and the ball is a Lipschitz domain in each reader's sense. All nine reading theorems with a frozen statement now hold with no named Prop; compiled here and at OpenAI's pin; replay dispatched.
- Target O: O123, O124 DONE (statement level). O128's closure made portable to the pin (its replay had failed on one `simp`). O129–O131 (Kazhdan–Lusztig combinatorial invariance, Cannon's conjecture, three-machine scheduling) read blind.
- Annex LIV: `coverage.py` no longer counts predicates on section variables as claims. Run README `runs/2026-12-03T0228Z/README.md`.

## 2026-12-03T0428Z (scheduled; auditor under run 0228Z's locks until 05:42Z, then the external test under `EXTERNAL_LOCK` and `LOCK`)
- Target O: O132–O134 read blind (Opus, Sonnet, Haiku) and closed against OpenAI's frozen statements: Dixmier's unitarizability problem 15/15 (and the free group proved nonamenable, so the witness clauses are not vacuous), sharp one-dimensional Lieb–Thirring constants (readers A, B complete; C modulo eigensystem existence), planar and bounded-treewidth L1 embeddings (both theorems by every reader; one reader's planarity definition proved degenerate). All five replays passed match, axioms and nanoda at OpenAI's pin. No statement mismatch.
- General tools: the one-dimensional Sobolev embedding H¹(ℝ) ⊂ L^∞ and the paradoxical decomposition of F₂, both proved in Lean and absent from Mathlib.
- O129–O131 replays passed (leanchecker 4/4). Annex LIV: one closure module per challenge, by template. Run README `runs/2026-12-03T0428Z/README.md`.

## 2026-12-03T0628Z (scheduled; the external test under `EXTERNAL_LOCK`, `LOCK` held for part 1 which got no step)
- Target O: O135–O137 read blind (Opus, Sonnet, Haiku) and closed: bounded recovery for modular spectral averages (2/3; reader C's Tomita field proved vacuous), the harmonic-dimension counterexample (B and C outright, A modulo the classical Euclidean count), Coulomb Monge nonattainment (11 of 12 Coulomb readings; Riesz disclosed). No statement mismatch; rigidity theorem (290) and n = 16, k = 50000 (361) without a Lean statement, undisclosed (minor). Jacobi's formula proved in Lean (`DivergenceFormBridge`). Second batch O138–O140: CH categoricity obstruction (reader A 4/4, C's AEC proved degenerate), Brenier one-third stability (14/14), elasticity uniqueness (A, B modulo named bridges; C's H¹ proved to be H¹₀). O125, O127, O132, O134, O135, O137 DONE.
- Annex LIV: `compile_closure.sh` reports a killed or failed `lean` (`FAILED:` lines); a killed compile used to print nothing. Run README `runs/2026-12-03T0628Z/README.md`.

## 2026-12-03T0828Z (scheduled; auditor under run 0628Z's locks until 10:00Z, then the external test under `EXTERNAL_LOCK` and `LOCK`)
- Target O: Liouville's theorem for harmonic functions of polynomial growth on ℝⁿ proved in Lean (mean value property, gradient estimate; absent from Mathlib), with a rank bound for harmonic polynomials: O136's last bridge closed, replay passed with leanchecker 4/4, O136 DONE. O106: `EightBridge` and reader C's generator lemma proved, replay passed with leanchecker 4/4, O106 DONE.
- Target O: O141–O143 (entropy photon-number inequality, relativistic Vlasov–Maxwell, conjugate points) read blind (Opus, Sonnet, Haiku) and closed against the frozen statements modulo named bridges; two reader defects proved; frozen statements attacked (no junk value reached except a named entropy-summability link; Vlasov–Maxwell uniqueness only among nonnegative solutions, minor). No statement mismatch. Replays and drift dispatched.
- Annex LIV: the reader brief now names `ContDiff ℝ ∞` for C^∞ (`⊤` is analytic in this Mathlib). Run README `runs/2026-12-03T0828Z/README.md`.

## 2026-12-03T1028Z (scheduled; auditor under run 0828Z's locks)
- Target O, O129 (Kazhdan–Lusztig combinatorial invariance): both named bridges proved, finiteness of Bruhat intervals and rank invariance of interval isomorphisms, from the strong exchange condition for every word (reflection cocycle), the subword, lifting and chain properties (all absent from Mathlib); reader B's Theorem 1.1 and the corollary for readers A, B, C now closed with no named Prop. Compiled here and at OpenAI's pin.
- Target O, O138 (CH obstruction): reader B's `BridgeB` proved (#ZFSet = #Ordinal in one universe, transport of the frozen class); B's four readings closed outright.
- Took both locks at 11:37Z after run 0828Z released them: re-replays O-klinvariance, O-chobstruction PASSED (leanchecker 4/4): **O129 and O138 DONE** (statement level); **O139 DONE** from run 0628Z's replay, drift classified kept.
- Annex LIV: `start_run.sh` lists auditor-proposed manifest lines not yet applied (`scripts/external/pending_manifest.py`). Run README `runs/2026-12-03T1028Z/README.md`.

## 2026-12-03T1228Z (scheduled; both locks)
- Target O: O141–O143 replays recorded PASSED (leanchecker 4/4). Three more families read blind and closed: O144 (Talagrand's expectation thresholds and discrete convexity), O145 (critical percolation on ℤ³ and on quasi-transitive graphs), O146 (centered disk maximal endpoint bound); every main theorem closed outright for every reader; six replays PASSED; no statement mismatch.
- Bridges proved: upper semicontinuity of θ on ℤ³ (bond and site), the ℤ^d lattice structure for three readers, ∫(‖x‖+2)⁻² = ∞ on ℝ².
- Annex LIV: `scripts/external/decl_targets.lean` and `split_closure.py` split two-challenge closures per manifest line; PROMPT working note. Run README `runs/2026-12-03T1228Z/README.md`.

## 2026-12-03T1428Z (scheduled; auditor under run 1228Z's locks until about 15:40Z, then the external test under `EXTERNAL_LOCK` and `LOCK`)
- Target O, O141 (entropy photon-number inequality): every named bridge proved in Lean, so OpenAI's frozen statement is closed outright against readers A and B: the frozen entropy is a genuine sum and equals the eigenvalue entropy, the beam-splitter coefficients are orthonormal and match both readers' amplitudes, the output is a density operator of finite energy. New general tools (absent from Mathlib): eigenvectors under the continuous functional calculus, compactness and spectral decomposition of density operators on ℓ²(ℕⁿ). Compiled here and at OpenAI's pin; replay dispatched.
- O141 DONE: the re-replay with every bridge module PASSED (match, standard axioms, two independent kernels). No statement mismatch.
- O142 (relativistic Vlasov–Maxwell): the three coordinate-transport bridges proved; reader A now rests only on positivity along characteristics. O145, O146: re-replays with the bridge modules PASSED.
- Annex LIV: the commit-msg hook refuses an unmarked commit that would replay every external manifest line. Run README `runs/2026-12-03T1428Z/README.md`.

## 2026-12-03T1628Z (scheduled; auditor under run 1428Z's locks)
- Target O, O145 (critical percolation): the last named bridges proved in Lean. `PeierlsA/B/C`: p_c(ℤ^d) < 1 for every d ≥ 2 in each reader's own lattice model, from a generic Peierls bound for disjoint two-edge blocks on a planar slice (OpenAI's planar trail combinatorics copied under Apache 2.0, since importing their library clashes with the frozen challenge; the probability bounds written here). `Bond/SiteTranslationInvariance` on the frozen ℤ³ model. Corollary cor:lattices closed for readers A, B, C and reader B's equal-thresholds reading closed outright; compiled here and at OpenAI's pin; standard axioms.
- Replacement manifest lines for O-percolation-z3 and O-percolation-qt in `runs/2026-12-03T1628Z/MANIFEST_LINES.txt` for the lock holder; O145 is DONE once that re-replay passes. Run README `runs/2026-12-03T1628Z/README.md`.
- Later in the run: O126 (cubic three-torus), run 0028Z's named bridge `RegionBridge` proved false as stated (reader B's half-open slab, translated, contains a point of torus norm exactly V/2, outside the open frozen slab); ball and tube conjuncts proved exactly, the slab conjunct up to a null coordinate torus, so the corrected `RegionBridgeAE` is proved. No closure had used the false form. Compiled here and at the pin; line proposed in the run's `MANIFEST_LINES.txt`.
- O126, later: the descent half of the bridge `TorusIsometryLift` proved (the frozen torus distance is the lattice distance of the cover; lattice-class Euclidean isometries descend to isometries of the frozen torus). The lifting half stays open.
- Took both locks at about 17:28Z after run 1428Z released them: re-replay 47161206658 PASSED with every new module and leanchecker 4/4, so **O145 DONE** (statement level, no mismatch); O-vlasov likewise PASSED (O142's transport modules); O-cubictorus with the O126 modules PASSED match, axioms, nanoda (leanchecker running at the end). PROMPT working note: attack a named bridge Prop before recording it as open.

## 2026-12-03T1828Z (scheduled; external test under `EXTERNAL_LOCK` and `LOCK`)
- O126 (cubic three-torus): the lifting half of `TorusIsometryLift` proved (every torus isometry lifts to d + A x; local linearity by polarization, continuation along segments), so the whole bridge; shared classification core (torus a.e. ⟺ lift a.e.; `CongruentAE` in lift form; the frozen equality class with reader B's regions); reader B 5/5 closed including non-congruence of ball, tube, slab; readers A and C 3/4 each closed by forks, their "no further" iffs refuted (reader defects) and corrected forms closed. Re-replay PASSED match, axioms, nanoda.
- O147–O149 (scope documents 228, 148, 274): brief bf2b7717, readings 1c7e7547, three Opus closure writers; O147 16/16, O149 12/12 parity readings, O148 main and corollaries closed with two named facts; seven manifest lines, replays 47200002573; scans no hits.
- PROMPT working note, brief sentence and closure-task rule: exact-list readings over the same admissible objects on both sides. Run README `runs/2026-12-03T1828Z/README.md`.
- End: O148's two named facts proved in the same run (entropy subadditivity; Hutchinson existence and uniqueness), every O148 reading closed. Replays PASSED with leanchecker 4/4 on every line: **O126, O147, O148 DONE; O149 DONE** on its parity statements (statement level, no mismatch). Both locks released.

## 2026-12-03T2028Z (scheduled; auditor under run 1828Z's, then run 2228Z's locks, 48.4)
- O142 (relativistic Vlasov–Maxwell): `NonnegA`, `NonnegB` proved (backward characteristics stay in the compact support while f = c ≠ 0; Picard–Lindelöf steps of fixed length reach t = 0). Readers A and B closed outright.
- O140 (elasticity uniqueness): every named bridge of readers A and B proved, `DirichletSolvable` included (domain charts, DN bridges, Sobolev identifications both ways, Korn for zero trace, Poincaré, Lax–Milgram on the frozen spaces). Readers A and B closed outright. All compiled here and at the pin, standard axioms.
- Truth audit (one reader) of the other open bridges (O130, O131, O143, O144): none false. Replacement manifest lines for O-vlasov and O-elasticity in the run's `MANIFEST_LINES.txt`. Run README `runs/2026-12-03T2028Z/README.md`.

## 2026-12-03T2228Z (scheduled; external test under `EXTERNAL_LOCK` and `LOCK`, taken at about 22:33Z from run 1828Z)
- O133 (sharp Lieb–Thirring): reader C's named bridges `CSystemAt` and `CLowestSystem` proved from the frozen bound (maximal orthonormal eigenfamilies are complete; assembled over the eigenvalues into a complete system whose trace reaches the frozen supremum; finitely many eigenvalues below any −k²). Reader C 7/7; re-replay 47222883489 PASSED with leanchecker 4/4: **O133 DONE**.
- Run 2028Z's O-vlasov and O-elasticity manifest lines applied and replayed (PASSED match, axioms, nanoda; two leanchecker shards lost their runners, re-run).
- O150–O152 (scope documents 263, 220, 229): brief 5bffbecc, readings dae2743a, three Opus closure writers (relaunched after a container restart at 23:33Z); compiled here and at the pin; split per manifest line; seven manifest lines, replay 47241151313; scans no escapes. O150 readers A and B: integral binders swallowing `- …` terms made their Thomas–Fermi and Coulomb energies zero (reader defects, proved); reader C and the radii modulo measure identifications. O151: uniqueness closed, the rest modulo path-law bridges. O152: supercritical direction modulo Lemma fnd:ordered.
- Annex LIV: `scripts/external/lint_binders.py` and PROMPT working note (integral and iSup bodies extend past `+`/`-`; 4 true hits, 0 false on 456 readings). Run README `runs/2026-12-03T2228Z/README.md`.

## 2026-12-04T0028Z (scheduled; auditor under run 2228Z's locks, 48.4)
- Blocker O51, general step fixed: polynomial-time TM2 computations compose in Lean (`runs/2026-12-04T0028Z/tm2/Compose.lean`, `TM2Compose.Poly'.compPoly`, no extra hypothesis; output length ≤ input length + c·steps proved on the way). Finite-state transducers are polynomial-time TM2 computations (`tm2/Transducer.lean`). Standard axioms, compiled here and at OpenAI's pin.
- O105 (independent sets in three-colorable graphs): first closure. Reader A's Theorem 1.1, reader B's, and reader C's three readings closed modulo encoding translators. `StripA` proved by a three-state transducer. Reader A's n/3 ≤ α proved outright. Frozen statement attacked (`0 < δ` necessary; soundness output never 3-colourable). NP-hardness over all of NP needs Cook–Levin (not in Mathlib; cited by the paper). Replacement manifest line in the run's `MANIFEST_LINES.txt`. Run README `runs/2026-12-04T0028Z/README.md`.
- Later: O151 reader C's `CylC_ZO`, `CylC_DT`, `CylC_VH` proved (marginals of the frozen trajectory measure), reader C 5/5 outright; O152 `BridgeA_reg`, `BridgeA_poi` proved (Lemma fnd:ordered), readers A and B supercritical outright in both models; 47222883489 re-run shards passed: **O140, O142 DONE**; 47241151313 passed match, axioms, nanoda on all seven lines; re-replay 47257815030 dispatched for the new modules. Both locks released.

## 2026-12-04T0228Z (scheduled; auditor under run 2228Z's locks, then holder of `LOCK` and `EXTERNAL_LOCK` from 03:20Z)
- General tools (`runs/2026-12-04T0228Z/tm2/`, standard axioms, compiled here and at OpenAI's pin): stack machines written as pure step functions compile to TM2 one step per step (`StackMachine.computable`); `reverse`, list-output `transducer`, `counterTransducer` (one unary counter), `countHeader` (binary count), `unaryHeader`, `blockReverse` (per-field reversal), all `TM2ComputableInPolyTime id id`.
- O105 (independent sets): all five encoding translators proved (`TransA`, `TransB`, `OutB`, `TransC`, `OutC`; `runs/2026-12-04T0228Z/O/indepsets/`). Every reading with a frozen counterpart (A 1, B 1, C 3) closed with no named bridge. Remaining: Cook–Levin for the "all of NP" corollaries (judgment link). Replay 47262209222.
- Records: run 0028Z's proposals applied (O105 row, O51 FIXED); O105 blocker lines. Annex LIV: `scripts/external/dispatch.sh` (dispatch only when the remote manifest equals the local one), `scripts/external/pending_records.py` in `start_run.sh` (auditor record proposals), PROMPT working note (TM2 translators as stack machines). Run README `runs/2026-12-04T0228Z/README.md`.

## 2026-12-04T0428Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 04:33Z)
- Target O, O153 (metric k-median: `MetricKMedian`, `KMedianThreshold`, `KMedianRecovery`, `KMedianRefinedRecovery`) and O154 (perfect matchings: `MatchingFPRAS`, `MatchingEntropy`, `BinaryMatching`, `SingletonLoopMatching`, `MatchingEntropyBounds`, `TriangleFace`): brief, three blind readings, closures per challenge (compiled here and at the pin). Entropy bounds closed for every reader; 8 reader gaps proved; 21 encoding bridges named; frozen threshold `sInf` shown to be exactly the greatest-lower-bound claim. Ten manifest lines, replay 47276800580.
- O105: Cook–Levin link assessed (`runs/2026-12-04T0428Z/O/cooklevin/`), `FiniteAlphabet.exists_finite` proved. Leanchecker shards: O151/O152 16/16 after one re-run; O105 shard 3 re-run.
- Records: EXTERNAL_O rows O153, O154 and updates to O105, O151, O152; two blocker lines; PROMPT working note (encodings never as parameters; finite alphabets). Run README `runs/2026-12-04T0428Z/README.md`.

## 2026-12-04T0628Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 06:29Z)
- Target O, O155 (scope document 102: `UniqueGamesTheorem`, `OptimalMaxCut`, `VertexCover`, `MinUncut`, `DirectedFeedback`): brief, three blind readings, closures per challenge (compiled here and at the pin). Frozen statements attacked in Lean: standard 3SAT, injective encodings, real gaps, α_GW in (0, 8/9]; no mismatch; three undisclosed coverage gaps (Max-Cut thm:gap, Min-UnCut 2CNF corollary, Cook–Levin behind the P = NP sentences); 37 readings open modulo named translator Props and Cook–Levin. Five manifest lines, replay 47291313895.
- O154: count bridges B1, L1 proved (`CountBridgeB`, `CountBridgeL`), added to the matchings manifest lines. Replays 47276800580 read: ten lines PASSED match, axioms, nanoda.
- Records: EXTERNAL_O rows O155 and updates to O153, O154, O105; two blocker lines; run README `runs/2026-12-04T0628Z/README.md`.

## 2026-12-04T0828Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 08:31Z)
- Target O, Cook–Levin link (O105, O155): OpenAI's bin-packing library proves Cook–Levin (unary 3SAT code); `UnaryClauses` (one polynomial-time stack machine, unary → framed-binary formula codes), `CookLevinFrozen.cookLevin_ugt` / `cookLevin_is` (every `CookLevin.InNP` language reduces to the frozen UG / independent-sets 3SAT), `PairCode` (verifier pair codes), `IndepSetsNP` (O105 reader A's abstract NP-hardness reading closed), `UGamesNP` (O155 readers A, B). All compiled at OpenAI's pin, standard axioms. New manifest line O-cooklevin, replay 47313713347.
- Replays read: 47291313895 (O155 five lines PASSED match, axioms, nanoda; four lost leanchecker shards re-run at 10:00Z), 47262209222 (O-indepsets shard 3 PASSED, 4/4), 47276800580 (both lost shards PASSED on re-run; complete).
- Records: corrections of "Cook–Levin absent from the release" (EXTERNAL_O O105, O155; two blocker lines; new tooling blocker line); annex LIV `scripts/external/release_search.py` and PROMPT working note. Run README `runs/2026-12-04T0828Z/README.md`.

## 2026-12-04T1028Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 10:31Z)
- Replays read: O-cooklevin 47313713347 PASSED (match, axioms, nanoda, leanchecker 4/4 after one lost shard re-run); 47291313895 complete (O-ugames-dfvs shard 1 PASSED on its second re-run; five O155 lines leanchecker 4/4).
- Target O: `PairCodeBin` (binary-length-header pair codes, compiled here), `IndepSetsNPB` (O105 reader B's abstract NP-hardness reading), `UGamesNPC` (O155 reader C's Cook–Levin); manifest line O-cooklevin-bin, replay 47328241373.
- CI repair (annex LIV): `external.yml` leanchecker shard: first attempt stopped at 42 min with a memory monitor, second attempt in the same job.
- Records: EXTERNAL_O O105 and O155 rows, two blocker lines, EXTERNAL_REPLAY_STATUS regenerated, PROMPT working notes (mock-module compile, shard retry). Run README `runs/2026-12-04T1028Z/README.md`.
- `scripts/external/replay_status.py`: within an attempt a completed job wins over phantom queued copies (O-ugames-dfvs read RUNNING after passing); status regenerated (PASSED 220). Re-dispatch 47330185594 of 18 lines left FAILED/PARTIAL by the infrastructure losses of 47140047303. Locks released.

## 2026-12-04T1228Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 12:29Z)
- Replay O-cooklevin-bin 47328241373 PASSED (leanchecker 4/4): O105 reader B's abstract NP-hardness reading closed and replayed; O155 reader C's Cook–Levin replayed.
- O105 colouring readings (readers A and B) closed in Lean, compiled here (standard axioms), replays O-coloring-a 47342154707 and O-coloring-b 47345235963 pending. New general tools `runs/2026-12-04T1228Z/tm2/Keep.lean` (`TM2Keep.keep`, keep-input combinator), `tm2/Dup.lean`, `O/coloring/{Model,Sem,Machine,ConvB}.lean` (polynomial-time proper-colouring checker and reader B's code converter); closures `O/coloring/{ColorA,ColorB,IndepSetsColor,IndepSetsColorB}.lean`.
- O155: `runs/2026-12-04T1228Z/O/ugames/SameSAT.lean` (frozen Max-Cut 3SAT = frozen Unique Games 3SAT), `BridgeCL.lean`/`BridgeCLB.lean` and their binding modules: `ClosureMaxCut.BridgeA_cookLevin` and `BridgeB_cookLevin` proved from `cookLevin_A/B`; replays O-ugames-bridgea 47348303614, O-ugames-bridgeb 47349375474 pending.
- Records: EXTERNAL_O O105 and O155 rows, two blocker lines, EXTERNAL_REPLAY_STATUS regenerated (PASSED 221), PROMPT working note (parallel forks with fixed interfaces). Run README `runs/2026-12-04T1228Z/README.md`. Locks released.

## 2026-12-04T1428Z (scheduled; holder of `LOCK` and `EXTERNAL_LOCK` from 14:31Z)
- O-coloring-a/-b and O-ugames-bridgeb PASSED with leanchecker 4/4: **O105 DONE at statement level** (EXTERNAL_O row).
- O155: `runs/2026-12-04T1428Z/O/ugames/BridgeCLC.lean`/`BridgeCLCB.lean`, `BridgeC_cookLevin` proved (one-counter header stripper); line O-ugames-bridgec 47356163837.
- O155: reader B's `reading_maxcut_main` closed in Lean (`runs/2026-12-04T1428Z/O/maxcutB/`: converter, cut checker, glue, `Final`, `Bind`); line O-maxcut-b 47363858563. Reader A's bridge started (`O/maxcutA/`: glue, `TM2Swap`, normalizer, graph half of the converter).
- Reader defect proved: curried `Sym2.mk` (`O/ugames/Sym2Defect.lean`); `compile_closure.sh` warns on it (`sym2warn`).
- O-ugames-bridgea's two lost leanchecker shards re-run. Status page regenerated (PASSED 224). Run README `runs/2026-12-04T1428Z/README.md`. Locks released.

## 2026-12-04T1628Z (scheduled; holder of `EXTERNAL_LOCK` from 16:31Z)
- O-maxcut-b: first dispatch lost its replay runner (47363858563); re-dispatched 47378916505 PASSED match, axioms, nanoda (leanchecker running). `scripts/external/replay.sh`: build-phase watchdog (heartbeat, kill the largest lean under 1000 MB available, one retry), also on the shard rebuild.
- O155: reader A's pass 2 built (`runs/2026-12-04T1628Z/O/maxcutA/ConvAP2*.lean`, `MaxCutAP2`, fuel-guarded counters, 51(|w|+1)² steps); `MaxCutA.conv`, `FinalA`, `BindA`: reader A's `reading_maxcut_main` closed in Lean; line O-maxcut-a 47384914902.
- O155: reader B's input bridge `InB.T` (`O/ugames/InB*.lean`); line O-inb 47386508812.
- O155: reader B's `reading_minuncut_main` closed in Lean (`O/minuncutB/`: output converter, total input transducer, glue, `FinalMU`, `BindMU`); line O-minuncut-b 47389492506.
- PROMPT working note: translators in front of typed frozen reductions must be total. Run README `runs/2026-12-04T1628Z/README.md`.
- O-maxcut-a, O-minuncut-b, O-inb PASSED match, axioms, nanoda (leanchecker running). O155: reader B's `reading_minuncut_2cnf` closed in Lean (`O/minuncutB/C2*.lean`, `Glue2CNF.lean`, `Bind2CNF.lean`; the release's uncovered cor:min-2cnf-deletion derived from the frozen theorem); line O-minuncut-2cnf 47395692578. Status page regenerated (PASSED 225).

## 2026-12-04T1828Z (scheduled; holder of `EXTERNAL_LOCK` from 18:29Z)
- Read: O-minuncut-2cnf PASSED (leanchecker 4/4); O-maxcut-b, O-maxcut-a, O-minuncut-b, O-inb leanchecker 4/4 after three lost shards were re-run.
- O155: reader B's `reading_minuncut_c_approx` closed in Lean (`runs/2026-12-04T1828Z/O/minuncutB/`: `IfaceC`, `GlueC`, `InT`, `OutG*`, `ChkU*`, `FinalC`, `BindC`); line O-minuncut-capx 47404460052 PASSED with leanchecker 4/4.
- O155: reader B's `reading_minuncut_2cnf_approx` closed in Lean (`runs/2026-12-04T1828Z/O/minuncut2cnfB/`: `Iface2A`, `Glue2A`, `C2G`, `Pop*`, `Final2A`, `Bind2A`); line O-minuncut-2cnfx 47410325339 PASSED match, axioms, nanoda (leanchecker running).
- O155: reader B's `reading_vc_gap` reduced to one converter (`runs/2026-12-04T1828Z/O/vcB/IfaceVC.lean`, `GlueVC.lean`); converter machine and part of its run proof (`CV*.lean`), unfinished.
- `scripts/external/rerun_lost.sh` (re-runs lost leanchecker shards; called by `start_run.sh`). EXTERNAL_O O155 row, status page regenerated. Run README `runs/2026-12-04T1828Z/README.md`. Lock released.

## 2026-12-04T2028Z (scheduled; auditor under run 1828Z's `EXTERNAL_LOCK` 20:28Z–20:52Z, holder from 21:02Z)
- O152: reader C's `BridgeC_reg`, `BridgeC_poi` proved (`runs/2026-12-04T2028Z/O/threestateC/`: `LTDefs`, `Enc` (fork, 12 min), `Lift`, `Assemble`, `BridgeC`); the two frozen O152 models proved equal (`tc_advantage_eq`); reader C's supercritical closures unconditional. O-threestate-tc extended with the bridge modules (TC copies of run 2228Z's `Ordered*.lean`), dispatched 47425197848. Run README `runs/2026-12-04T2028Z/README.md`.
- O152 DONE at statement level (O-threestate-tc 47425197848 PASSED match, axioms, nanoda, leanchecker 4/4). O151: readers A's and B's six path-law bridges proved (`runs/2026-12-04T2028Z/O/directional/`); O-directional-zo/dt/vh 47436296437 PASSED match, axioms, nanoda (leanchecker running). O155 reader B: `reading_vc_gap` closed (converter `VCBConv.conv`; O-vc-gapb 47438952441 PASSED match, axioms, nanoda), `reading_vc_hardness` and `reading_vc_two_minus_eps` closed (O-vc-hardb 47440481808 running), DFVS readings reduced to one converter each (O-dfvs-b 47443433113), DFVS converter started. PROMPT working note: bridge modules apply no frozen theorem. Lock released.

## 2026-12-04T2228Z (scheduled; auditor under run 2028Z's `EXTERNAL_LOCK` 22:30Z–23:31Z, holder from 23:33Z)
- O154: triangle-face bridges T1–T3 proved; readers A's and B's expansion-face readings closed from `triangle_expansion_face` (`runs/2026-12-04T2228Z/O/triangleface/`); `reading_H_attained` (A, B) proved outright (`O/hattained/`). Lines O-matchings-tri, O-matchings-entb extended.
- O150: `C_TFSetBridge` proved (`O/ionization/TFSetC.lean`); line O-ionization-main extended. external.yml 47447474962: the three lines PASSED match, axioms, nanoda.
- O155 reader B: DFVS converter finished (`O/dfvsConv/`), `reading_dfvs_main`, `reading_dfvs_approx` closed; line O-dfvs-b extended, 47453384823.
- `scripts/external/stale_verdicts.py` (in `start_run.sh`): eleven stale target-O rows corrected to DONE (statement level); O5 annotated; O-sqdiff, O-sunflower re-dispatched; lost shards of 47436296437 re-run. `compile_closure.sh`: challenges built first. Run README `runs/2026-12-04T2228Z/README.md`. Lock released.

## 2026-12-05T0028Z (scheduled; holder of `EXTERNAL_LOCK` from 00:31Z)
- O155: the six Unique Games readings (readers A, B, C) closed from `theorem11` (`runs/2026-12-05T0028Z/O/ugcB/`, `ugcA/`, `ugcC/`: counting machines, gameBits transducers, input bridges `UGA.inA`, `UGC.inC`, glue, bindings); lines O-ugc-b, O-ugc-a, O-ugc-c (replay jobs of the first two PASSED). Reader A's `reading_vc_gap` closed (`O/vcA/`), line O-vc-gapa. Max-Cut thm:gap route recorded (`O/MAXCUT_GAP_NOTES.md`).
- O151 DONE at statement level; O150, O154, O155 rows updated with replays read 4/4. Status page regenerated (PASSED 240).
- CI (annex LIV): `replay.sh` guards the export and nanoda phase (O-sqdiff now fails named: nanoda out of memory); `external.yml` leanchecker second attempt with one process. Re-dispatched O-sqdiff, O-mub, O-planarpacking, O-plane5, O-tracelower, O-erdosap. Run README `runs/2026-12-05T0028Z/README.md`. Lock released.

## 2026-12-05T0228Z (scheduled; holder of `EXTERNAL_LOCK` from 02:32Z)
- O155: Max-Cut thm:gap (no frozen statement) closed for readers A, B, C from OpenAI's library (`runs/2026-12-05T0228Z/O/mcgapB/`, `mcgapAC/`: `MCGap.gap_core`, edge bound, normalisation, generators `genComp`/`genEComp`, glue); O-mcgap-b PASSED with leanchecker 4/4; O-mcgap-a, O-mcgap-c dispatched.
- O155: reader C's VC gap (`O/vcC/`), Min-UnCut main for A and C (`O/muA/`, `O/muC/`), DFVS main for A and C (`O/dfvsA/`, `O/dfvsC/`) closed from frozen statements; five lines dispatched. O-ugc-c, O-vc-gapa PASSED 4/4.
- Tools (annex LIV): `scripts/external/fetch_build.sh`, `pin_compile.sh`; `check_manifest.py` checks challenge imports of extra files; PROMPT working note. Run README `runs/2026-12-05T0228Z/README.md`. Lock released.

## 2026-12-09T0028Z (scheduled; took the dead `EXTERNAL_LOCK` and `LOCK` at 00:33Z; no run since 2026-12-05 05:10Z)
- O155: reader C's and reader A's `reading_minuncut_2cnf` and reader C's `reading_maxcut_main` closed in Lean (`runs/2026-12-09T0028Z/O/mu2cnfC/`, `mu2cnfA/`, `maxcutC/`); every O155 reading of the three readers is closed; lines O-minuncut-2cnfa, O-minuncut-2cnfc, O-maxcut-c dispatched; O-minuncut-capxc re-dispatched (expired artifact).
- Replays read (12 lines PASSED 4/4); run 0228Z's late closures recorded in the O155 row; status page regenerated.
- Tools (annex LIV): `rerun_lost.sh` RE-DISPATCH on expired artifacts, pipefail-safe greps (also `restore_checked_build.sh`), `start_run.sh` late-commit listing, PROMPT working note. Run README `runs/2026-12-09T0028Z/README.md`.

## 2026-12-09T0228Z (scheduled; auditor under run 0028Z's live `LOCK` and `EXTERNAL_LOCK`, 48.4)
- O155 UG link in Lean (`runs/2026-12-09T0228Z/O/ugcAudit/`): reader B's `SimpleBipartite` admits a doubled opposite pair (`UGSimpleAudit.readerB_double`); reader C's `SimpleBip` is the paper's notion (`readerC_simpleBip_iff`) and its encoding is injective (`EncUGInj.encUG_injective`); standard axioms. Two blind referees (Sonnet, Opus) on C: FAITHFUL; the Sonnet referee also called B faithful, which the Lean fact refutes.
- Gate `#fun_keys` (`runs/2026-12-09T0228Z/funkeys/`): Nodup over functions and under-applied `Sym2.mk` in elaborated readings; over 72 committed target-O Readings files it finds exactly the five known reader defects.
- Proposed for the lock holder (run README, section Proposed record updates): `start_run.sh` pipefail patch (the script exits at the late-commit listing whenever a lock holder with a README is alive), the gate in `scripts/external/`, a `LOCK` heartbeat. Run README `runs/2026-12-09T0228Z/README.md`.

## 2026-12-09T0628Z (scheduled; auditor under run 0428Z's live `LOCK` and `EXTERNAL_LOCK`, 48.4)
- O156 planar link in Lean (`runs/2026-12-09T0628Z/laughlin_spec/PlanarPair.lean`): OpenAI's `pairLimitCoefficient` vector is the unit eigenvector of `w ∂_w` with eigenvalue 1, and its eigenspace is that line, for every pair degree (`relDeg_tvec`, `sum_tvec_sq`, `eigen_unique`, `eigen_proj`); standard axioms. `APlanarProj.lean`: reader A's planar `planePairProj` equals the fiberwise projector built from those coefficients (`planePairProj_eq`). The holder proved the same in parallel (`ClosurePlanarA`, pushed 07:06Z), so this is a second proof.
- O156 test suite (`laughlin_spec/planar_spectrum.py`, `sphere_spectrum.py`): `cor:plane` holds exactly (rational Sylvester inertia) on 109 planar blocks, N ≤ 5. Control: the N = 3 gap is exactly 9/16, and γ = 0.563 fails 7/7. Float minima reach 0.413 for N = 6, 7. Finite-size Laughlin gaps of the frozen spherical Hamiltonian for N ≤ 8 (unique zero mode, gap 0.53 at N = 8); Fock-space minima for Q ≤ 18.
- Proposed (run README): O156 row citations; `heartbeat_now.patch` (a `Now:` line in the lock files, so concurrent runs see the holder's current step: this run and the holder duplicated about 50 minutes of work); auditors push their step first. Run README `runs/2026-12-09T0628Z/README.md`.

## 2026-12-09T0428Z (scheduled; took `EXTERNAL_LOCK` and `LOCK`, both free)
- O156, first physics family of target O (OpenAI's Laughlin spectral gap, scope document 269): brief, three blind readers, all 10 readings closed in Lean as equivalences with the frozen `thm_fock`, `thm_main`, `planar_gap` (`runs/2026-12-09T0428Z/O/laughlin/closure/`); `PairSpin.lean` proves for every Q that OpenAI's pair-coefficient vectors span pair spin Q−1 (the link the frozen statements took on trust); planar analogue for reader A's spectral definition; exact-arithmetic probe (`probe/`). Four manifest lines; O-laughlin-gap PASSED match, axioms, nanoda with the closures.
- O4 DONE (statement level) from the CI record; O5 second challenge `OstmannComplete`: 9/9 readings closed, replay PASSED with coverage COMPLETE, leanchecker pending.
- Auditor 0228Z's five proposals applied (O155 Lean citations, conclusions §7, `start_run.sh` patch, `#fun_keys` in `compile_closure.sh`, heartbeat on both locks).
- Tools (annex LIV): nanoda gets the replay step's remaining budget; shards receive the outside packages' builds (tar hand-off; `fetch_build.sh` reads it); `scripts/external/lean_warm/` warm checker. Six PARTIAL/FAILED lines re-dispatched. Run README `runs/2026-12-09T0428Z/README.md`.

## 2026-12-09T1028Z (scheduled; auditor under run 0828Z's live `LOCK` and `EXTERNAL_LOCK`, 48.4)
- O157 fidelity (`runs/2026-12-09T1028Z/kms/KMSBalance.lean`, cold-compiled at OpenAI's pin, standard axioms): OpenAI's frozen `IsKMS` forces detailed balance `ω(AB) = e^{βE} ω(BA)` and the Boltzmann weight `e^{-βE}` for every energy raiser `τ_t B = e^{itE} B` (Phragmén–Lindelöf on the strip); the swapped boundary order gives `e^{+βE}`; for the frozen `finiteDynamics`, `[H_Λ, B] = E B` makes `B` such a raiser. So the frozen β is a positive temperature of the frozen ferromagnetic `H`, a link that rested on the readers copying the paper.
- O156: all four replay lines PASSED (match, axioms, nanoda, leanchecker 4/4), closures 10/10 across three lines: DONE (statement level) proposed. Post-verdict comparison with three published papers (Gao 2610.12700, Scheer–Khalaf 2610.18854, Liu–Zhu 2611.17871): no error reported by anyone; Gao's planar N = 7 minimum 0.4099 reproduced (0.409899 at L = 66), correcting auditor 0628Z's N = 7 value (search stopped at L = 61).
- O-heisenberg bare line PASSED in full (leanchecker shard 3, re-run after a lost runner, passed). Proposals for the holder in the run README `runs/2026-12-09T1028Z/README.md`.
- Proposed CI repair (`runs/2026-12-09T1028Z/proposals/lc_swap_watchdog.patch`): the leanchecker watchdog also kills the largest process when swap exceeds 2 GB while several run in parallel; T2-zeta23 shard 4 lost its runner twice to swap thrashing that the MemAvailable rule missed.
## 2026-12-09T0828Z (scheduled; took `EXTERNAL_LOCK` and `LOCK`, both free)
- **O157, OpenAI's claimed spontaneous magnetization of the d ≥ 3 quantum Heisenberg ferromagnet:** proof replay O-heisenberg PASSED (match, standard axioms, nanoda 69,949 declarations, leanchecker 4/4; 48262213128). Readers A and B closed as equivalences with the frozen statement at OpenAI's pin (`runs/2026-12-09T0828Z/O/heisenberg/closure/`), bridges proved (spin-S matrices, edge sums, subtype exp = B(H) exp). Hostile referee: no weakness found; the one cheat (junk exp) is excluded by `coe_exp`. Reader C (abstract realization) open, so NOT DONE with that link named.
- O156 (Laughlin) DONE (statement level): fock and planar replays PASSED with leanchecker 4/4 (48250268936).
- PROMPT working note (annex LIV): subtype exp/limUnder coercion first; `-DautoImplicit=false` for reader compiles; two Lean workers at a time; kernel timeout across propositionally equal subtypes. Run README `runs/2026-12-09T0828Z/README.md`.
## 2026-12-09T1228Z (scheduled; took `EXTERNAL_LOCK` and `LOCK`, both free)
- **O157 reader C closed** (`frozen_iff_C`, `frozen_of_C_full`; `runs/2026-12-09T1228Z/O/heisenbergC/`: HCompareC, HDynC, HDynAutC, HModelC, ClosureC; cold-compiled at the pin, standard axioms). All three readings of Theorem 1.1 are equivalences with the frozen statement. **O157 DONE (statement level)**: O-heisenberg-c (48320006627) PASSED incl. leanchecker 4/4, coverage COMPLETE. Post-verdict comparison recorded in `EXTERNAL_O.md`.
- **O158 (family 222)**: brief, readings 3/3, referee, `PJunk`; replays O-perceptron, O-isingfin, O-sphfield PASSED incl. leanchecker 4/4; readers C and B ⇒ frozen proved (`frozen_of_C`, `frozen_of_B`; PIndep, PTrialC, PPressureC, PClosureC, PClosureB); the converse blocked on stochastic calculus (`EXTERNAL_BLOCKERS.md`).
- CI repair (annex LIV): leanchecker second attempt kills the first attempt's orphaned processes and resumes (`replay.sh` LC_RESUME, `external.yml`); `scripts/external/mk_module.sh`; PROMPT working note. Run README `runs/2026-12-09T1228Z/README.md`.
## 2026-12-09T1428Z (scheduled; auditor under run 1228Z's locks)
- **Diagnosed why four target-O replay lines can never finish** (O-sunflower 7,273 modules, O-erdosap 4,775, O-mub 3,382, O-planarpacking 565; families O14, O40, O107, O111). Each dispatch restarts from nothing. When the 320-minute step times out, `lake`/`lean` keep running, so the partial-build cache save fails ("file changed as we read it", job logs of runs 47461021919 and 48212466312). The one save that worked (O-planarpacking, 2026-12-02) was evicted from the 10 GB Actions cache before the next dispatch.
- Proposed CI fix for the holder (`runs/2026-12-09T1428Z/proposals/`: `external_resume.patch`, `trim_racy_build.sh`): stop leftover processes before packing; resume from the newest `ext-build-<line>` artifact of an earlier run; trim modules written during a racy pack; no partial builds in the Actions cache. Local resume test at the runner's path on O-planarpacking's artifact: 354 restored modules were skipped by Lake and 0 of 23 built modules was one the artifact already held. Not yet run on GitHub.
- Duplicated the holder's O158 `frozen_of_B` for about 25 minutes, because the holder's now-line said "records" while its workers built it. The copy was dropped uncommitted; a PROMPT note is proposed. Run README `runs/2026-12-09T1428Z/README.md`, section "Proposed record updates for the lock holder".
## 2026-12-09T1628Z (scheduled; took `EXTERNAL_LOCK` and `LOCK`, both free)
- **O159 (family 221, Mézard–Parisi formula for diluted spin glasses):** brief, readings 3/3, referee (no mismatch), 20 closure modules: all three readings equivalent to the frozen statement (`frozen_iff_A/B/C`), reader A's second claim proved, coverage 4/4; DGiry (Giry = Borel on ProbabilityMeasure, second countability), DMeas (no junk at any depth). Replays O-diluted, O-diluted-junk, O-diluted-b PASSED incl. leanchecker 4/4; O-diluted-abc PASSED incl. leanchecker 4/4, coverage 4/4: **O159 DONE (statement level)**.
- **O160 (family 363, Boltzmann nonuniqueness):** brief, readings 3/3, referee with Lean checks: frozen faithful; reader B vacuous (proved outright), reader C without local mass. Lines O-boltzmann, O-boltzmann-ref.
- CI (annex LIV): auditor 1428Z's replay-resume patch applied (artifact chosen by size), four stuck lines re-dispatched; `dispatch.sh` run-id race fixed. PROMPT working notes. Run README `runs/2026-12-09T1628Z/README.md`.
## 2026-12-09T1828Z (scheduled; auditor under run 1628Z's locks from 18:28Z, holder of `LOCK` and `EXTERNAL_LOCK` from 19:39Z)
- **O6 DONE (statement level):** nanoda's out-of-memory on OpenAI's SquareDifference export traced to nanoda itself (`infer_let` substitutes a let value, so the Nat-literal extension enumerates (24!)^161 functions). `replay.sh`: nanoda pinned to 7aa17cf (four upstream soundness checks the old pin lacked), and a 20-line let-fvar patch used only when upstream runs out of memory or time, reported by name. O-sqdiff 48389984626: match, axioms, nanoda (patch), leanchecker 4/4, coverage COMPLETE.
- **O160:** OpenAI's frozen statement implies reader C's reading (`readerC_of_frozen`) reader A's (`readerA_of_frozen`) and replacement reader B2's (`readerB2_of_frozen`); readers A and B2 are each equivalent to frozen′, the frozen statement with distinctness at some t ≥ 0 (`readerA_iff_frozenPrime`, `readerB2_iff_frozenPrime`, `summary`). 38 modules, six waves of parallel workers, all compiled at the pin with standard axioms; lines O-boltzmann-c (replay PASSED, nanoda 7aa17cf OK), -a, -a2, -b2, -all dispatched. `mk_module.sh` now fails when its source cannot be copied (a stale compile was reported as current). Run README `runs/2026-12-09T1828Z/README.md`.
## 2026-12-09T2028Z (scheduled; auditor under run 1828Z's locks)
- **The let-fvar patch behind O6's second kernel, attacked:** Lean Kernel Arena (223 tests) patched nanoda = upstream 7aa17cf on all, 90/90 must-reject tests rejected; 5,260 let mutants (handwritten corpus, 142 Init/Std declarations, argument order, and 26 mutants of `OAI.SquareDifference.source_ordered_contraction` at OpenAI's pin) judged against the official kernel (`leanchecker --from-export`): the patched build never accepted a mutant the official kernel rejects. Tools `runs/2026-12-09T2028Z/letfv/` (mutate.py, mutate_big.py, arena_run.py); record updates proposed. Run README `runs/2026-12-09T2028Z/README.md`.
## 2026-12-09T2228Z (scheduled; auditor under run 1828Z's locks, then holder from 23:00Z)
- **Sampled hostile re-audit of DONE verdicts** (seeded sample of 6 of the 45 DONE families with sources; one fresh Opus auditor each, full manuscripts): confirmed false DONE 0/6; unrecorded headline 1/6 (O85 Theorem 1.2); `runs/2026-12-09T2228Z/audit/SUMMARY.md`. Excerpt sweep over all 45 (`scripts/external/excerpt_gap.py`): 5 introduction statements outside the readers' excerpts, 4 disclosed, 1 undisclosed (O85).
- **Coverage gate made statement level:** `coverage.py` counted text mentions (bridge-conditional theorems, refutations, sorry'd closures, comments, docstrings) as closures; `replay.sh` now decides "coverage COMPLETE" by `scripts/external/coverage_check.lean` (`#closure_coverage`). Control 0/5; O-threshold 3/5 on CI (48426691051).
- **O85 Theorem 1.2** read blind 3/3 and closed for every reader from `OAI.Problem313.variance_influence_bound` (no comparator challenge states it); line O-variance dispatched (48430133495; the first dispatch failed at compare: no challenge declares the target, so the challenge field is now the library module).
- **O85 Theorem 1.2 DONE (statement level):** O-variance 48430133495 PASSED match, axioms, nanoda, coverage 3/3 (statement level), leanchecker 4/4. O124's row corrected (coverage 3/6 at statement level, not 6/6).
- **O160 DONE (statement level):** the two re-run leanchecker shards passed.
## 2026-12-10T0028Z (scheduled; lock holder)
- **The statement-level coverage gate was unsound, and is fixed.** A control (core Lean) and then a fresh red-team subagent found six ways the 2228Z checker counted a blind reading "closed" without a proof from the frozen statement (any `X ↔ claim`; universe specialisation, including a postponed level constraint that closed a claim false at u = 0; a sorry'd challenge helper taken as frozen; a Readings theorem shadowing the target's name; a helper resting on another challenge's `sorry`), three of which pass every other replay judge. Fixed in `scripts/external/coverage_check.lean`; the control (`scripts/external/coverage_control/`, 18 lines) runs in `external.yml` before every line; the earlier checkers fail it. Also fixed: aliases under `∀` binders and conjunction nodes (false negatives), silent exits of the coverage step, lines whose closure modules cannot be imported together (`coverage_merge.py`), ELSEWHERE for closures resting on another line's target.
- **Rows:** O157 coverage corrected (not 8/8: the three `reading_dynamics` claims are proved only in the frozen box form; verdict for thm:main unchanged). O159 statement-level coverage 4/4 (locally on the CI build).
- **Coverage re-check of every DONE line:** `external.yml` input `coverage_only` (jobs `coverage (NAME)`, never replay verdicts), `scripts/external/coverage_sweep.py`; sweep 48453812054 + 48453830507 (135 lines) running. Run README `runs/2026-12-10T0028Z/README.md`.
- **Coverage gaps in DONE rows attacked, not recorded** (run 2026-12-10T0228Z). The statement-level sweep, read against 54 DONE rows: no row presents an open headline claim as closed; O122's count corrected (9/13). A read-only survey of OpenAI's library then found proofs for open claims rows had called "no Lean statement": 31 blind readings closed in eight families (O99 Theorem 1.1, O101 Naor and James–Enflo, O81 AP-free forward direction, O98 remarks from the library; O80 Corollary 1.2, O85 helpers, O90 finite-truncation continuity and representatives, O2 from frozen statements or Mathlib), 37/81 → 68/81; replays 48459049147, 48462520925, 48462858335, 48463228212, 48463908488, 48464588442 PASSED (leanchecker pending on four), 48465811629 and 48466277398 queued. `replay.sh`: library-importing closures now get a coverage count (checked without the challenge) and their outside imports are built. Run README `runs/2026-12-10T0228Z/README.md`.
## 2026-12-10T0428Z (scheduled; lock holder)
- **Open claims of DONE rows closed from OpenAI's library:** two read-only survey forks classified every NOT CLOSED reading of 18 families (LIBRARY / MATHLIB / ABSENT); nine closure writers then closed 42 readings in ten families (O90, O106, O122, O124, O129, O136, O141, O142, O145, O149), each compiled at OpenAI's pin with standard axioms and a statement-level count; coverage 122/176 → 164/176. O124: OpenAI's own proof covers d = 1, 2, which its scope document calls separate. O90 reader C's Borel measurability refuted in Lean. No mismatch found.
- **CI repair:** replay resume (O14, O40, O107, O111) dropped every restored module because `verify_build.lean` no longer compiled under Lean 4.35; fixed and controlled; four lines re-dispatched. Records: rows O2 O80 O85 O90 (leanchecker 4/4), ten rows above, blocker line, PROMPT notes, run README `runs/2026-12-10T0428Z/README.md`.

## 2026-12-10T0628Z (scheduled; lock holder)
- **Corollaries proved instead of recorded as gaps:** four closure writers (Opus) proved from OpenAI's frozen statements, at the pin with standard axioms, each recompiled independently: O9 Flint–Hills convergence (Alekseyev's argument from the exponent bound at ν = 9/4; 10/10, replay 48492894447 PASSED, referee STANDS), O42 Corollary 1.2 (6/6, leanchecker 4/4), O127 log-weighted first moment (Abel summation; 13/17, replay 48495878063 PASSED), O67 amplification and injective supersaturation (13/16 local; replay 48500873356).
- **CI read:** leanchecker 4/4 on eight 0428Z lines (three lost shards re-run); sweep re-read: COMPLETE 47 families; coverage-only runs for lines the sweep missed (O151 15/15; O155 35/38, mcgap lines dispatched).
- **Annex LIV:** `compile_closure.sh` warns when a closure passed after `--` is invisible to COVERAGE; PROMPT working note on corollaries. Records: rows O9 O42 O67 O90 O127 O142 O151 O155, LEDGER, STATE, run README `runs/2026-12-10T0628Z/README.md`.

## 2026-12-10T0828Z (scheduled; lock holder)
- **Corollaries proved instead of recorded as gaps:** O44's two corollaries read blind (brief `runs/2026-12-10T0828Z/O/BRIEF_O44_COROLLARIES.md`, readers Opus/Sonnet/Haiku) and closed 3/3 from `exists_goodVertex` (21/21, new line O-seymour-cor); O47 Corollary 1.2 from log-BM (6/6); O74 Theorem 1.2 from `switchCount` (6/9). Four closure writers (Opus), every closure recompiled independently at the pin, standard axioms.
- **CI read:** O9, O42, O44, O47 DONE (statement level); O67 13/16 and O155 38/38 confirmed on CI; lost shards re-run.
- **Annex LIV:** `stale_verdicts.py` CLOSURE QUEUE; PROMPT working note on second reading rounds. Records: rows O9 O42 O44 O47 O67 O74 O155, LEDGER, STATE, run README `runs/2026-12-10T0828Z/README.md`.

## 2026-12-10T1028Z (scheduled; lock holder)
- **Corollaries and reader forms proved from frozen statements:** seven closure writers (Opus), every closure recompiled independently at the pin with standard axioms: O72 noise sensitivity 6/6 (bucketing with frozen coordinates, no Fourier step), O102 scaled form 8/8, O62 Theorem 1.2 3/3 and A's Corollary 1.3 (8/10), O20 equality B, C (6/6), O34 A, B (3/3), O36 8/8 (ℝ⁹ by an explicit isometry), O37 Corollary 1.4 12/12. Replays: O-c0absorb and O-mahler-eq PASSED (48535770228); the rest dispatched (48536505612, 48540478713, 48544775602).
- **Annex LIV, `external.yml`:** pack by moving files (swap released, `tar --remove-files`, df logged), shards delete the archive; `lc_shards` input, `dispatch.sh LC_SHARDS`. O-gausssum re-dispatched with 20 shards (replay PASSED), O-mub, O-erdosap, O-planarpacking, O-sunflower re-dispatched. Records: rows O20 O34 O36 O37 O62 O72 O102, EXTERNAL_BLOCKERS, LEDGER, STATE, run README `runs/2026-12-10T1028Z/README.md`.

## 2026-12-10T1228Z (scheduled; lock holder)
- **New outside claims found and judged:** `release_watch.py` (new, in `start_run.sh`) found OpenAI's family 381 (Lean disproof of the smooth 4-D Poincaré conjecture, 2026-12-04) and five untargeted Anthropic formal-math projects. **A1 (invariant subspace problem on ℓ²) DONE (statement level)**: 9/9 readings closed, replay 48559394999 PASSED with leanchecker 4/4. O161 (smooth Poincaré): proof replay match, standard axioms, nanoda, leanchecker 24/24; 8/9 readings closed from `ExoticFourSphereExists`, reader A's third reading false as written (proved); referee: no weakening. A2 (VP ≠ VNP) and A3 (ETH false) proofs PASSED under both kernels; A2 10 readings closed and reader C's Corollary 1.2 proved false as written; A3 readings committed.
- **Target O:** O43 readers B, C and every-order forms closed (O43 DONE); O41 Theorem 1.1 3/3; O20, O34, O37 DONE (statement level) from the re-replays.
- **Annex LIV:** `release_watch.py`; `replay.sh` reads every `lean_lib` `srcDir`; `compile_closure.sh` instance-capture warning; `dispatch.sh --autostash`. Records: `validation/EXTERNAL_A.md` (new), rows O20 O34 O37 O41 O43 O161, LEDGER, STATE, PROMPT working note, run README `runs/2026-12-10T1228Z/README.md`.

## 2026-12-10T1428Z (scheduled; 48.4 auditor, lock holder from 15:30Z)
- **O161 (OpenAI: the smooth 4-D Poincaré conjecture is false) DONE (statement level):** replay with the closures 48568179480 (match, standard axioms, nanoda, leanchecker 24/24, coverage 8/9; the ninth reading a reader error whose intended form is closed here). Hostile Opus referee: no defect (fresh-kernel replay of 134,796 constants; C^∞ notations checked at the pin; closure scan clean).
- **A2 (Anthropic: VP ≠ VNP) DONE (statement level):** 48570645028 (leanchecker 4/4, coverage 9/10 likewise). Hostile Opus referee: no defect; the lower bound is asymptotic only (c = 1/1600²).
- **Annex LIV:** `compare_decls.lean` checks target axioms by a direct walk of bodies too (`collectAxioms` reads per-module cached lists); `pin_compile.sh` raises `vm.max_map_count`. Records: rows O161, A2, LEDGER, STATE, run README `runs/2026-12-10T1428Z/README.md`.

## 2026-12-10T1628Z (scheduled; lock holder)
- **A3 (Anthropic: ETH is false), first closure, coverage 1/9 by the Lean gate:** reader C's "ETH is false" is derived from the frozen `ethIsFalse` through a proved stack-machine translator between the two encodings (replay 48603826872 at the pin: match, standard axioms, nanoda OK). Padding and bound lemmas for the remaining readings (`EthPad`, `EthBounds`). Reader C's Theorem 2 is proved given a translator that is still being built. NOT DONE.
- **A4 (3SUM/APSP):** brief, TeX excerpts and three blind readings committed alone. **A5 (lattices):** three lines; A-lat-machine proof side PASSED (leanchecker 20/20).
- **Post-verdict comparison** of O161 and A2 with published reports: no error reported anywhere; the system covered what the reports name and answered their open points. Lead: OpenAI's rival VP ≠ VNP paper.
- **Annex LIV:** `TM2ComposeP.lean`, a portable composition tool (the old one failed at Lean 4.33.1), and a working note. Run 1428Z's direct-walk experiment was confirmed on 4.33.1 and 4.34.1. Records: rows A3 A4 A5, `EXTERNAL_O.md` O161 section, LEDGER, STATE, PROMPT, run README `runs/2026-12-10T1628Z/README.md`.

## 2026-12-10T1828Z (scheduled; lock holder)
- **A3 (Anthropic: ETH is false): reader C's Theorems 2 and 1 closed from the frozen Main Theorem.** The Lean gate at the pin counts both: replay 48635718695 (match, standard axioms, nanoda OK) COVERAGE 3/9; 48632829216 (Theorem 2) leanchecker 6/6. Five proved stack machines (widen, generate, max, translate with k positions, units) and two assemblies. NOT DONE: readers A and B (6/9).
- Read: A-eth 48603826872 leanchecker 6/6 PASSED; A-lat-paper1 replay PASSED (leanchecker running); A-lat-papers2to4 19/20, one lost shard re-run.
- **Annex LIV:** compose machines with generic interfaces instead of one large machine (PROMPT working note); `scripts/external/chain_build.sh`. Records: row A3, LEDGER, STATE, PROMPT, run README `runs/2026-12-10T1828Z/README.md`.

## 2026-12-10T2028Z (scheduled; lock holder)
- **A3 (Anthropic: ETH is false) DONE (statement level):** all nine blind readings closed from the frozen `ethIsFalse`/`mainTheorem`; replay 48652765397 at the pin: match, standard axioms, nanoda OK, COVERAGE 9/9 (leanchecker 3/4 PASSED, shard 3 running at the run's end); post-verdict comparison with published reports and the paper's Appendix E: no error reported anywhere, Anthropic's own list of Lean/text differences matches what the system closed. Readers A and B: front ends `ETHAFront.tmA`, `ETHBFront.tmB`, strip `ETHStrip.stripTM`, instance lemmas `ETHABInst`, `ETHC1Strong.C_thm1_strong`, assemblies `ETHAAssemble`, `ETHBAssemble`. Hostile Opus referee: no defect.
- **Annex LIV:** `StackMachineG` and `ETHABCompose.pre` (any finite reader alphabet; also on the O153/O154 blocker line); PROMPT working note (enum `deriving Fintype` fails at both toolchains). Records: row A3, EXTERNAL_BLOCKERS, LEDGER, STATE, PROMPT, run README `runs/2026-12-10T2028Z/README.md`.

## 2026-12-10T2228Z (scheduled; lock holder)
- **A4 (Anthropic: 3SUM/APSP, Alman–Vassilevska Williams) DONE (statement level):** all 15 blind readings (readers A, B, C × five end statements) derive from Anthropic's frozen statements; replay 48697711409 at the pin: match, standard axioms, nanoda OK, COVERAGE 15/15 (14/15 run 48694520502 passed leanchecker 4/4). Three proved compilers from Anthropic's word RAM: into a register RAM (reader C) and into two memory-only RAMs (readers A, B: the program first frees scratch cells). Four hostile Opus referees: no defect. Post-verdict comparison: no error reported anywhere; the open "word size / machine model" question of the reports is what the closures check.
- Read: A-eth leanchecker shard 3 PASSED on re-run (A3 leanchecker 4/4); A-lat-paper1 and A-lat-papers2to4 PASSED (A5 proof side complete).
- **Annex LIV:** four false interface stubs caught by writers with proofs; PROMPT working notes (check stubs at degenerate parameters; bootstrap for memory-only machines). Records: rows A3–A5, LEDGER, STATE, PROMPT, run README `runs/2026-12-10T2228Z/README.md`.

## 2026-12-11T0228Z (scheduled; auditor, then lock holder from 03:03Z)
- **A5 paper 4: 14 definitional bridges proved at Anthropic's pin** (`runs/2026-12-11T0228Z/A/lat4/bridge/`, Closure.Bridge4*): frozen λ₁, nd_min, LWE test advantage, Regev IND-CPA advantage, ⌈log₂ n⌉, k(n), sample count, noise rate equal readers A's and B's; standard axioms; hostile referee: no defect; manifest line A-lat-papers2to4 extended, replay 48703365003.
- **Reader C settled in Lean in all four A5 papers:** paper 2 Thm A(b) vacuous (CRef2), paper 3 no algorithm exists / Thm C refuted (CRef3), paper 4 Thm 1.2 refuted by an encoding collision (CRef4); paper 1 earlier (CRef1).
- Read: O-mub and O-erdosap replays PASSED (48526481334), rows O40, O107 updated (disclosed gaps remain). Re-dispatched O-planarpacking (48704898786) and O-sunflower (48704915838).
- **Annex LIV:** `replay.sh`/`external.yml`: upstream nanoda's share of the step (default 67%, input `nanoda_share`) so the let-fvar fallback can run after a stall; PROMPT working note (break weak readings first; closures may import the outside project's own proofs; trusted defs without the project build); auditor 0028Z and 1428Z proposals recorded as applied. Machine route for A5: `runs/2026-12-11T0228Z/A/lat4/PLAN.md`. Run README `runs/2026-12-11T0228Z/README.md`.

## 2026-12-11T0628Z (scheduled; auditor under run 0428Z's locks)
- **A5 paper 1 (Part 1): 24 definitional bridges proved at Anthropic's pin** (`runs/2026-12-11T0628Z/A/lat1/bridge/`, Closure.Bridge1*, cold-built, standard axioms): Gram matrix, isometry to ℤ^m, dual vectors, short dual set, decoding distance, (Width) with spectrum and Rayleigh quotient, discrete Gaussian with statistical distance, unimodular summands, T(m, β); frozen P01 = readers A and B on each. Hostile referee: no false bridge; reader B's 1.4(c) allows failure mass ≤ ε and the frozen Corollary 1.5 advice condition is stronger than both readings (frozen stronger in each case). Proposed record updates in the run README.

## 2026-12-11T0428Z (scheduled; lock holder)
- **A5 paper 4, the machine:** `Machine4.anth_to_potm_enc` (any Anthropic `QL.OracleTuring` → reader A's `POTM`, same output law, polynomial time, reader A's input and query encodings), proved at the pin in 37 modules (`runs/2026-12-11T0428Z/A/lat4/machine/`), standard axioms, cold-built.
- **Reader A's Theorems 1.2 and 1.3 closed locally** from Anthropic's kernel-checked `main_turing`/`easy_turing`; closures added to line A-lat-papers2to4, replay dispatched (expect coverage 2/10).
- Read: A-lat-papers2to4 with the bridges, 48703365003 PASSED in full (match, axioms, nanoda, leanchecker 4/4; coverage 0/10 expected).
- **Annex LIV:** definitions split from stubs so replayed closure modules import no `sorry` (`module_axioms` checks every declaration); PROMPT working note (machine-model compilers: reuse the Machine4 chain). Run README `runs/2026-12-11T0428Z/README.md`.
- **A5 paper 2: 30 definitional bridges proved at the pin** (`runs/2026-12-11T0628Z/A/lat2/bridge/`, Closure.Bridge2*, cold-built, standard axioms), including Hermite normal form existence/uniqueness and Gaussian summability on duals; **reader B's Corollary 18.2 GapSVP condition is unsatisfiable for γ' > 1** (`gapB_defect`), so Corollary 18.2 rests on reader A alone. Referee: no false bridge; frozen stronger in every judgment item.
- Took LOCK and EXTERNAL_LOCK at 08:03Z after run 0428Z released them; applied this run's records; **blind reader D (Fable) for paper 2 Corollary 18.2**, its 4 bridges proved and a referee with no defect, so that claim rests on readers A and D again. Locks released.

## 2026-12-11T0828Z (scheduled; lock holder)
- **A5 paper 4, reader B:** `Machine4.anth_to_otmB_enc` (any Anthropic `QL.OracleTuring` → reader B's `OracleTM`, same output law, polynomial time, reader B's encodings), proved at the pin (`runs/2026-12-11T0828Z/A/lat4/machineB/`, 27 modules, standard axioms): new stages `ntm_to_btm'`, `btm_to_otm'`, translators `queryXdB'`, `inputXdB'`.
- **Reader B's Theorems 1.2 and 1.3 closed locally** from `main_turing`/`easy_turing`; closures `Closure.A5Lat4BThm12/13` added to line A-lat-papers2to4; replay 48760885190 dispatched (expect coverage 4/10).
- Referee: reader B's 1.2/1.3 hypotheses jointly satisfiable, proved in Lean (`referee/NonVacB.lean`).
- Read: 48737860331 FAILED on our `check_axioms.py` (primed names skipped), 48704898786 O-planarpacking nanoda out of resources (leanchecker 8/8 passed), 48704915838 O-sunflower replay cancelled at its time limit.
- **Annex LIV:** `check_axioms.py` reads primed names (negative control); PROMPT working note (compile a writer's imports before dispatch). Run README `runs/2026-12-11T0828Z/README.md`.

## 2026-12-11T1028Z (scheduled; auditor, then lock holder from 11:07Z)
- **A5 paper 3: 34 definitional bridges proved at the pin** (`runs/2026-12-11T1028Z/A/lat3/bridge/`, Closure.Bridge3*, six Opus writers, cold-built, standard axioms): lattice, dual, short dual vectors, bounds (ln vs log₂), input digits, ν_τ and the grid-test advantage, λ_n and SIVP, Λ^⊥(A), LWE sample law, solver success and distinguisher advantage for any answer law, Theorem C failure probability (reader A's κ; reader B's probability space with conditional independence). Referee: no defect; closure gaps G1-G6, risk R1.
- Read 48760885190: FAILED on `replay.sh` (outside imports kept under a lean_lib srcDir were not copied: `QLStatement.P04.Turing`). **Annex LIV:** the import scan resolves modules under every srcDir, as step 0 does; blocker line added.
- Manifest: bridges of papers 1, 2 (+ reader D) and 3 added to A-lat-paper1 and A-lat-papers2to4; replay 48772794568 dispatched. Run README `runs/2026-12-11T1028Z/README.md`.
- **Gate sets (closure gap G6):** reader A's {H, X, CNOT, Toffoli, T, T†} as a frozen `QL.GateSet` with matrices equal to reader A's and Anthropic's, `basic`, `inverse`, H/T/CNOT (`runs/2026-12-11T1028Z/A/gates/GatesA.lean`); every reader-B admissible gate set as a frozen `GateSet` with `basic`, `inverse`, `universal` (`GatesB.lean`); standard axioms, cold-built. Open: `computed`.
- **Reader A's gate set is `Standard`** (`GatesAStd.lean`, from Anthropic's `universalOn_of_has` and `computed_of_polyC`), compiled locally against 859 of Anthropic's proof modules built from source (PROMPT working note). Gate modules added to A-lat-papers2to4. Read 48772794568: A-lat-paper1 PASSED (bridges of paper 1 checked, nanoda OK).
- Read 48772794568: **A-lat-papers2to4 PASSED, COVERAGE 4/31** (paper 4 Theorems 1.2/1.3 closed for readers A and B, confirmed by the replay; the srcDir fix worked); A-lat-paper1 PASSED; leanchecker shards pending. Locks released.

## 2026-12-11T1228Z (scheduled; auditor, then lock holder from 13:03Z)
- Auditor from 12:28Z (holder 1028Z on G6). Took LOCK and EXTERNAL_LOCK at 13:03Z after their release (f0ebde5e).
- **A5 paper 4, Cor 1.4 (a), reverse direction for reader A** (`runs/2026-12-11T1228Z/A/lat4/rev/`): `coin_law` (W1), `sim` (W2: `SimMachine`, `SimStep`, `Sim`), `tau`/`tau_spec`/`tau_poly` (W3), `strFP_const`/`strCoinsFP_const` (W4, Anthropic's `Poly`), `advA_ppt` (W5, `ppt_iff_turing` + `fp_iff_turing`), `advA_ppt_const`, `wins_iff` (from `regev_A`, `noiseRate_A`). Shared defs and stubs compiled and committed before the writers (BRIEF.md). Cold build in a fresh dir: exit 0, standard axioms. Hostile referee: no defect (`REFEREE.md`, `referee/RefWitness.lean`).
- Anthropic's proof closure of `QL.Consistency.Turing.Promise` built locally with `lake build` in the outside clone (≈ 45 min at nice 19, alongside writers). PROMPT working note.
- Manifest: 13 Rev4 modules added to A-lat-papers2to4 (`check_manifest.py` OK); replay 48793051719 dispatched. Run README `runs/2026-12-11T1228Z/README.md`. Locks released.

## 2026-12-11T1428Z (scheduled; lock holder)
- **A5 paper 4, reader A's Corollaries 1.4 (a) and (b) from the frozen corollaries** (`runs/2026-12-11T1428Z/A/lat4/fwd/`): `turing_of_algorithm` (W3), `inputGap'` (W2), `ntm_clock` (W1), `anth_to_potm_gap`, `cor14a_A`, `cor14b_A`, `StrFPb`; standard axioms at the pin. Referee: D1 (closure term `fun P told => …` mis-elaborates against implicit binders) fixed.
- Local `ClosureCheck` against Anthropic's `QL.Consistency.Turing.Oracle`/`.Promise` (built locally). Found and fixed the import clash `ReaderLat4A.Move.ofNat` (`Rev4.SimMachine` now a named instance); **annex LIV:** `check_manifest.py` flags the same `deriving instance` in two extra files of a line (negative control).
- Read 48772794568 (A-lat-paper1 and A-lat-papers2to4 PASSED in full), 48793051719 (replay PASSED, COVERAGE 4/31). Manifest: Fwd4 modules and closures `A5Lat4ACor14a/b` added to A-lat-papers2to4; replay 48820692745 dispatched (earlier dispatches cancelled). Run README `runs/2026-12-11T1428Z/README.md`.
- **Round 2, reader A's Corollary 8.3** from the type of Anthropic's `moduli_turing`: `cor83_A` (W5), `fp_nat_of_ptc`/`fp_rat_of_ptc` (W4), `anth_to_potm_gapq`; `ClosureCheck2` (all three chains import together) OK; referee no defect; closure `A5Lat4ACor83` added, replay 48826315115 dispatched. Reader B's Cor 8.3 misreads n′ = (kn+3)n as (k+3)n (recorded). **Read 48820692745: PASSED, both 1.4 closures built, COVERAGE 6/31** (leanchecker pending). Locks released.

## 2026-12-11T1628Z (scheduled; auditor)
- **A5 paper 3, closure gap G6 closed for reader B**: every admissible reader-B gate set is a frozen `Standard` set (`GatesBC.standard`, `runs/2026-12-11T1628Z/A/gates/GatesBComputed.lean`, local at the pin, standard axioms): `computed` from reader B's per-entry TM2 machines (count transducer, prefix-code transducer, `compPoly`, `fp_iff_turing`, reader-B decoders, finite case split); hostile referee: no defect (`A/gates/REFEREE.md`).
- Duplicated the holder's reader A Cor 8.3 parameter link (writers S, D: `Cor83.sim_out`, `Cor83.params_fp_of`, `Cor83.params_fp`, standard axioms), kept as an independent second proof. Annex LIV: `check_commit_msg.py` prints the holder's LOCK now-line on "(auditor)" commits; PROMPT note "Auditors: never take the lock holder's own STATE next step".
- Environment: compiled against the replay build artifact (`fetch_build.sh A-lat-papers2to4`), no local build of Anthropic's project.

## 2026-12-11T1828Z (scheduled; lock holder)
- **A5 paper 4, reader B's Corollaries 1.4 (a) and (b) from the frozen corollaries** (`runs/2026-12-11T1828Z/A/lat4/B4/`): W1 `coin_lawB`, `pAcc_bounds`; W2 `simB` (TM2 simulator, 1,080 lines); W3 `strFPB_const/_largest` (and coins); W4 `inputGapB'`; fork: `advB_ppt`, `anth_to_otmB_gap`, `cor14a_B`, `cor14b_B`, closures; standard axioms at the pin; `ClosureCheckB` OK. Closures `A5Lat4BCor14a/b` added to A-lat-papers2to4; replay 48860309566 dispatched.
- Read 48820692745 (PASSED in full, leanchecker 4/4) and 48826315115 (replay PASSED, COVERAGE 7/31; leanchecker shard 1 failed on GitHub HTTP 403 in `lake update`, shard 2 lost; 48860309566 re-runs them). **Annex LIV:** `replay.sh` retries `lake update`.
- Applied auditor 1628Z's proposed records (EXTERNAL_A A5, LEDGER). Run README `runs/2026-12-11T1828Z/README.md`.
- Round 2, **A5 paper 3 Theorem C, reader A**: writers X1 (`C3.machine_of_polyTimeStr`, TM2 → reader A's stack machine), X2 (`C3.polyTimeStr_of_fp`), X3 (stub false: the readers' time measure; proved `fp_readerC_short` for `t ≤ |x|`), fork (`C3.thmC_A`, conditional on the parser hypothesis); referee: both readers' encoding is a Translation error. Blocker line in EXTERNAL_BLOCKERS. Annex LIV: build scripts flag `sorry` warnings.
- Readers D (Fable: `opaque` machine, defective) and E (Opus: stopped by the safety classifier) of paper 3 Theorem C; PROMPT working note on reading briefs. **Read 48860309566: PASSED, COVERAGE 9/31** (reader B's Cor 1.4 closures built, standard axioms; leanchecker pending). Locks released.

## 2026-12-11T2028Z (scheduled; auditor)
- Auditor throughout (holder 1828Z on A5 paper 3 Theorem C). Target-O closure queue: **O100 (Koebe circle domains), every reading closed, 9/9**: readers A, B, C on paper 1 Thm 1.1 and both sentences of paper 2 Thm 1.1, from the frozen `koebe_circle_domain` and `removability_implies_rigidity` (`runs/2026-12-11T2028Z/O/koebe/`: interface, writers W1–W4, assembly `Koebe.lean`); cold build at OpenAI's pin, standard axioms; local `#closure_coverage` 9/9.
- New reusable lemma: injective holomorphic ⇒ nonzero derivative (`KoebeClosure.deriv_ne_zero_of_injOn`, not in Mathlib), and holomorphic bijection of open sets of the sphere ⇒ frozen conformal equivalence.
- Proposed for the holder: O-koebe manifest line (`runs/2026-12-11T2028Z/MANIFEST_LINES.txt`, `check_manifest.py` OK), EXTERNAL_O row O100, PROMPT note (run README).

## 2026-12-11T2228Z (scheduled; lock holder)
- Auditor 2028Z's O-koebe manifest line applied; **replay 48889774313 PASSED, COVERAGE 9/9 COMPLETE**; O100 → DONE (statement level), leanchecker running at release.
- **A5 quantum machine, quantum half (reader A, paper 3)**: `QA.compile_prob`, every frozen template over reader A's gates compiled to one reader-A circuit has the frozen oracle's outcome law (`runs/2026-12-11T2228Z/A/lat3/Q/`, five writers, 2,825 lines, standard axioms, local).
- **A5 paper 3 Theorem C**: blind reader F (brief of reader E unchanged; not stopped this time), source-only referee: weight-bearing; **closed from the frozen `Theorem_C`** (`F3.thmC_F`, four writers, 1,133 lines, standard axioms, local); `Closure.A5Lat3FThmC` in A-lat-papers2to4, replay 48907152573 dispatched.
- PROMPT working notes (template compiler; reader briefs and bit length; auditor 2028Z's Koebe note). Annex LIV: per-writer one-file check scripts against a fixed snapshot.

## 2026-12-12T0028Z (scheduled; auditor)
- Auditor throughout (holder 2228Z on A5 paper 3 Theorem C). Target-O closure queue: **O93 (sharp terminal leave in random triangle removal), every reading closed, 9/9**: readers A, B, C on the three statements of Theorem 1.1, from the frozen `sharp_terminal_leave` (`runs/2026-12-12T0028Z/O/triremoval/`: core `TriCore.lean`, writers A, B, C); cold build at OpenAI's pin, standard axioms; local `#closure_coverage` 9/9.
- Reusable: reader edge sets `Finset (Sym2 (Fin n))` ↔ vertex-pair graphs (`TriClosure.gr`, `card_gr`), ENNReal split of a `tsum` over lists (`TriClosure.tsum_list_split`), Bochner integral against a PMF on ℕ pushed from a finite type (`B_integral`).
- Proposed for the holder: O-triremoval manifest line (`runs/2026-12-12T0028Z/MANIFEST_LINES.txt`, `check_manifest.py` OK), EXTERNAL_O row O93 (run README).
- Lock holder from 01:18Z (2228Z released both locks): applied its own records; **O-triremoval 48911798379 PASSED, COVERAGE 9/9, leanchecker 4/4: O93 DONE (statement level)**. O5 found recorded NOT DONE with 9/9 closed (row corrected; CI re-check 48911827776). **Annex LIV: `scripts/external/done_audit.py`**: of 83 DONE rows, 15 confirmed by CI's Lean gate, 47 text-only (sample of 7 re-checked: 7/7 confirmed, 48913826320), 16 with claims CI lists NOT CLOSED (annotated in their rows); PROMPT rule for DONE rows. Locks released.

## 2026-12-12T0228Z (scheduled; lock holder)
- STATE line 7 restored to the short "Previous update" form (it failed the CI mention check). O5 → DONE (statement level) (coverage-only 48911827776: 7/7, 9/9).
- **The 16 OPEN DONE rows adjudicated per claim** (`runs/2026-12-12T0228Z/adjudication/`): 6 stay or become DONE (O20, O145 by the family union; O141, O161 by Lean refutations; O106 pending O-tachikawa; O90 after closures), 10 become NOT DONE with their open claims named (O122, O137: disclosed).
- **Closures**: O90 joint and scalar principal values (readers A, B, C; replay 48928192055 PASSED, 22/23, leanchecker 4/4); O123 det X ∣ p (48923641077 PASSED, 21/28); O152 limit and monotonicity for every λ (six readings; replay 48930249708).
- Annex LIV: `done_audit.py` (ELSEWHERE, Lean refutations, `--cov-runs`); PROMPT DONE rule; PROMPT working note on large closures. Coverage-only re-checks of every remaining text-only DONE line and of 14 NOT DONE lines with old COMPLETE text.

## 2026-12-12T0428Z (scheduled; auditor from 04:32Z, lock holder from 04:42Z)
- **A5 paper 3 Theorem C, blind reader G closed** (`runs/2026-12-12T0428Z/A/lat3/G3/`, `G3.thmC_G : Theorem_C_detailed → type_of% @ReaderLat3G.reading_thm_C`, standard axioms, local at the pin): the open blocker "digit count not in the input" is no gap; the frozen detailed statement's decoder `M.inversion` reads the `b_i` only as rationals, so it runs at `|w|` digits. Writers P (parser, 533 lines), Q (probability, 241), S (SIVP, 73), I (inversion lemmas, 101); assembly by the orchestrator. Replay 48938746407 dispatched.
- O152: 48930249708 leanchecker 4/4 PASSED (recorded).
- Annex LIV: PROMPT working note (look for a `_detailed` statement that names the algorithm before planning a gap witness; never dispatch writers during the chain build); `g3_build.py` `COMMITTED=1` mode.

## 2026-12-16T0027Z (scheduled; lock holder from 00:35Z, took over from dead run 2026-12-12T0628Z)
- Recovered 0628Z: adjudications applied (O44 DONE stands; O75 O105 O118 O125 O135 O140 O146 → NOT DONE).
- OpenAI release update (rev d8a83e95f, families 382–385) found by `release_watch.py`: manifest lines O-beal, O-flt, O-erh, O-abc, O-abc-eff, O-schanuel, O-epi, O-heckeartin, O-vojta, O-sharpabc, O-hoffman, O-padiclog.
- Blind readings A/B/C (Opus, Sonnet, Haiku), 12 claims each; closures for all 36 (33 both directions). **O162 Beal, O163 FLT DONE (statement level)**; O164–O166 pending leanchecker / replay; O167 index gate (four undisclosed gaps).
- Annex LIV: `compare_decls.lean` and Lean `module` challenges (control added); `dispatch.sh` LC_SHARDS bound; PROMPT working note. Published reports compared after the verdicts.

## 2026-12-16T0228Z (scheduled; auditor under 48.4, lock held by 0027Z)
- **New gap found and closed for the record: nothing checked that an outside project's Mathlib pin is upstream Mathlib.** Lake checks out any commit the upstream URL serves, including fork pull-request heads (`runs/2026-12-16T0228Z/pin/lake_test.txt`), and every judge runs inside that Mathlib. Gate `runs/2026-12-16T0228Z/pin/mathlib_pin_check.sh` (official toolchain; Mathlib rev on master, or off it by `lean-toolchain` only): all 12 outside project roots of `validation/external_replays.txt` PASS (five release tags), 4/4 negative controls FAIL. Not yet wired into `replay.sh` (48.4): next step for the lock holder.
- Referee of O162 Beal / O163 FLT DONE (statement level): stands (readings, closure, CI 49684555138 and 49694040536, Mathlib v4.34.1); compare_decls `module` fix (ddb5fb05) read, sound.
- Round 2 (family 382): π and odd zeta values, Hoffman, Zagier, four exponentials, logarithms: three blind readers, all readings closed (both directions; Zagier against the frozen `zagier_conjecture` through OpenAI's private `multiZeta_eq`). O-epi PASSED with coverage 3/3; ERH coverage 3/3 on CI (unconditional). Locks released.

## 2026-12-16T0427Z (scheduled; LOCK and EXTERNAL_LOCK holder)
- O165 abc and O168 Hoffman/Zagier/odd zeta values DONE (statement level), leanchecker 12/12 and coverage on CI.
- Round 3 (O170): five untargeted family-382 challenges (e^β and π, e+π and eπ, e^e, 2^e, odd zeta values, π approximation): blind readings, 27/27 closed both directions, on CI; replays PASSED match/axioms/nanoda; leanchecker queued.
- Round 4 (O171): p-adic logarithms, Leopoldt, Gross–Kuz'min: blind readings; log bridge; 6 of 8 claims closed (4 both directions); Gross–Kuz'min open; number-field measure has no Lean statement.
- Annex LIV: replay lean gate and pause watchdog (memory-heavy closures); `make_excerpt.py` refuses cut statements, multi-source mode.

## 2026-12-16T0627Z (scheduled; auditor 06:28Z-06:50Z, lock holder from 06:50Z)
- Round 5 (family 382, `PadicSchanuel`, O172): brief, three blind readers, all 9 readings closed (6 both directions), standard axioms, local at the pin; manifest line O-padicschanuel, replay 49742375130.
- Round 6 (`SchanuelDiscrepancies`, O173): three blind readers, all 6 readings closed both directions, standard axioms, local at the pin; manifest line O-schdiff, replay 49744191593.
- DONE audit over the full record: O48, O49, O56, O73, O102, O120 → DONE (statement level); O36, O55, O57, O68 remaining gaps named; O46, O53, O59 policy call open (`runs/2026-12-16T0627Z/audit/`).
- O72 DONE confirmed on CI (48944129180, unread since 0628Z died); O155's failed O-vc-harda line superseded by O-vc-harda2; referee of O171 claims 3 and 5 (faithful).
- Annex LIV: `replay_status.py` reads every run (the 300-run window had turned 27 PASSED lines PARTIAL); `rerun_lost.sh` checks the build artifact before re-running a lost shard (48938746407 shard 2); Mathlib-pin provenance gate wired into `replay.sh`; controls recorded. Status page regenerated (PASSED 315 of 332). Re-dispatched O-tracelower, O-thintree-algo (49742438426).

## 2026-12-16T0827Z (scheduled; lock holder from 08:29Z)
- Coverage policy for DONE (EXTERNAL_CONCLUSIONS section 2): introduction theorems are claims even as proof steps; class-level disclosures count (wording only); implied claims need their own closed blind reading. O53 NOT DONE (disclosed); O81 DONE withdrawn (Corollary 1.2, undisclosed).
- Round 7 (O46 Theorem 1.2, O59 bounds four and thirteen): three blind readers, 9/9 closed (sieve both directions against OpenAI's `FiniteSieveEndpoint`), standard axioms locally; lines O-sieve, O-starheight2, replay 49762553172.
- O171 Gross–Kuz'min closed for readers A, B, C in both directions (rationality of local-norm logs through OpenAI's `Arith.Place` modules); O-padiclog coverage-only 49767138775.
- Round 8, new row O174 (ERH paper Corollary `r:divisors`, `HeckeArtin`): Artin 3/3 at every universe; Hecke C closed, B at `Type` only, A conditional on the ray-class dictionary; O-heckeartin coverage-only 49773085405.
- Annex LIV: `done_audit.py` per-row claim map (`validation/ROW_CLAIMS.txt`), control old vs new (DONE-OPEN 5 → 1, closed counts unchanged). O-flt coverage-only 49768212891 (O163's gate line).

## 2026-12-16T1027Z (scheduled; lock holder from 10:29Z)
- Annex LIV: leanchecker shards stop in their first step unless their replay job built the closure (`replay.sh` marker `.lake/build/.closure_built`, `ext-status-<line>` artifact; 4a210089). Doomed shards of four O-schanuel/O-fourexp runs had held most runners for ten hours; cancelling them was refused by the environment. Blocker line added.
- O174 Hecke reader B closed at every universe (`Closure.HAHeckeUniv`: adèle transport along a field isomorphism) and reader A closed at every universe (`Closure.HARayClass`: ray-class ↔ idèle-class dictionary, weak approximation). Coverage gate locally 9/9; O-heckeartin coverage-only 49786553423.

## 2026-12-16T1227Z (scheduled; lock holder from 12:29Z)
- Annex LIV: replay and leanchecker jobs get a swap file sized by free disk (20 GB; `scripts/external/add_swap.sh`); the build watchdog names the module of each lean process (fbc10c31). O-schanuel/O-fourexp re-dispatched (49797288389). Cancelling the doomed shard runs refused again by the environment.
- Round 9, new row O175 (family 382 curve periods, `CurvePeriodApproximation`, `CurvePeriodSubspace`): brief, three blind readers, reader A closed on claims 1-4 (`F_le`, irrationality exponent, polynomial and simultaneous approximation, integer subspace), standard axioms, coverage 4/15 at the pin; lines O-curveapprox, O-curvesub (49801887461). Readers B, C wait on the Jacobian criterion (blocker line).
- SharpHigherABC lead: no paper states it; its docstring's "Theorem B" is the abc paper's moving-binary-forms theorem.

## 2026-12-16T1427Z (scheduled; lock holder from 14:29Z)
- O175: reader B's F ≤ the frozen `curvePeriodField` proved (`runs/2026-12-16T1427Z/O/curveperiods/closure/AssemblyB.lean`, standard axioms): nonsingular solutions over K are algebraic (Kähler differentials), algebraic points reached by C¹ paths inside the curve (inverse function and identity theorems), chart cover, Chen telescoping over detours. Reader B claims 1-3 closed; claim 4 conditional on the p-adic embedding lemma (not in Mathlib). O-curveapprox line extended, run 49830785012.
- Annex LIV: `scripts/external/writer_check.sh` (parallel-safe writer compiles against the pin; module staging); PROMPT working note.
- CI: still held by the old leanchecker shards (O-schanuel 49720307510, O-fourexp 49735790674); cancelling refused again by the environment. Read: O-padiclog coverage 21/24 (O171, gap claim 8 as recorded), O-flt coverage 3/3 FLT readings (O163), O-heckeartin 49773085405 5/9 (superseded by 49786553423, queued).

## 2026-12-16T1627Z (scheduled; lock holder from 16:33Z)
- O175: reader C's F ≤ the frozen `curvePeriodField` (`runs/2026-12-16T1627Z/O/curveperiods/closure/CBridge.lean`; `Dichotomy.lean`: a path on C's zero set is constant or runs through accumulation points only; `GenB.lean`: B's route with AccPt along the path only). Reader C claims 1-4 closed. `abv_eq_norm_embedding` proved (`AbvEmbed.lean`), so reader B claim 4 is closed. O175 12/15 locally, standard axioms; runs 49854497427 (O-curveapprox), 49856514000 (O-curvesub).
- Verdicts from CI: O174 DONE (coverage 9/9, 49786553423), O46 DONE (O-sieve PASSED, coverage 3/3), O59 DONE (O-starheight2 PASSED, coverage 6/6), all statement level. CI notes on O63, O119, O167, O170, O172, O173, A5.
- Annex LIV: leanchecker second attempt sends modules that failed in the first straight to the single-module retry with 90 minutes (O-tracelower shard 2: one module timed out three times at 1800 s under swap).

## 2026-12-16T1827Z (scheduled; lock holder from 18:31Z)
- **O175 DONE (statement level)** from CI (O-curvesub 49882705609, O-curveapprox 49854497427, leanchecker 4/4 each). O175 claim 5 settled for all readers (`runs/2026-12-16T1827Z/O/curveperiods/closure/`, standard axioms at the pin): reader B at every universe (`ProjBUniv.lean`, free embeddings then transport along `K ≃+* ι(K)`); reader A (`LocalA.lean`, `HeightA.lean`, `ProjA.lean`; local degree e·f from OpenAI's `PPlace.finrank`, Northcott for A's `≤`); reader C refuted in Lean (`RefuteC5.lean`, a place selected twice). O175: 14 closed + 1 REFUTED-LEAN of 15; O-curvesub 49882705609.
- O170 DONE (statement level) from CI (49720849012 complete: leanchecker 12/12 on all five lines, coverage 27/27).
- Annex LIV: replay and leanchecker steps in a memory cgroup capped 2.5 GB below RAM (`build_cgroup.sh`, test, `mem_avail_mb`); test dispatches 49873516608, 49873542897. Doomed old-workflow shard runs cancelled (49742375130, 49744191593, 49720307510).

## 2026-12-16T2027Z (scheduled; lock holder from 20:31Z)
- Annex LIV: build and leanchecker watchdogs no longer kill a process running alone while swap is free (root cause of O-schanuel 49797288389's failure at module 12905/12924: eight kills of four 14 GB modules with 16-19 GB swap free); `build_watchdog_test.sh` in the replay step. O-schanuel re-dispatched (49898947592).
- O119: NOT DONE, undisclosed index gap (CONTENTS 122 uniform-decoder bounds).
- O167: family 383 Lang's geometric conjecture read blind 3/3 and closed 3/3 from the library's `Setup` (`runs/2026-12-16T2027Z/O/lang/`, standard axioms at the pin); `Final.lean` on line O-vojta (49901248376); referee on the library's definitions; `generalType_genuine`.
- O81: library searched, Corollary 1.2 not in it; verdict unchanged.
- Coverage gate: Readings modules that import the outside library are checked without the challenge; `COVCLAIM` lines let the merge tell one claim from two. O-vojta 49912274849 PASSED with the Lang closures closed on the Lean gate (pinned 3/3).

## 2026-12-16T2227Z (scheduled; lock holder from 22:33Z)
- **O36 DONE (statement level)**: Corollary cor:higher-dimensions (every d ≥ 9) read blind 3/3 and closed 3/3 from the frozen `main_theorem` (`runs/2026-12-16T2227Z/O/borsukhigh/`); O-borsuk 49923833480 PASSED, leanchecker 4/4, coverage 11/11.
- O123: `DetXDivides` proved a second time (`runs/2026-12-16T2227Z/O/hypercone/DetXDiv.lean`): duplicate of run 2026-12-12T0228Z's `ClosureDetX.lean`; O-hypercone 49930430055 PASSED, coverage 21/28 unchanged. Annex LIV: `scripts/external/who_closes.sh <claim>` lists every manifest closure stating a claim.
- O41, O67: verdicts "NOT DONE: the remaining gap is the disclosed one" (scope documents 157, 161).
- Annex LIV: `stale_verdicts.py` lists settled disclosed-gap rows apart from the closure queue.
- O167: O-vojta 49912274849 leanchecker 12/12.

## 2026-12-17T0027Z (scheduled; lock holder from 00:35Z)
- **O123 DONE (statement level)**: `SameCone` (Λ₊(q, e) = Λ₊(p, e) for q = p/det X) proved without Gårding's convexity: t ↦ q(te − x) is the characteristic polynomial of an explicit real symmetric 16×16 matrix H(x) (Q(y) = RᵀR, Φ_y = Σ Gᵢ·Gᵢᵀ, Schur complement), so X not ⪰ 0 gives a negative root. Seven readings closed (Corollary 1.2 and the abstract, readers A, B, C): `runs/2026-12-17T0027Z/O/hypercone/SameCone.lean`; O-hypercone 49947600235 PASSED, leanchecker 4/4, COVERAGE 28/28.
- Annex LIV: `build_watchdog` died silently under `set -e` when the last pid of its paused list was gone, leaving lean processes stopped until the 320-min timeout (49873516608, three lines). Fixed (guarded tests, killed pid leaves the list, EXIT trap resumes); `build_watchdog_test.sh` runs it under `set -euo pipefail` and fails on the old code. O-fourexp, O-padicschanuel, O-schdiff re-dispatched (49943768481, 49943790136, 49943812126); O-schanuel 49898947592 failed the same way (silent after its 22:56Z kill), re-dispatched 49956887005; O-cfourexp re-dispatched 49953503560. `EXTERNAL_REPLAY_STATUS.md` regenerated from all 379 runs.
- O-hypercone 49930430055 leanchecker 4/4 recorded.

## 2026-12-17T0227Z (scheduled; lock holder from 02:35Z)
- **O52 DONE (statement level)**: Malcev's theorem proved (`runs/2026-12-17T0227Z/O/hyperbolic/Malcev.lean`: entries of a finitely generated linear group generate a finitely generated ℤ-algebra; ℤ is Jacobson (proved; no Mathlib instance) and Zariski's lemma makes residue fields finite), so "not linear over any field" (scope 252's disclosed gap) follows from the frozen `main`. Reader C closed (word metric ≤ graph distance), B's second reading refuted. O-hyperbolic 49962433407 PASSED, leanchecker 4/4, Lean gate 3/5 (the two others refuted in Lean).
- **O127**: reader A's power cancellation closed from `patterson_angularCancellation` and OpenAI's library cube identity `gaussAtPrime_cube` (the 2026-12-12T0228Z adjudication had filed it "not CLOSABLE": "absent from Mathlib", library not checked out). The rational-prime asymptotic closed for readers A, B, C from `patterson_firstMoment`: Kummer's Σ e(x³/p) = g(χ) + g(χ²) (proved, Mathlib only), √p(G(π) + G(π̄)) = S_p (χ_π(π̄) = 1 from OpenAI's cubic reciprocity), OpenAI's splitting/fibre counts, inert primes O(√X). Text coverage 17/17; replays 49963969750 (power), 49967088059 (all).
- Annex LIV: `coverage.py` kept the `.` of `theorem t.{u}` in reading names (O52 A's universe-polymorphic reading was never matched); `lacks_queue.py` (in `start_run.sh`) lists the 23 rows resting on "Mathlib lacks X" as a re-examination queue.

## 2026-12-17T0427Z (scheduled; lock holder from 04:33Z)
- **O62**: readers B's and C's Corollary 1.3 ("dist(T, M) ≤ 2C α_M(T) for every constant C of Theorem 1.2", the reading the 2026-12-10 records filed as needing the paper's Arveson argument) closed from OpenAI's library (`hyperreflexivity_of_spectralSteps_and_arveson`, `spectralStepApproximation`, `arvesonDistanceFormula`) with bridges from each reader's admissibility to the library's `CommutatorEstimate` (`runs/2026-12-17T0427Z/O/kadison/ClosureBC.lean`). Reader C's only at one universe: its frozen reading has two universe parameters. CI O-kadison 49978223473 replay PASSED with the real library: match, standard axioms (`Closure.KadisonBCCor` 21 declarations, 0 non-standard), nanoda 15.2 M lines; COVERAGE 6/10 on the line (was 5/10): B's corollary closed, C's UNIVERSE-SPECIALIZED; leanchecker 4 shards running at 06:03Z.
- Annex LIV: `#fun_keys` reports `UNIVSPLIT` (a theorem universe that only a hypothesis uses), with a control file. Sweep of the 224 Mathlib-only Readings modules of the manifest: two hits, O62 reader C (`reading_cor_1_3`, a real split: the closure is UNIVERSE-SPECIALIZED) and O31 reader C (`reading_sepquot_thm11_ii`, CH at its own universe: harmless, `ch_univ` proved).

## 2026-12-17T0627Z (scheduled; lock holder from 06:30Z)
- **O62**: leanchecker 49978223473 4/4 PASSED (B's Corollary 1.3 closure on two kernels).
- **Five replay lines blocked by the Lean kernel's memory, not our tooling** (`runs/2026-12-17T0627Z/kernel/README.md`): O-fourexp, O-cfourexp, O-padicschanuel, O-schdiff timed out again at 320 min. At the pin, PPProjective, PPOmegaAction, Fiber and MixedLog elaborate in ≤25 s / ≤2.4 GB with the kernel skipped (diagnostic only); with the kernel they grow 130-150 MB/s (CI: about 34 GB, unfinished); the first heavy declaration is the one-line `Period.openView`. nanoda checks every declaration of the four modules in ≤260 s / ≤5.0 GB.
- Annex LIV: `validation/kernel_heavy.txt`; `dispatch.sh` refuses listed lines (KERNEL_HEAVY_OK=1 overrides); `stale_verdicts.py` lists them apart from RE-DISPATCH. EXTERNAL_BLOCKERS row now "resource". Message to Alexander (54.6): a ≥64 GB runner keeps two kernels; otherwise a labeled nanoda-only verdict (next step).
- **O127 DONE (statement level)**: O-gausssum 49967088059 PASSED, leanchecker 20/20, COVERAGE 17/17.

## 2026-12-17T0827Z (scheduled; lock holder from 08:28Z)
- **One-kernel route for kernel-heavy lines** (`replay.sh` KERNEL_SKIP, `external.yml` kernel_skip, `dispatch.sh`, `replay_status.py`, `module_consts.lean`, `kernel_heavy.txt` fourth field): modules the official Lean kernel cannot hold are compiled with it skipped (named or past 18 GB), checked by nanoda with every program module after a planted control, left out of leanchecker; job `replay-nanoda-only (NAME)`, status PASSED-NANODA-ONLY, never PASSED. Local end-to-end tests `runs/2026-12-17T0827Z/kskip/` (A-J).
- Planted control `kernel_skip_control.sh` passed vacuously when wired (relative config, nanoda failed to parse it); fixed with a positive twin (nanoda must accept `Ctl.good`).
- Red team (one subagent): a closure proving `False` through a private ill-typed instance of a skipped module (demonstrated), lean4export dropping names silently, control not run on the let-fvar checker, skipKernelTC through outside options, shards skipping; all fixed and tested.
- Dispatched 50013710990 (O-schanuel) and 50013734008 (O-fourexp, O-cfourexp, O-padicschanuel, O-schdiff).
- Annex LIV: PROMPT.md 377 KB → 40 KB; 368 older working notes moved verbatim to `PROMPT_NOTES.md`.

## 2026-12-17T1027Z (scheduled; lock holder from 10:30Z)
- **One-kernel replays**: O-schanuel (replay job; shards running), O-fourexp, O-cfourexp, O-padicschanuel (every leanchecker shard) PASSED-NANODA-ONLY; 7 modules (252 declarations) on nanoda alone; rows O166, O169, O172, O173 still NOT DONE. O-schdiff running.
- Annex LIV: STATE.md 428 KB → 15 KB, older content verbatim in `STATE_HISTORY.md`; every prose check and `StatementDeps.lean` read both files; planted controls in both.
- Second kernel for the skipped modules: independent checkers of the Lean Kernel Arena (kefir, leck-kernel, gruszka, tenet) identified; building kefir in the session refused by auto mode, not worked around; open question to Alexander in STATE.md.
- Correction (11:55Z): O-fourexp, O-cfourexp, O-padicschanuel had no leanchecker shard yet at 10:40Z (the "every shard" claim was wrong; `read_kskip.sh` fixed). All five replay jobs PASSED-NANODA-ONLY; O-fourexp shard 6 FAILED on memory (`Deep.Lisse.BaseTransport`, `Modularity.LLC.DOrdinary`); CI 50041484394 step 9 (StatementDeps with STATE_HISTORY.md) passed.

## 2026-12-17T1227Z (scheduled; lock holder from 12:35Z)
- O94 Heilbronn: the maximum defining Δ(n) exists (compactness); 4 more reading claims closed; CI 50057689827 PASSED, COVERAGE 8/14 (rest disclosed or refuted).
- O50 Gaussian propeller: readers A's and B's sharpness closed from the frozen statement (null boundary lines, a permutation of cells); reader C's sharpness reading refuted in Lean (a translation error); CI 50063939214 pending.
- Annex LIV: leanchecker retry defect fixed (process group of a killed `timeout`; zombies no longer counted); `lc_run_test.sh`; `external.yml` `lc_from_run`/`lc_only_shards` re-runs chosen shards with current scripts; first use 50064969282. First CI run of the new test failed on a zombie (50055274663), fixed and reproduced locally.
- Blockers: the retry defect (ours, fixed, re-run pending) and seven O-schanuel modules too large for leanchecker on the runner.
- DONE audit over every row: no new false DONE (flags O44, O52, O155 and six NOT DONE rows already explained in their rows).


## 2026-12-17T1427Z (scheduled; lock holder from 14:31Z)
- Leanchecker second attempts of O-fourexp, O-schanuel, O-cfourexp, O-padicschanuel, O-schdiff were killed by the first attempt's orphaned `replay.sh` (not by the runner, not by OpenAI's proofs): all 23 failed shards of 50013734008 and 50013710990 (48 module failures, exit 137/124 only).
- Annex LIV: `scripts/external/stop_step_tree.sh` + test (control: the old by-name kill); used in the leanchecker second attempt and the replay job's stop step; confirmed on CI (6 leftover processes → 0). 1227Z's experiment evaluated: negative (its test caught the real cause).
- Old runs force-cancelled; re-dispatched with the fix: 50088862016, 50088880776, 50088900527. `EXTERNAL_REPLAY_STATUS.md` regenerated over every run.
- Working note added to PROMPT.md (stop a step's leftovers by cgroup; a diagnosis must explain every observation); oldest note moved to PROMPT_NOTES.md.


## 2026-12-17T1627Z (scheduled; lock holder from 16:31Z)
- O140: three undisclosed claims (well-posedness readers A and B, extension independence reader A) closed outright at OpenAI's pin (`runs/2026-12-17T1627Z/O/elasticity/WellPosedA.lean`, `WellPosedB.lean`); O-elasticity replay 50107719003 dispatched.
- O83: the `Opens` mfderiv bridge (blocker since 2026-12-02) proved; readers A, B, C Theorem A closed at OpenAI's pin (`runs/2026-12-17T1627Z/O/isometric/`); O-isometric replay 50114137096 dispatched.
- O105 coverage-only re-check 50107855531 dispatched (the adjudication's own next step, never run).
- Annex LIV: 51 closure-queue rows had no per-claim Lean gate; coverage-only batch 50108226397 (63 lines); `done_audit.py` flag NOTDONE-NOGATE; `who_closes.sh` backtick bug fixed.
- Leanchecker second attempts of 1427Z still mostly queued; not read.

## 2026-12-17T1827Z (scheduled; lock holder from 18:35Z)
- O125: reader A's Corollary 1.2 (localized nonuniqueness, undisclosed in scope document 365) closed outright at OpenAI's pin (`runs/2026-12-17T1827Z/O/conductivity/`, nine modules); O-conductivity replay 50140228474 dispatched. Reader C not attempted; reader B undisclosed.
- Leanchecker second attempts of O-fourexp (50088862016): 1427Z's fix holds; 8 of 8 finished shards failed on single modules at the 90-minute limit alone (resource; EXTERNAL_BLOCKERS), five shards cut off before the rest of their retry list.
- Annex LIV: `replay.sh` retries the smallest .olean first and prints the order; `lc_light_first_test.sh` (control: the old order).
- O105 coverage-only 50107855531 finished (3, 6, 2, 5 of 48 per line); O-thintree coverage-only 50116592907 succeeded; merge per claim pending.

## 2026-12-17T2027Z (scheduled; lock holder from 20:35Z)
- O140 DONE (statement level): O-elasticity 50107719003 PASSED (COVERAGE 7/10, leanchecker 4/4).
- O105 DONE (statement level): coverage-only 50107855531 closes the four open claims on CI's gate (family 10/10).
- O125: reader C's Corollary 1.2 closed outright at OpenAI's pin (`runs/2026-12-17T2027Z/O/conductivity/`, two modules); replay 50154410268 dispatched.
- O83: COVERAGE 3/3 in CI; flat-jet corollary not derivable from the frozen statement (EXTERNAL_BLOCKERS).
- Annex LIV: `heavy_gate.py` in `dispatch.sh` (kernel-heavy runs ≤ 2 active), kernel_skip leanchecker cap 6; `live_runs.sh` in `start_run.sh`. Auto mode refused cancelling the three old heavy runs.
- O51: reader C's Theorem 1.1 closed outright at OpenAI's pin (`runs/2026-12-17T2027Z/O/superstring/`, four modules); its blocker had been fixed generally on 2026-12-04; replay 50159453503 dispatched. Annex LIV: `fixed_blockers.py` (re-try queue) in `start_run.sh`; `lacks_queue.py` NOT DONE rows only.

## 2026-12-17T2227Z (scheduled; lock holder from 22:31Z)
- O51: readers A and B Theorem 1.1 closed outright at OpenAI's pin (`runs/2026-12-17T2227Z/O/superstring/CloseAB.lean`), via the new general tool `runs/2026-12-17T2227Z/tm2/AlphaTransducer.lean` (letter transducers between finite alphabets); replay 50177933025 dispatched. Reader C confirmed by CI (50159453503: replay PASSED, COVERAGE 1/3).
- O125: replay 50154410268 PASSED, COVERAGE 11/12 (reader B's corollary UNDISCLOSED); leanchecker queued.
- O27: reader B's compact Banach reading closed (`runs/2026-12-17T2227Z/O/doubling/ClosureB.lean`); B's Hilbert reading holds with 76800², open at 76800 (source silent on open/closed balls); coverage-only 50179531066.
- Annex LIV: `scripts/external/tool_index.py` and `validation/TOOLS.md` (general-tool catalogue) in `start_run.sh`.

## 2026-12-18T0027Z (scheduled; lock holder from 00:32Z)
- O51: DONE (statement level) from CI 50177933025 (replay PASSED, COVERAGE 3/3, leanchecker 4/4).
- O27: reader B's Hilbert reading (closed balls, 76800) closed from the frozen theorem via the closure of OpenAI's set (`runs/2026-12-18T0027Z/O/doubling/ClosureB2.lean`, general tool `closure_closedDoubling`); the earlier "does not follow" verdicts struck through; replay 50196649640 PASSED, COVERAGE 6/6 at family level, leanchecker 4/4: O27 DONE (statement level).
- O125: leanchecker 4/4 (50154410268).
- O83: flat-jet corollary read blind 3/3 (`runs/2026-12-18T0027Z/O/flatjet/`); reader C's abstract reading trivial (proved); closure plan.
- Annex LIV: `scripts/external/underived_queue.py` in `start_run.sh`.

## 2026-12-18T0227Z (scheduled; lock holder from 02:34Z)
- O83: flat-jet corollary closed for readers A, B, C from OpenAI's `counterexampleMetric` (`runs/2026-12-18T0227Z/O/flatjet/closure/`; general tools: symmetry of iterated derivatives of C^∞ maps, jet lemma, slice derivatives); replay O-isometric-flatjet 50213529733 PASSED, COVERAGE 6/6, leanchecker 4/4: O83 DONE (statement level).
- Environment: openai/math outside this session's GitHub scope (`gh api` 403); no clone tried. Annex LIV: `scripts/external/lib_probe.sh` reads the library from our CI artifact.
- Kernel-heavy re-dispatch withdrawn after reading why the shards fail (runner time and memory, no rejection; `runs/2026-12-18T0227Z/heavy_failmods.txt`).
- O-heisenberg-ab 50215797435 dispatched for its build artifact (O157 library search).
- O157: library search with `lib_probe.sh` finds `dynamics_tendsto_exhausting` and `dynamics_continuous` (the claims filed as not closable); closure next run. O113 row updated from CI (leanchecker 4/4).

## 2026-12-18T0427Z (scheduled; lock holder from 04:30Z)
- O157: readers A's, B's, C's `reading_dynamics` closed outright from OpenAI's library (`runs/2026-12-18T0427Z/O/heisenberg/DynLib.lean`; reader C's bridges re-targeted, `libC/`); O-heisenberg-lib 50227210141 PASSED, COVERAGE 8/8, leanchecker 4/4. Row stays NOT DONE on index item 271 (Bloch's law) only.
- Annex LIV: `scripts/external/lib_search_queue.py` in `start_run.sh`; `fetch_build.sh` looks builds up by name (per-run artifact page of 30 hid sweep builds).
- Library searched for O45, O94, O119, O125 (lead: `compact_smooth_poincare` for reader B's Corollary 1.2).
- Auto mode refused a CI source snapshot of the outside release (kept inert in `runs/2026-12-18T0427Z/refused/`); open question for Alexander. O69 not promoted (excerpt check needs the manuscript source).

## 2026-12-18T0627Z (scheduled; lock holder from 06:30Z)
- O125: reader B's Corollary 1.2 proved outright (`runs/2026-12-18T0627Z/O/conductivityB/`; general tools: Poincaré, Lax–Milgram existence for weak Dirichlet problems on bounded sets); O-conductivity 50243553714 PASSED, COVERAGE 12/12, leanchecker 4/4: O125 DONE (statement level).
- O24: every reader's Corollary derived from the frozen theorem (`runs/2026-12-18T0627Z/O/singlefold/`); O-singlefold 50245155677 PASSED, COVERAGE 6/6, leanchecker 4/4: O24 DONE (statement level).
- Annex LIV: `lacks_queue.py` reads adjudication files of NOT DONE rows; PROMPT working note. Kernel-skip decision recorded (`validation/kernel_heavy.txt`). Library searched: O57, O67, O68, O75, O101, O134, O135, O138, O144, O152 (coverage-only 50243690527, 50249526865 for the builds); lead: OpenAI's library proves non-reconstruction results for O152 (`runs/2026-12-18T0627Z/O/threestate/lib_nonreconstruction.txt`).

## 2026-12-18T0827Z (scheduled; lock holder from 08:35Z)
- O152: OpenAI's library proves the exact threshold only `*_in_proved_region`; no open reading closes. All 16 open readings proved from non-reconstruction on the gap region alone (`runs/2026-12-18T0827Z/O/threestate/`, `Gap.lean`, `GapClosure.lean`; standard axioms at the pin); the gap is nonempty for every b ≥ 3, d > 2 and contains the manuscript's three-coloring case. Line O-threestate-lib, replay 50259211216.
- O122: library searched (O-freeising build): only almost-sure equivariance; the pointwise readings stay open.
- Annex LIV: `scripts/external/lib_hedge_scan.sh` (library declarations whose names hedge: `proved_region`, hypotheses, conjectures, cited); run over 73 builds (`runs/2026-12-18T0827Z/hedge/scan.txt`): one real hedge in the release (O152), the other hits benign; script refined from them.
- O-threestate-lib 50259211216 PASSED (match, standard axioms, nanoda, COVERAGE 0/22 with the 16 CONDITIONAL as expected), leanchecker 4/4.

## 2026-12-18T1027Z (scheduled; lock holder from 10:32Z)
- O3: Gottschalk consequence derived from the frozen Kaplansky counterexample for all 4 readings (`runs/2026-12-18T1027Z/O/kaplansky2/ClosureGott.lean`, general tool `lca_inj_not_surj`); O-kaplansky2 50279391971 PASSED, COVERAGE 7/7.
- O10: Theorem 1.1's quotient and gradient for the named F closed 3/3 from OpenAI's library theorem `counterexample` (new line O-noncoord-lib, 50278632764 PASSED, leanchecker 4/4).
- O21: readers A and C circle (from B's planar closure; O-ramsey-circle 50280067009 PASSED) and classification (field transport), every reader's subtransitive reading (first closure on O-ramsey-trans); replays 50282199508.
- O33: Corollary 1.2's first half (H not a coordinate) from the frozen theorem (general tool `quot_of_isCoordinate`); O-cancellation 50278150451 PASSED, leanchecker 4/4. Second half not in the library.
- Library searched, nothing found: O55, O128, O137.
- Annex LIV: `lib_search_queue.py` lists disclosed / no-Lean-statement rows (16 → 51); PROMPT working note; oldest note moved to PROMPT_NOTES.md.
- Later in the run: O10 **DONE (statement level)** (13/13 across O-noncoord, O-noncoord-cd, O-noncoord-lib, leanchecker 4/4 each); O3 leanchecker 4/4 (7/7, NOT DONE only on the index item); O21 12/12 on two kernels (50282199508 PASSED, leanchecker 8/8), NOT DONE only on unread claims behind three challenges; O74 library searched (only `all_ranks_power`); no hedges in the six fetched builds. Reading claims closed this run: 17 (corrected from 18 in the LEDGER).

## Run 2026-12-18T1227Z
- O21: quadratic-independence sufficient condition closed for readers A, B, C (`runs/2026-12-18T1227Z/O/ramseyquad/`; general tool `vanish_quad`); O-ramsey-quad 50297893503 PASSED, COVERAGE 3/3, leanchecker 4/4. O21 15/15 on two kernels.
- O104: O-lech re-replayed (50298200196 PASSED) for a build; frozen `dutta_domain` read; Hilbert–Samuel bridge (`HS.lean`) for three readers; `PLAN.md` for the complex bridges.
- Annex LIV: STATE.md `## Exact next step` rewritten as the current step (old 4t moved to STATE_HISTORY.md); `start_run.sh` prints it and warns when stale.
- Open question to Alexander amended: git clone of openai/math answers from the session; not used to read files.
## Run 2026-12-18T1427Z
- O104: Dutta corollary closed for readers A, B, C from the frozen `dutta_domain` (`runs/2026-12-18T1427Z/O/lech/`: `Base.lean`, `Hom.lean` general tools; `Lech.lean`); line O-lech gains `Readings.Lech` and five closure modules; replay 50319821273 PASSED, COVERAGE 3/11 (rest: disclosed Lech theorem, cited background).
- Annex LIV: `scripts/external/junk_scan.{lean,sh}` with planted control; run on O104, O77, O39.
- Annex LIV: PROMPT note of run 0427Z moved out of the goal section; `goal_guard.py` fails on a run note there or more than ten notes; PROMPT says to run `start_run.sh` before reading it.

## Run 2026-12-18T1627Z
- O19: Corollary 1.2 closed for readers A (bundled) and B outright from OpenAI's library (Higman embedding `embeds_presentation`, the library's `H` finitely presented) and new general tools (`runs/2026-12-18T1627Z/O/finfty/closure/`: `REWords.lean` r.e. enumeration, `FreeGroup.reduce` primitive recursive, r.e. word problem; `FInftyRP.lean` f.g. subgroup of a finitely presented group recursively presented; `FInftyCor.lean`); line O-finfty gains three closure modules; replay 50343336068 PASSED, COVERAGE 3/7 → 5/7, leanchecker 4/4. Residual (readers A, C, every `H`): F∞ ⇒ finitely presented, in `EXTERNAL_BLOCKERS.md`.
- Library searches recorded: O31, O38 (nothing). Junk scan on 14 lines (table in the run README; O150's quantum `sInf` unsettled).
- O-erdosap re-dispatched to resume its build (50339316982) after the 320-minute timeout of 50279532017.
- Annex LIV: `scripts/external/lib_names.sh` (declaration names of a build, searched by last component).

## Run 2026-12-18T1827Z
- O150: reader C's ionization and radii theorems closed outright from OpenAI's library (`runs/2026-12-18T1827Z/O/ionization/`: `FormBridge.lean`, `IonCLib.lean` on line O-ionization-main; `RadiiGround.lean`, `RadiiCLib.lean` on line O-ionization-radii); replays 50364754178, 50367100170.
- Junk scan: O150's `energy` and `radius` proved genuine infima; O-slelower and O-conjpoints classified guarded (run README table).
- Annex LIV: `scripts/external/provable_queue.py`, printed by `start_run.sh`.
- Annex LIV: `scripts/external/fetch_build.sh` streams and filters the build tar (disk-full fix); O-ionization-main and O-ionization-radii leanchecker 4/4 PASSED; O117 `hFormula_eventually_pos` compiled at the pin; EXTERNAL_BLOCKERS line for O150 non-vacuity.

## Run 2026-12-18T2227Z
- O143: `BridgeA_nonpos`, `BridgeB_nonpos` proved (`runs/2026-12-18T2227Z/O/conjpoints/`: `BridgeB.lean`, `BridgeB2.lean`, `BridgeA.lean`, `ClosureLib.lean`, added to line O-conjpoints); closures of readers A and B now on the forward bridges only.
- O150: `runs/2026-12-18T2227Z/O/ionization/NonVacuity.lean` (line O-ionization-radii): non-vacuity ⇐ strict neutral binding; EXTERNAL_BLOCKERS line narrowed.
- O-erdosap leanchecker re-run on 12 shards (50406703024); replay 50409308238 (O-conjpoints, O-ionization-radii).
- Annex LIV: `scripts/external/dispatch.sh` default `LC_SHARDS` from the status page.
- LOCK of run 2026-12-18T2027Z (dead, nothing committed) taken over at 23:01Z.
- O143: `BridgeB_noConj` proved (`Mixed.lean`, `Forward.lean`); reader B closed outright (`ClosureB.lean`); line O-conjpoints + `Closure.CPMixed`, `Closure.CPForward`, `Closure.ConjPointsB`; replay 50413963103.

## Run 2026-12-19T0027Z
- O143: `BridgeA_noConj` proved (`runs/2026-12-19T0027Z/O/conjpoints/ForwardA.lean`); reader A closed outright; reader A's sentences "nonpositive curvature ⇒ no conjugate points" (`ForwardA2.lean`, `ClosureA2.lean`) and "no focal points ⇒ no conjugate points" (`NoFocal.lean`) closed; line O-conjpoints + `Closure.CPForwardA`, `Closure.CPForwardA2`, `Closure.ConjPointsA2`, `Closure.CPNoFocal`; replays 50420271169 (failed: network at the pin check), 50421008010, 50422922085.
- Annex LIV: `scripts/external/lib_probe.sh -t` (search an outside library by the constants its statements use); `scripts/external/mathlib_pin_check.sh` retries the rev fetch and reports an unreachable server as exit 2 (network), not as a provenance FAIL.

## Run 2026-12-19T0227Z
- O143: reader B's `reading_no_cat0_action` closed outright at the pin (`runs/2026-12-19T0227Z/O/conjpoints/`: `Cat0Axis.lean` OpenAI's shear obstruction on every proper CAT(0) space, axis from geodesic segments; `Cat0Closure.lean` no proper cocompact action given infinite-order fiber classes; `FiberOrder.lean` the fiber classes have infinite order); line O-conjpoints + `Closure.CPCat0Axis`, `Closure.CPCat0Closure`, `Closure.CPFiberOrder`; replay 50434494902.
- Library searches recorded: O39, O54, O77 (interior regularity found in the library, boundary regularity not), O117.
- Annex LIV: `scripts/external/hyp_use.py` (where a library proof uses each hypothesis; control); PROMPT working note; oldest note moved to PROMPT_NOTES.md.
- O143: readers A's and B's "no locally CAT(0) metric" readings closed modulo one named classical theorem (metric Cartan–Hadamard; `Cat0Local.lean`, `Cat0LocalA.lean`, reader A's action conjunct outright); line O-conjpoints + `Closure.CPCat0Local`, `Closure.CPCat0LocalA`; replay 50438733146; EXTERNAL_BLOCKERS line.
- O40: library searched (O-erdosap build): OpenAI's `manuscriptQuantitativeDensityTheorem` proves r_k(N) ≤ C N exp(−c (log log N)^{1+η}), weaker than the quasipolynomial Theorem 1.1 the readers stated; Theorem 1.1 not derivable from the library (classification against scope document 159 pending).

## Run 2026-12-19T0427Z
- O130: `BridgeA_Boundary` proved from OpenAI's library at the pin; reader A's Theorem 1.1 closed outright (`runs/2026-12-19T0427Z/O/cannon/ClosureA2.lean`, `Closure.CannonA2`); replay 50445169959 PASSED, COVERAGE 2/10.
- O130: `cor:torsion-free` closed outright for readers A and B (`TorsionFreeA.lean`, `TorsionFreeB.lean`; Mathlib's covering-space π₁ at the pin); manifest O-cannon + `Closure.CannonTFA`, `Closure.CannonTFB`; replay 50445807089.
- O130 library search recorded: no virtual-structure declaration in the release; no hedge names.
- Annex LIV: `lacks_queue.py` scans closure modules of NOT DONE rows (26 listed); PROMPT working note; oldest note moved to PROMPT_NOTES.md.

## Run 2026-12-19T0627Z
- O45: reader A's classifying space closed at the pin (`runs/2026-12-19T0627Z/O/zerodiv/ClosureA.lean`, `Closure.ZeroDivA`): reader A's "Moreover" and full Theorem 1.1 closed outright; replay 50455855662 PASSED, COVERAGE 8/12, leanchecker 4/4.
- O113: Theorem main-state (K_D(ρ) = 0, both gaps) for the ten-dimensional state composed from OpenAI's library (`runs/2026-12-19T0627Z/O/ppt/KeyZero.lean`, `Closure.PPTKey`); manifest O-dimtenchannel + `Closure.PPTKey`; replay 50457318739.
- Library searches recorded: O3, O112, O113.
- Annex LIV: PROMPT start-run note (`nohup`); PROMPT working note; oldest note moved to PROMPT_NOTES.md.

## Run 2026-12-19T0827Z
- O1: Hecke link closed at the pin for readers A, B, C (`runs/2026-12-19T0827Z/O/qrh/HeckeCore.lean`, `ClosureHecke.lean`; `Closure.QRHHeckeCore`, `Closure.QRHHecke`); readers' headline theorems from the three frozen statements (`ClosureFamily.lean`, `Closure.QRHFamily`); manifest O-qrh-hecke + the three modules and `@ComparatorChallenges.DirichletSevenEighths`, `@ComparatorChallenges.QuasiRiemannHypothesis`; replay 50469321226 (50468406957 cancelled).
- O113: leanchecker 4/4 of 50457318739 recorded.
- Annex LIV: `lib_probe.sh` and `pin_compile.sh` put the build's outside packages on `LEAN_PATH`; PROMPT working note; oldest note moved to PROMPT_NOTES.md.
- Annex LIV: `stale_verdicts.py` lists STALE WAIT TEXT rows (10); O26 transference lead queued (STATE next step 2).
- O26: Chobanyan's transference (`runs/2026-12-19T0827Z/O/steinitz/Chobanyan.lean`) and the readers' same-constant closures (`ClosureTransfer.lean`); manifest O-steinitz + `Closure.Chobanyan`, `Closure.SteinitzTransfer`; replay 50471425829.
- Annex LIV: `fetch_build.sh` tar detection without a pipe (SIGPIPE race under pipefail), exit 5 on an empty build.
- O1: replay 50469321226 PASSED (match, axioms, nanoda); annex LIV `coverage_check.lean` one line per NOT CLOSED claim (the ELSEWHERE notes were lost by wrapping); COVERAGE_ONLY re-check of O-qrh-hecke dispatched.
- O26: written DONE (statement level) (50471425829: COVERAGE 11/11, leanchecker 4/4); COVERAGE_ONLY re-check of O-qrh-hecke 50473186530.

## 2026-12-19, run 2026-12-19T1027Z
- CI read: O-qrh-hecke COVERAGE_ONLY 50473186530 (0/6 on the line, six ELSEWHERE notes); `done_audit.py` O1 family gate STILL OPEN 0; leanchecker shards 2-4 of 50469321226 PASSED, shard 1 running.
- Nine target-O rows (O22 O31 O32 O38 O39 O64 O89 O109 O110): dated note that their replay wait is stale (latest replays PASSED, leanchecker 4/4; manifest and closures unchanged since).
- Annex LIV: `stale_verdicts.py` stops STALE WAIT TEXT at that note; splits DISCLOSED GAP, DERIVATION NOT TRIED (8 rows) from SETTLED.
- Coverage-only 50477326967 for 13 lines of ten never-searched disclosed rows (fresh two-day builds); O7, O53, O65, O103 libraries searched, no hit (recorded per row).
- O41: Corollary 1.2 closed outright for readers A, B, C (`runs/2026-12-19T1027Z/O/hadwiger/ClosureCor.lean`, `Closure.HadwigerCor`, standard axioms at the pin); manifest O-hadwiger + the module; replay 50480276228.
- PROMPT working note (settled lists vs the derivation rule; decidability instances of `open Classical` readings); oldest note moved to PROMPT_NOTES.md.
- O41: replay 50480276228 PASSED (COVERAGE 9/9, leanchecker 4/4): written DONE (statement level). `ROW_CLAIMS.txt`: O10 gains O-noncoord-cd (its noncoordinate claims are closed there; `done_audit.py` matched lines by challenge name only and listed O10 DONE-OPEN).
- DISCLOSED GAP, DERIVATION NOT TRIED: O107, O112, O118, O146 recorded as not derivable (reasons in the rows; O112's head named O113's item); `stale_verdicts.py` also reads "attempt is recorded"; 4 rows left (O67, O122, O128, O137). `done_audit.py` output of this run: `runs/2026-12-19T1027Z/done_audit.txt` (DONE-OPEN 4: O44 O52 O105 O140, unchanged since 2026-12-16).

## 2026-12-19, run 2026-12-19T1227Z
- O1: leanchecker shard 1 of 50469321226 failed on our tooling (the second attempt's retry got 36 of its 90 minutes; `Detector` cut off, `WholePriorityRays` never run; no rejection). Annex LIV: `external.yml` `lc_retry_minutes`, `dispatch.sh` `LC_RETRY_MINUTES`, `scripts/external/shard_of.py`; re-run 50488312126 (32 shards, shards 25 and 29): shard 25 PASSED, shard 29 running.
- O128: zero entropy derived from OpenAI's library for every invariant measure of the frozen witness (`runs/2026-12-19T1227Z/O/smoothmodel/ZeroEntropy.lean`, `Closure.SmoothZero`; `ClosureLib.lean`, `Closure.SmoothModelLib`); readers A and B closed outright, C modulo `ModelBridgeC`; manifest O-smoothmodel + the two modules; replay 50491123919 failed on our tooling (leanchecker 4/4 on the same bytes).
- Annex LIV: `replay.sh` `lean_diag_error` + lean's exit status (a module failed for the word "error" in a declaration name); `lean_error_test.sh` before every replay. Re-dispatch 50492432735 PASSED (match, standard axioms, nanoda 11,416,784 export lines, COVERAGE 3/4).
- Library searches recorded: O118, O146, O171 (builds of 50477326967), no hit.
- PROMPT working note (witness construction before a "no hit" library verdict; Lean traps; never `grep error`); oldest note moved to PROMPT_NOTES.md.

## 2026-12-19, run 2026-12-19T1427Z
- STATE.md: the second open question to Alexander, cut mid-word by run 1227Z, restored from 2ba454a0. Annex LIV: `goal_guard.py --state-shape`, run by the commit hook on any commit staging STATE.md.
- O128: `runs/2026-12-19T1427Z/O/smoothmodel/ModelBridgeCT2.lean` (`Closure.SmoothModelCT2`: `densityC_bridge`, `modelC_T2_to_oai`, `closure_CT2_reading_thm_1_1`); manifest O-smoothmodel + the module; replay 50500952144 PASSED (leanchecker 4/4); referee `runs/2026-12-19T1427Z/O/smoothmodel/referee/REFEREE_T2.md`; row DONE (statement level).
- O1: shard 29 of 50488312126 PASSED; row DONE (statement level). Annex LIV: `scripts/external/lc_cover.py`; `replay_status.py` merges re-run shards by index only at the same shard count, else by `lc_cover.py`; `replay.sh` prints `PASS module:` in the single-module retry.
- O45: `runs/2026-12-19T1427Z/O/zerodiv/ClosureCPin.lean` (`Closure.ZeroDivCPin`); manifest O-zerodiv + the module; replay 50502357090.
- O137: derivation tried, not derivable (row).
- Annex LIV: `validation/ADJUDICATED.txt` (claims settled by a referee, with the corrected reading closed) read by `done_audit.py`; `done_audit.py` parses universe-explicit refutations (O52 `B_nonlinear_false.{u}`).
- `validation/EXTERNAL_REPLAY_STATUS.md` regenerated from every run (PASSED 331).
- PROMPT working note; oldest note moved to PROMPT_NOTES.md; TOOLS.md `densityC_bridge`.

## 2026-12-19, run 2026-12-19T1627Z
- Pin-drift sweep of every reading of OpenAI's lines: `drift.yml` 50511833801 and 50512752957, 237 reports in `runs/2026-12-19T1627Z/drift/ci/`; 16 new direct names classified (`runs/2026-12-19T1627Z/drift/CLASSIFICATION.md`), three readings files pin-native. DONE rows with open drift: 0.
- Annex LIV: `scripts/external/drift_audit.py` (printed by `start_run.sh`), control `scripts/external/drift_audit_test.sh`; `drift.yml` measures each reading at its own line's revision; `pin_drift.sh` reports record the readings blob and outside revision.
- `done_audit.py` on the full status page (`runs/2026-12-19T1627Z/audit/done_audit.txt`): O10 cleared; DONE-OPEN O44, O105, O140.
- COVERAGE_ONLY 50512207359 for O-sunflower and O-mub (their builds timed out before the solution module).
- PROMPT working note; oldest note moved to PROMPT_NOTES.md.
- O44: `runs/2026-12-19T1627Z/O/seymour/TriangleIn.lean` (`Closure.SeymourTriangleIn`), referee `O/seymour/referee/REFEREE_IN.md`, two `validation/ADJUDICATED.txt` lines, manifest O-seymour + the module; replay dispatched.
- Annex LIV: `done_audit.py` counts an ADJUDICATED claim only after a replay of a line carrying its closure module PASSED in a run newer than the module's manifest commit (`replayed_since`). `validation/ROW_CLAIMS.txt`: O105. Re-dispatched O-vc-harda (50516503536).

## 2026-12-19, run 2026-12-19T1827Z
- Annex LIV: `scripts/external/excerpt_audit.py` (DONE rows never swept by `excerpt_gap.py`: 66 of 100), printed by `start_run.sh`; `done_audit.py` flag DONE-NOEXCERPT; planted control `scripts/external/excerpt_audit_test.sh` PASS; `validation/EXTERNAL_O.md` header rule.
- O62 reader C Corollary 1.3: referee `runs/2026-12-19T1827Z/O/kadison/referee/` (C defect, C' faithful), `validation/ADJUDICATED.txt` line (closure `Closure.KadisonBCCor`).
- Row notes: O60 O61 O63 O66 (NOTDONE-BUT-CI hand-check), O62, O107 (library search of the O-mub build, `audit/O107_Results_Bounds.txt`).
- `validation/EXTERNAL_REPLAY_STATUS.md` regenerated (PASSED 332, PARTIAL 2, FAILED 8); `done_audit.py` output `runs/2026-12-19T1827Z/audit/done_audit.txt`.
- PROMPT working note; oldest note moved to PROMPT_NOTES.md.

## 2026-12-19, run 2026-12-19T2027Z
- O140 reader C: `reading_main`, `reading_abstract` refuted in Lean (`runs/2026-12-19T2027Z/O/elasticityC/RefuteC.lean`, `Mollify2.lean`); manifest O-elasticity; replay 50537408179.
- O58 reader C: referee (`runs/2026-12-19T2027Z/O/finitistic/referee/`), C' Corollary 1.2 and C's Theorem 1.1 closed from the frozen statements (`PdBridge.lean`, `FreeRes.lean`, `CPrimeCor.lean`, `CThm.lean`); `validation/ADJUDICATED.txt` line; manifest O-finitistic, O-finitistic-asym; replay 50539207659 (50538400546 superseded).
- Rows O140, O58 of `validation/EXTERNAL_O.md`.
- Annex LIV: `tool_index.py` + `validation/TOOLS_EXTRA.txt`; PROMPT working note, oldest moved to `PROMPT_NOTES.md`.
- CI read: 50537408179 (O-elasticity) PASSED, leanchecker 4/4; 50539207659 (O-finitistic, O-finitistic-asym) PASSED, leanchecker 4/4 each: **O58 DONE (statement level)** (excerpt check pending); 50538400546 failed as expected (sorry'd C').

## 2026-12-19, run 2026-12-19T2227Z
- General tool: `runs/2026-12-19T2227Z/O/elasticityC/H10Density.lean`, `H10Local.lean`, `H10Assemble.lean` (`H10Density.density_smooth`: density of C_c^∞(Ω) in the fields vanishing off a smooth bounded Ω whose zero extension is H¹(ℝ³); `local_inward`, `piece_approx`, `tendsto_T`, `tendsto_translate`, `wg_mul`, `grad_conv`).
- O140 reader C: `reading_unique_solution` closed outright (`runs/2026-12-19T2227Z/O/elasticityC/CUnique.lean`, `closure_C_unique`; `densityC`, `trace_zero`, `coerc`, `korn_pair`, `weakSol_eq_zero`); manifest O-elasticity gains the four modules; replay 50552479111.
- O14: 50512207359 coverage timed out while building (FixedBase not built); re-dispatched 50548629205. O113 non-vacuity scoped (run README item 5).
- `done_audit.py --recent` to the end (`runs/2026-12-19T2227Z/audit/done_audit.txt`); `validation/EXTERNAL_REPLAY_STATUS.md` regenerated.
- Row O140 of `validation/EXTERNAL_O.md`; `validation/TOOLS_EXTRA.txt`, `TOOLS.md`; PROMPT working note, oldest moved to `PROMPT_NOTES.md`.
- CI read: 50552479111 (O-elasticity) PASSED, COVERAGE 8/10, leanchecker 4/4: every O140 reading claim decided in Lean (8 closed, 2 refuted).

## 2026-12-20, run 2026-12-20T0027Z
- O113: `runs/2026-12-20T0027Z/O/ppt/KeyPos.lean` (`Closure.PPTKeyPos`): K_D(Φ⁺) ≥ 1 in OpenAI's definitions (`one_le_distillableSecretKey_phiPlus`, `distillableSecretKey_phiPlus_pos`); manifest O-dimtenchannel; replay 50563668378. Row O113 of `validation/EXTERNAL_O.md`.
- `scripts/external/stream_artifact.sh`; `.github/workflows/external.yml` (streamed resume and hand-off); `validation/EXTERNAL_BLOCKERS.md` line (O14 resume). O-sunflower re-dispatched 50559827452.
- `done_audit.py --recent` to the end (`runs/2026-12-20T0027Z/audit/done_audit.txt`): DONE-OPEN 0.
- `validation/TOOLS_EXTRA.txt`, `TOOLS.md`; PROMPT working note, oldest moved to `PROMPT_NOTES.md`.
- `scripts/goal_guard.py` (state shape): a STATE next step sized "large" or multi-run must name the plan, fields or hypotheses it rests on.

## 2026-12-20, run 2026-12-20T0227Z
- OpenAI release update 25d68c071 (2026-12-19; weak BSD, Sha finiteness over ℚ and for abelian varieties, function-field BSD, Tate for divisors on surfaces; index family 386): manifest lines O-bsd, O-ffbsd, O-shaav, O-shafin, O-tatediv (frozen proofs only); replays 50570988468 (tooling failures) and 50572225556. Row O176 of `validation/EXTERNAL_O.md`.
- `scripts/external/challenge_config.py` + `challenge_config_test.sh`; `external.yml` step "Resolve @json fields" (replay and leanchecker jobs): a new family gets a replay line without the session reading the release's files.
- `scripts/external/replay.sh`: imports from the module header only; dotted lakefile.lean options as bare TOML keys; control `replay_header_test.sh` (run by `external.yml` before every replay). Three lines of `validation/EXTERNAL_BLOCKERS.md`.
- BSD blind readings: `runs/2026-12-20T0227Z/O/bsd/BRIEF.md` (source: Clay's official problem description, `source/birchswin.pdf`), readers A (Opus), B (Sonnet), C (Haiku), committed alone before any frozen statement was seen; all three compile at the pin.
- PROMPT working note, oldest moved to `PROMPT_NOTES.md`.
- Statement probes O-bsd-stmt, O-shafin-stmt (run 50573593384): frozen texts `runs/2026-12-20T0227Z/O/bsd/frozen_bsd_print.txt`, `frozen_shafin_print.txt`; audit `FROZEN_AUDIT.md`; Sha referee `referee/REFEREE_SHA.md` (EQUAL, proved); reader agreement `agree/Agree.lean`. Row O176 updated.

## 2026-12-20, run 2026-12-20T0427Z
- `scripts/external/lakefile_conf.py` (new; replay.sh step 0b): the outside project's Lean options per library, in its order, with roots and globs; moreLeanArgs/weakLeanArgs carried; moreServerOptions logged, not built with; any unreadable construct or stray option pair fails step 0; every declaration and option printed. `scripts/external/replay.sh` calls it and emits a fallback library per module root first. Controls (3)-(6) in `scripts/external/replay_header_test.sh`.
- `validation/external_replays.txt`: statement probe lines O-shaav-stmt, O-ffbsd-stmt, O-tatediv-stmt (never a verdict).
- Replays 50584079620 (O-shafin, O-tatediv, O-ffbsd, O-shaav), 50586816780 (O-bsd); probes 50584079620 (printed frozen texts `runs/2026-12-20T0427Z/O/bsd/frozen_*`; reading `FROZEN_AUDIT_2.md`).
- `validation/EXTERNAL_O.md` row O176; `validation/EXTERNAL_BLOCKERS.md` line (step 0b options, FIXED).
- `scripts/trust/StatementDeps.lean`: bare words are not citations of structure fields.
- STATE (next step), STATE_HISTORY, LEDGER, BLUEPRINT, PROMPT working note (oldest moved to `PROMPT_NOTES.md`).

## 2026-12-20, run 2026-12-20T0627Z
- `runs/2026-12-20T0627Z/O/bsd/`: printed definitions (`frozen_ffbsd_defs*.txt`, `frozen_ffbsd_instances.txt`, `frozen_ffbsd_projective.txt`, `frozen_tate_defs*.txt`, `frozen_shaav_binders.txt`, `frozen_shaav_topology.txt`, `frozen_shaav_mathlib.txt`), O-shaav proof structure (`shaav_proof_term.txt`, `shaav_main.txt`), probes (`probe/`), reading `FROZEN_AUDIT_3.md`, Opus referees (`referee/`).
- `scripts/external/lakefile_conf.py --dflags`; `scripts/external/compile_closure.sh` uses it; control (7) in `scripts/external/replay_header_test.sh`.
- Dispatches: O-sunflower replay 50591419080 (resumed); O-shaav leanchecker 50594124960 (`LC_FROM_RUN=50584079620 LC_SHARDS=16`).
- `validation/EXTERNAL_O.md` row O176; STATE (next step, daily review), STATE_HISTORY, LEDGER, BLUEPRINT, PROMPT working note (oldest moved to `PROMPT_NOTES.md`).

## 2026-12-20, run 2026-12-20T0827Z (scheduled; auditor under run 0627Z's live `LOCK`, 48.4)
- O176 Sha statements: Mathlib's `continuousCohomology 1` proved to be the crossed-homomorphism H¹ in the sense the statements need (surjectivity, restriction on cocycles, local vanishing both ways), and the comparator Sha ≃ textbook Sha; ShaAV and ShaFiniteness each proved equivalent to finiteness of the textbook Sha, compiled at the pin, standard axioms (`runs/2026-12-20T0827Z/O/bsd/h1/`). Remaining Sha link: local coefficients A(k̄) vs A(k̄_v) (Sonnet referee `O/bsd/referee/`). Proposed lines O-shaav-h1, O-shafin-h1 (`runs/2026-12-20T0827Z/MANIFEST_LINES.txt`) and record updates (run README).
- (later) `validation/external_replays.txt`: O-shaav-h1, O-shafin-h1 (from `runs/2026-12-20T0827Z/MANIFEST_LINES.txt`); `validation/TOOLS.md`: `Closure.ShaH1`; dispatches: leanchecker 50600043331 (O-tatediv, O-shafin), coverage of O-shaav-h1 and O-shafin-h1; PROMPT note from run 0827Z (oldest note to `PROMPT_NOTES.md`).

## 2026-12-20, run 2026-12-20T1027Z (scheduled)
- O176: O-ffbsd PASSED match (244 declarations, 0 differences), standard axioms, nanoda (50584079620, 08:27Z; first recorded here); O-bsd passed match (5/0) and standard axioms (direct walk 470,764 constants), nanoda cut by the step limit during lean4export, re-dispatched 50618942174.
- O176 leanchecker read module by module: no rejection; seven modules did not finish on a 16 GB runner (`runs/2026-12-20T1027Z/lc/heavy_modules.txt`), each re-dispatched alone in a small shard with a 290-minute second attempt (50615711147, 50615743040, 50615818917); blocker line in `validation/EXTERNAL_BLOCKERS.md`.
- Annex LIV: `scripts/external/rerun_lost.sh` reads a leanchecker-only run's source artifacts and checks artifacts only for lost shards (a false RE-DISPATCH of 50594124960 removed); `scripts/external/scan_escapes.py` class `kernel skip in source`, printed per hit and counted by `replay.sh`; `validation/TOOLS_EXTRA.txt` entry for `ShaH1.lean`.
- Library search by statement in the O-shafin build (`runs/2026-12-20T1027Z/O/bsd/ProbeMW.lean`): no Mordell–Weil, no Hasse bound there. Published reviews of family 386 read and compared (`runs/2026-12-20T1027Z/O/bsd/REVIEWS.md`).
- Refused by auto mode: cancelling the duplicate main-matrix run 50584079620 (recorded, not routed around).
- Records: run README, `validation/EXTERNAL_O.md` row O176, STATE (next step, daily review), STATE_HISTORY, LEDGER, BLUEPRINT, PROMPT working note (oldest to `PROMPT_NOTES.md`).

## Run 2026-12-20T1227Z

- O176 BSD closures (`runs/2026-12-20T1227Z/O/bsd/closure/`): readers A and B rank claims CLOSED from `OAI.NumberTheory.BSD.RADCOM.main` (`BSDMain.lean`); reader C rank and A/B/C weak claims CONDITIONAL on Mordell–Weil for E/tors and finite torsion (`ClosureC.lean`, `ClosureWeak.lean`). General tools: `PointCount.lean`, `Analytic.lean`, `LocalFactor.lean`, `Count.lean`, `Factors.lean`.
- Library read without importing the closure: `.ilean` reference lists, then `ReadOlean.lean` (`readModuleData`, about 30 s per module); `LIBRARY.md`, `library_statements.txt`.
- Manifest line O-bsd: three readings and eleven closure modules. EXTERNAL_O row O176, EXTERNAL_BLOCKERS (two named bridges), STATE, STATE_HISTORY, LEDGER, BLUEPRINT, TOOLS.md, PROMPT working note (oldest to PROMPT_NOTES.md).
- Annex LIV: `scripts/external/ilean_refs.py` (what a module of an outside build defines and references, from its `.ilean`) and `scripts/external/read_olean.sh` + `read_olean.lean` (one module's declarations, or real kinds from `.olean.private`, in about 30 s); `start_run.sh` prints them under the "Mathlib lacks X" rows. Experiment: the next library-search row is sized after these, not after an import.
- Annex LIV: this run's final push carried a skip-ci commit with `scripts/external/*` and a final commit without the marker; external.yml's push trigger filters paths over the whole push, so it started a replay of every manifest line (run 50634182428, cancelled by this run while only its `list` job was queued; no replay job ran). `scripts/check_commit_msg.py` now refuses a final commit when unpushed commits change those paths too (control: a worktree with such a commit, refused).

## Run 2026-12-20T1427Z
- Target O, O176 BSD: `runs/2026-12-20T1427Z/O/bsd/torsion/WeakMain.lean` closes readers A, B and C's `reading_bsd_weak` outright (from `RADCOM.main` and Mathlib's `finite_torsion`); `runs/2026-12-20T1427Z/O/bsd/mw/WeakMW.lean` derives `MordellWeilQuot` from weak Mordell–Weil (`WeakMWC`) with Mathlib's descent theorem, approximate parallelogram law and Northcott property; `closure_C_rank_weakMW`. All 13 O-bsd closure modules compiled at the pin against the O-bsd build; `#print axioms`: standard. Manifest O-bsd +2 modules; coverage-only dispatch 50641580802.
- `runs/2026-12-20T1427Z/O/bsd/torsion/TorsionFinite.lean`: independent proof that E(ℚ)_tors is finite (naive height, duplication, two resultant identities; Mathlib only).
- Annex LIV: `scripts/external/mathlib_concept.py` (Mathlib files at the pin containing all given words, with matching declarations); `start_run.sh` prints it under the "Mathlib lacks X" rows. Cause: run 1227Z filed finite torsion as absent from Mathlib after a shape search. Sweep of 21 concepts behind open "Mathlib lacks" clauses: no other plainly wrong (O143's "no Levi-Civita connection" is out of date at the pin, but its bridges need Jacobi fields; O97's product-manifold gap was fixed by our ManifoldPi.lean on 2026-12-02).
- Annex LIV: `stale_verdicts.py` skips rows already written DONE (O27 was printed as CANDIDATE DONE every run).
- EXTERNAL_O row O176, EXTERNAL_BLOCKERS (two O176 lines), STATE, STATE_HISTORY, LEDGER, BLUEPRINT, TOOLS.md, PROMPT working note (oldest to PROMPT_NOTES.md).

## Run 2026-12-20T1627Z
- Target O, O176 BSD: `runs/2026-12-20T1627Z/O/bsd/selmer/SelmerFinite.lean` (K⟮S, n⟯ finite for number fields, Mathlib TODO); `runs/2026-12-20T1627Z/O/bsd/mw/Kummer.lean` (weak Mordell–Weil over ℚ for y² = x³ + ax + b, a, b ∈ ℤ); `WeakMWProof.lean` (`WeakMWC`, `MordellWeilQuot` proved); `RankMain.lean` (reader C's rank claim closed from `RADCOM.main`). Mathlib-only modules compiled at the pin, standard axioms. Manifest O-bsd +4 modules; coverage-only dispatch 50656227404.
- CI read: coverage 50641580802 `COVERAGE 6/7` (job 156267241220).
- Annex LIV: `scripts/size_claims.py`, printed by `start_run.sh` (items sized "several runs"/"large" before a piece list).
- EXTERNAL_O row O176, EXTERNAL_BLOCKERS (reader C rank FIXED), STATE, STATE_HISTORY, LEDGER, BLUEPRINT, TOOLS.md, PROMPT working note (oldest to PROMPT_NOTES.md).

## Run 2026-12-23T0027Z
- LOCK takeover of 2026-12-20T1827Z (three days old, no records).
- CI read: coverage 50656227404 `COVERAGE 7/7`; O-bsd leanchecker 29/32 shards (`runs/2026-12-23T0027Z/lc/obsd_leanchecker.txt`); lone 290-minute leanchecker attempts for O-shaav, O-shafin, O-ffbsd FAILED; O-sunflower build OOM in one module; judges 50643970561, 50660079827 success.
- Target O, O176 ShaFiniteness: brief, three blind readings, `ShaDec{A,B,C}.lean`, `ConjTriv.lean` (named bridge `LocalInj`). Dispatched 51209400689 (stmt probes), 51209908929 (O-shafin, O-shaav builds).
- Annex LIV: PROMPT working note (a session-written comparison object is not "textbook"); PROMPT note on ShaH1 annotated; oldest note to PROMPT_NOTES.md.
- Records: run README, EXTERNAL_O row O176, EXTERNAL_BLOCKERS (two lines), STATE (next step, daily review), STATE_HISTORY, LEDGER, BLUEPRINT.

## Run 2026-12-23T0227Z
- CI read: replay 51209908929 O-shafin, O-shaav PASSED (match, axioms, nanoda); judge 51218424294 checked and kernel shards success.
- Target O, O176 ShaFiniteness: `DecConj.lean` (T1+T2), `ShaTrans{A,B,C}.lean` (T3: each reading conditional on `LocalInj`), `LocalInjRed.lean` (T4 reduction, `OrbitTors` proved), `ShaMainA.lean` (reader A closed from OpenAI's `main`, no bridge). Manifest O-shafin-h1 extended; coverage 51234791742 dispatched.
- Annex LIV: PROMPT working note (list an outside library's own statements before proving a bridge to its frozen statement); oldest note to PROMPT_NOTES.md.
- Records: run README, EXTERNAL_O row O176, EXTERNAL_BLOCKERS (O176 ShaFiniteness line), STATE (next step, daily review), STATE_HISTORY, LEDGER, BLUEPRINT.

## Run 2026-12-23T0427Z
- CI read: leanchecker shard 1/32 of O-shafin and O-shaav PASSED; judge 51239593481 checked and kernel shards success; coverage 51234791742 `COVERAGE 0/3` (its manifest predates ShaMainA).
- Target O, O176 ShaFiniteness: `ShaMainB.lean`, `ShaMainC.lean` (readers B and C closed from OpenAI's `main`, no bridge); local `COVERAGE 3/3`; manifest O-shafin-h1 extended; coverage 51253333355 dispatched.
- Target O, O176 ShaAV: brief, three blind readings, OpenAI's library statement printed (textbook Ш).
- Annex LIV: PROMPT working note (`rfl` probes at the concrete objects before any transport); `check_headline_mentions.py`: `ident` memoised (commit hook 2 min 15 s → 11 s); oldest note to PROMPT_NOTES.md.
- Records: run README, EXTERNAL_O row O176, EXTERNAL_BLOCKERS (O176 ShaFiniteness line), STATE (next step, daily review), STATE_HISTORY, LEDGER, BLUEPRINT.

## Run 2026-12-23T0627Z
- CI read: judge 51259636783 "checked (strict)" FAILED (records: bare `ident` in STATE resolved to `Checked.FSRev.RIdent.ident`); kernel shards and work job success; coverage 51272816920 failed on our C' module (fixed).
- Target O, O176 ShaAV: `ShaAVMainB.lean` (reader B closed, no bridge), `ShaAVMainA.lean` (reader A at universe 0), `ShaAVReaderC.lean` (reader C's right action), referee, `Cprime/reading.lean` and `ShaAVMainCp.lean` (C' closed); ADJUDICATED line; manifest O-shaav-h1 extended; coverage 51296644307 dispatched.
- Target O, O176 TateDivisorsSurface: brief and three blind readings.
- Annex LIV: `scripts/trust/check_bare_cites.py` and its call in `scripts/check_commit_msg.py`; PROMPT working note; oldest note to PROMPT_NOTES.md.
- Records: run README, EXTERNAL_O row O176, EXTERNAL_BLOCKERS (O176 ShaAV universe line), STATE (last update, daily review, next step), STATE_HISTORY, LEDGER, BLUEPRINT.

## Run 2026-12-23T1427Z
- Lock holder from 14:40Z. Target O, O176 TateDivisorsSurface reader B: closure pieces against OpenAI's frozen comparator data (`runs/2026-12-23T1427Z/O/tate/closure/`): `TateBMu.lean` (Mathlib only), `TateBKummer.lean` (𝔾_m and μ_{ℓⁿ} rigidity, Kummer boundary), `TateBTower.lean` (ℓ-adic tower, cycle class at one scheme); standard axioms at the pin.
- Manifest line O-tatediv-b; coverage-only dispatch 51371811361.
- CI read: judge 51326567154 "work" success; judge 51342382973 "checked (strict)", nanoda, leanchecker success.
- Annex LIV: PROMPT working note (explicit-type helper modules for reader-defined kernels, universe-0 sections, slow compiles); oldest note to PROMPT_NOTES.md.

## Run 2026-12-23T1227Z
- Lock holder. Applied auditor 1027Z's proposals: O-lpdim manifest line (Ball modules), `provable_queue.py` fix (bridges proved with the definition unfolded; OPEN 18 -> 17), Ball's theorem in `validation/TOOLS_EXTRA.txt`, row O70; CI coverage 51332719250: O70 `COVERAGE 11/11`.
- Target O, O176 TateDivisorsSurface: OpenAI's internal `Mu.SurfaceDivisor` and the release's machine-checked comparison of its native étale cohomology with Mathlib's `Sheaf.H` (`EtID.toH`) printed from the O-tatediv build (`runs/2026-12-23T1227Z/O/tate/library/`); closure piece list.
- General tool `runs/2026-12-23T1227Z/O/tate/transport/ExtTransport.lean`: `Ext` along an equivalence of abelian categories, `Sheaf.H` along an equivalence of sites (natural), reader B's `ULiftHom` étale site to `Y.smallEtaleTopology`; standard axioms at the pin.
- Annex LIV: `scripts/external/bridge_users.py` (which outside modules reference a Mathlib constant); PROMPT working note; oldest note to PROMPT_NOTES.md.
- CI read by job ID: judge 51326567154 "checked (strict)" 158563167206 success; "work" 158563167484 still running at 13:10Z.

## Run 2026-12-23T1027Z
- Auditor under 48.4 (run 0827Z held LOCK). Target O, O70: Ball's isometric embedding theorem (`runs/2026-12-23T1027Z/O/lpdim/BallLp.lean`, Mathlib only), reader C's existence theorem closed outright and reader A's D = 1 limit closed from the frozen statement (`BallReaders.lean`, `LpDimOne.lean`); compile record; proposed O-lpdim manifest line (`MANIFEST_LINES.txt`); run README with proposed record updates.

## Run 2026-12-23T0827Z
- Auditor under 48.4 until 09:23Z (run 0627Z held LOCK), then lock holder. Target O, O176 FunctionFieldBSD: brief, three blind readings, Opus referee; OpenAI's `TheoremA` printed from the O-tatediv build (`runs/2026-12-23T0827Z/O/ffbsd/library/`).
- Target O, O176 TateDivisorsSurface: Sonnet referee; reader C refuted in Lean (`O/tate/referee/CRefute.lean`).
- Target M: source check, NOT DONE (`validation/EXTERNAL_M.md`, EXTERNAL_BLOCKERS line).
- CI read: coverage 51296644307 (COVERAGE 1/3 as expected); coverage 51297280415 (O-tatediv build uploaded, no readings); duplicate replay 51299526801 cancelled.
- Annex LIV: PROMPT working note (char-p briefs fix the separable closure; briefs fix universe 0; check a queued target's source before its turn); oldest note to PROMPT_NOTES.md.

## Run 2026-12-23T1627Z
- Lock holder from 16:30Z. Target O, O176 TateDivisorsSurface reader B, piece (c) (`runs/2026-12-23T1627Z/O/tate/closure/`): `TateBPull.lean` (OpenAI's inverse image is reader B's pullback), `TateBGal.lean` (`galMap` is `conj`), `TateBGmPull.lean` (𝔾_m pullback on sections), `TateBCoeff.lean` (`Kummer.coeff` is reader B's `muMap`), `TateBPullH.lean` (`pull`, `pullZ` through reader B's pullback up to one constant datum); after the records commit, lock re-taken: `ConstGen.lean` (general: constant sheaves by their generators), `TateBConst.lean` (reader B's `constMap` normalized as OpenAI's `InverseImage.canonical`); standard axioms at the pin.
- Manifest line O-tatediv-b extended with the seven modules; coverage-only 51390203936 (five modules) cancelled and re-dispatched with all seven (51393077401).
- CI read: judge 51342382973 success; coverage-only 51371811361 and judge 51372258544 "work" still in progress at 17:10Z.
- Annex LIV: PROMPT working note (identity lemmas for `congrU`'s unit and counit, componentwise statements, `congrArg` chains); oldest note to PROMPT_NOTES.md; TOOLS.md entries for the general modules.

## Run 2026-12-23T1827Z
- Lock holder from 18:33Z. CI defect first: coverage of O-tatediv-b failed at reader B's reading under OpenAI's RADCOM options merged into our libraries (`Readings/TateB.lean:202:4`); reproduced locally (`runs/2026-12-23T1827Z/ci/readings_options_repro.txt`); `lakefile_conf.py` now gives our libraries the package options only, control `replay_header_test.sh` (7); 51393077401 cancelled, 51408124650 dispatched.
- Target O, O176 TateDivisorsSurface reader B, piece (c) (`runs/2026-12-23T1827Z/O/tate/closure/`): `TateBKappa.lean` (`kappa_eq`: OpenAI's constant comparison is reader B's `constMap`), `ExtSandwich.lean` (general: carrying a pullback of `Ext` along equivalences; boundary maps under an exact pullback), `TateBPullZ.lean` (`pullZ_muH`, `pullZ_tl`: OpenAI's `pullZ` is reader B's `pullH`), `TateBDeltaPull.lean` (`delta_pull`); standard axioms at the pin.
- Manifest line O-tatediv-b extended with the four modules; coverage-only 51423860718.
- Annex LIV: PROMPT working note (abstract lemma + `exact` across defeq-only objects; one compile at a time); oldest note to PROMPT_NOTES.md; three 1627Z tools moved from a hand edit of TOOLS.md to TOOLS_EXTRA.txt; EXTERNAL_BLOCKERS line for the options defect.

## Run 2026-12-23T2027Z
- Lock holder from 20:30Z. CI read by job ID: coverage 51408124650 and 51423860718 built `Readings.TateB` and every closure module of runs 1627Z and 1827Z, standard axioms, `COVERAGE 0/2` as expected (run 1827Z's options fix confirmed); judge 51424463735 checked, leanchecker and nanoda success.
- Target O, O176 TateDivisorsSurface reader B (`runs/2026-12-23T2027Z/O/tate/closure/`): `TateBCycle.lean`, `TateBCycleQ.lean` (OpenAI's cycle class maps and Galois actions are reader B's), `ExtComp.lean` (general: functoriality of a pullback of `Ext` with coefficient maps), `TateBFunctor.lean`, `TateBInv.lean` (reader B's pullback functorial; cycle classes fixed by every σ), `TateBClose.lean` (both reading claims at universe 0 from OpenAI's frozen theorems, given `SurfaceBridge`); standard axioms at the pin.
- Manifest line O-tatediv-b extended with the six modules; coverage-only 51445162163.
- Annex LIV: `coverage_check.lean` reported a universe-specialized conditional closure as no mention (`NOT CLOSED ... []`); now `UNIVERSE-SPECIALIZED CONDITIONAL`, control R18 (fails on the old checker); PROMPT working note; oldest note to PROMPT_NOTES.md; `ExtComp` in TOOLS_EXTRA.txt; EXTERNAL_BLOCKERS lines (SurfaceBridge OPEN; the coverage report defect FIXED).

## Run 2026-12-23T2227Z
- Lock holder from 22:29Z. Target O, O176 TateDivisorsSurface reader B, piece (d) (`runs/2026-12-23T2227Z/O/tate/closure/`): `TateBProj.lean` (general: `Proj R[x] ⟶ Spec R ⨯ Proj ℤ[x]` is a closed immersion for any ring, via Mathlib's `Proj.map`; reader B's `IsProjectiveOver` gives OpenAI's `Projective`), `TateBDim.lean` (relative dimension 2 over a field gives `krullDim X ≤ 2`), `TateBSurface.lean` (`SurfaceBridge` proved; both reading claims at universe 0 with no bridge); standard axioms at the pin; local coverage: both claims UNIVERSE-SPECIALIZED (no CONDITIONAL), `COVERAGE 0/2` by the strict count.
- Run 2027Z's modules recompiled locally (not in the fetched artifact). Manifest line O-tatediv-b extended with the three modules; coverage-only dispatch (run README).
- Annex LIV: `mathlib_concept.py` prints first the declarations whose line contains every word (`Proj map`: `Proj.map` in the first screen, where it had been buried); PROMPT working note; oldest note to PROMPT_NOTES.md; EXTERNAL_BLOCKERS line of `SurfaceBridge` FIXED; TOOLS.md regenerated.

## Run 2026-12-24T0027Z
- Lock holder from 00:29Z. Target O, O176 FunctionFieldBSD, Ш link (`runs/2026-12-24T0027Z/O/ffbsd/`): route `ROUTE.md` (OpenAI's own `AbLES` and `Edge.Gen` carry the global part); `sha/GalRealize.lean` (general: OpenAI's `Edge.realize` in any characteristic, `realize_sep`); `sha/GalExt.lean` (general: the extension sheaf of a family of continuous cocycles, `shortExact`, `cls_eq_zero_iff`, `cls_add`, `cls_comp`, `cls1_eq_iff`); `sha/GalSha.lean` (reader B's Ш finite given two named bridges: `readerB_sha_finite_of_bridge`, general `finite_quot_of_bridge`); standard axioms, local compile at the pin against the O-tatediv-b build. No reading claim closed outright.
- Manifest line O-ffbsd-b (reader B's reading and the three modules); coverage-only 51477835882 cancelled (dispatched before `GalSha`), 51478651845.
- LOCK released at 00:50Z by an early final commit, taken back at 00:51Z, released by the last commit.
- CI read by job ID: judge 51465660022 of run 2227Z's final commit: checked (strict), nanoda 4/4, leanchecker 4/4 success; coverage-only 51464585236 still running.
- Annex LIV: PROMPT working note (an outside library's own cohomology API before "must be built"; porting a char-0 tool with separable charts); oldest note to PROMPT_NOTES.md; EXTERNAL_BLOCKERS line for the Ш link; TOOLS_EXTRA.txt entries.
- Defect and fix: the final commit put the PROMPT note above `## Standing instructions` (CI goal guard failed, judge 51476394688); note moved; the commit-msg hook (`start_run.sh`) now runs `goal_guard.py`, control: a planted note makes it exit 1.

## Run 2026-12-24T0227Z
- Lock holder from 02:30Z. Target O, O176 FunctionFieldBSD, Ш link (`runs/2026-12-24T0227Z/O/ffbsd/`): P3 built (`sha/LocSep.lean` `isSepClosure_O`; `sha/GalRes.lean` `resEquiv`; `sha/GalPt.lean` `rB`; `sha/GalStalk.lean` `bridge`); P4 general part (`sha/GalGen.lean` `gen_surj`; `sha/GalDec.lean` `dec`; `sha/GalArrow.lean` `arrow`; `sha/GalLoc.lean` `H1_cls1`); route `ROUTE.md`; standard axioms (`sha/axioms.txt`), local compile at the pin against the O-tatediv-b build. No reading claim closed.
- Manifest line O-ffbsd-b extended with the eight modules; coverage-only 51495582655 cancelled (superseded), 51499885691.
- CI read by job ID: run 2227Z's coverage-only 51464585236 job 159038534473: `UNIVERSE-SPECIALIZED TateBSurface.closure_B_integral`/`_rational`, `COVERAGE 0/2` (expected failure of an incomplete line); 51478651845 still running.
- Annex LIV: `scripts/external/ilean_decls.py` (every declaration of a build by name with module and line, from the `.ilean` files, 3 s on 3,612 modules); PROMPT working note; oldest note to PROMPT_NOTES.md; EXTERNAL_BLOCKERS line of the Ш link updated; TOOLS.md regenerated.
- Correction: a commit removed this run's probe file; the next commit restored it.

## Run 2026-12-24T0427Z
- Lock holder from 04:35Z. Target O, O176 FunctionFieldBSD (`runs/2026-12-24T0427Z/O/ffbsd/`): P4-i curve link (`curve/CurveBase.lean` `base`; `curve/Compl.lean` `theta`; `curve/CurveLocal.lean` `psi`), P4-iii reader side (`curve/Landing.lean`), P4-ii OpenAI side (`curve/LocStalk.lean`, `curve/LocBridge.lean` `EY`, `land`), assembly `curve/ShaB.lean` **`FFBSDShaB.reading_ffbsd_sha_B`**: reader B's Ш claim from `TheoremA.functionBSD`, universe 0, standard axioms (28 declarations); local coverage UNIVERSE-SPECIALIZED.
- Manifest line O-ffbsd-b extended with the eight modules; coverage-only 51518183349 dispatched at 172cfb83.
- CI read by job ID: run 0027Z's coverage-only 51478651845 job 159085818280: `COVERAGE 0/3`, axioms 0 non-standard (expected failure of an incomplete line); judge 51479668365 success; 51499885691 and judge 51500536965 running.
- Annex LIV: run 0227Z's `ilean_decls.py` experiment evaluated positive; PROMPT working note (a closure step about local objects: the field as a theorem parameter, not `let`-bound locals; the `whnf` timeout it removed); oldest note to PROMPT_NOTES.md; EXTERNAL_BLOCKERS line of the Ш link: FIXED for reader B at universe 0; TOOLS.md regenerated.

## Run 2026-12-24T0627Z
- Lock holder from 06:30Z. CI by job ID: judges 51500536965 and 51518687950 `checked (strict)` FAILED on the records step (`v.K`, `v.loc` cited in backticks; every Lean check green); fixed in c7419b0f; `scripts/trust/check_bare_cites.py` flags binder-prefixed dotted tokens. Coverage-only 51518183349: `COVERAGE 0/3`, UNIVERSE-SPECIALIZED Ш, standard axioms (as expected).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T0627Z/O/ffbsd/analytic/`): `Half.lean` (general `FFBSDHalf.transfer`), `LRank.lean` (**`FFBSDLRank.order_and_leading`** from `TheoremA.functionBSD`), `RankSplit.lean` (**`FFBSDRankSplit.rank_iff`**), `Kappa.lean` (**`FFBSDKappa.kappa_bijective`**); 12 declarations, standard axioms. Referee on the `Re s > 3/2` half-plane (`referee/REFEREE.md`): background, brief-caused over-specification of readers A and B, no finding against the release. Route `ROUTE.md`; two lines in `validation/EXTERNAL_BLOCKERS.md`; O176 row of `validation/EXTERNAL_O.md` extended.
- Manifest line O-ffbsd-b extended with the four modules; coverage-only 51531590083 dispatched at fdcbf684.
- Annex LIV: PROMPT working note (briefs separate background theorems from the claim; binder-prefixed names unquoted in records; Lean traps); oldest note to PROMPT_NOTES.md; run 0427Z's note evaluated (no `whnf` timeout); TOOLS.md regenerated.

## Run 2026-12-24T0827Z
- Lock holder from 08:35Z. CI by job ID: coverage-only 51531590083 `COVERAGE 0/3`, standard axioms (as expected); judge 51527277507 (c7419b0f) `checked (strict)` green, `work` FAILED in lean-action after 126 min with no `Work/` change since green b488d2e7 (log `BlobNotFound`; judge 51532515193 running decides).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T0827Z/O/ffbsd/equiv/`): `KummerSemi.lean` (general **`FFBSDKummerSemi.rational_semi`**: the Kummer map rebuilt from OpenAI's public pieces, natural along any scheme map compatible with multiplication by n and translations), `Equiv.lean` (`tw_alg`, **`kappaEquiv_act`**, **`cart_conj`**, `map_dualInv`, **`isLocalPoly_iff`**), `LocalRev.lean` (general `eval_reverse_charpoly`, `eval_det_iff`; **`isLocalPoly_iff_rev`**); 19 declarations, standard axioms. Route `ROUTE.md`; O176 row of `validation/EXTERNAL_O.md` extended.
- Manifest line O-ffbsd-b extended with the three modules; coverage-only 51554140501 dispatched at acbcd63c (51549584822 and 51552059028 cancelled for it).
- Annex LIV: `scripts/external/ilean_decls.py` marks `PRIVATE` names (`--public`, `--selftest`); PROMPT working note (route through a lemma's proof only if its names are public; two `whnf` traps); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T1027Z
- Lock holder from 10:30Z. CI by job ID: judge 51532515193 (6752741f) `work` green (job 159262311047), so judge 51527277507's red work job was the runner; coverage-only 51554140501 `COVERAGE 0/3`, standard axioms (as expected).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T1027Z/O/ffbsd/`): `compl/ComplSurj.lean` (general **`FFBSDComplSurj.thetaEquiv`**), `compl/CurveIso.lean` (**`FFBSDCurve.psiEquiv`**), `residue/Residue.lean` (**`isInertia_iff`**, **`isGeomFrob_iff`**; general `root_mem_range`, `root_or_zero`), `residue/GalLink.lean` (**`up`**, **`down`**, `exists_geomFrob_iff`), `tate/TateUnique.lean` (general `compat`, `tateEquiv`; **`FFBSDTateData.localPoly_eq`**), `tate/PtEquiv.lean` (**`ptEquiv_map`**, `tateEquiv_act`), `tate/TateExists.lean` (**`tateData`**, `localPoly_eq_tateData`), `tate/TateChange.lean` (**`changeEquiv_rho`**), `tate/TateClosure.lean` (**`closureEquiv_conj`**), `assembly/LocalB.lean` (**`reader_localPoly`**: reader B's local factor is OpenAI's at every place; **`euler_factor`**); 87 declarations, standard axioms. Route `ROUTE.md`; O176 row of `validation/EXTERNAL_O.md` and the local-factor blocker line extended.
- Manifest line O-ffbsd-b extended with the eleven modules; coverage-only 51577217203 (ten modules, at 4a2b5ed0) and 51580318192 (eleven, at a3a43049) dispatched (51579163320, 51569143842, 51571223900, 51572895043, 51574082257, 51574824326 cancelled).
- Annex LIV: PROMPT working note (local `Algebra F (AlgebraicClosure K)` instance clash; use the outside library's own comparison class first; traps); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T1227Z
- Lock holder from 12:35Z. CI by job ID: coverage-only 51577217203 and 51580318192 (job 159420800125) `COVERAGE 0/3`, every axioms list standard, as expected; judge 51554891173 green.
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T1227Z/O/ffbsd/`): `euler/EulerB.lean` (**`FFBSDEulerB.lfun_eq_euler`**: reader B's Euler product is OpenAI's at every `s`; `rank_eq`; **`rank_order_B`**; **`reading_ffbsd_rank_B_of_conv`**: reader B's rank claim at universe 0 given only the background convergence on `Re s > 3/2`); curve model for readers A and C sized (`CURVE_ROUTE.md`) and started: `curve/SepFinite.lean`, `curve/NormFin.lean`, `curve/NormGen.lean` (general tools, Mathlib only; **`FFCurveFin.isFinite_genMap_of_stalks`**: normalization finiteness in any characteristic), `curve/SmoothIC.lean`, `curve/NormBase.lean`, `curve/NormSmooth.lean` (**`normProjective`**, **`normDim1`**: the normalization of any OpenAI `Base` in a finite separable extension is a projective curve, smooth of relative dimension 1), `curve/BaseP1.lean` (`baseP1`); 31 declarations, standard axioms. O176 row of `validation/EXTERNAL_O.md` extended; blocker lines updated and a curve-model line added in `EXTERNAL_BLOCKERS.md`.
- Manifest line O-ffbsd-b extended with nine modules; coverage-only 51595337949 dispatched at 03de81ec (51588401307, 51589850275, 51591606044, 51592332595 cancelled for it).
- Annex LIV: `scripts/external/referee_verdicts.py` (per-claim referee verdicts other than FAITHFUL; `--selftest`), printed by `scripts/start_run.sh` for the families the next step names; PROMPT working note; oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T1427Z
- Lock holder from 14:35Z. CI by job ID: coverage-only 51595337949 `COVERAGE 0/3`, every module standard axioms, as expected; judge 51584033961 green; judge 51595548419 green except `work` (running).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T1427Z/O/ffbsd/curve/`): `SepT.lean` (**`FFCurveFin.exists_sepT`**), `P1FF.lean` (**`ffEquiv`**, `phiT_finite_sep`), `P1Const.lean` (**`genMap_phiT_π`**), `ConstAlg.lean` (**`irreducible_map_of_const`**, `minpoly_eq_map`, `algebraic_linearDisjoint`, **`isDomain_tensor`**), `GeomConn.lean` (**`geomConn`**), `NormFF.lean` (**`normFFEquiv`**, `secNorm_val`), `Model.lean` (**`modelBase`**: a global function field with its constant field as an OpenAI `Base`; **`modelK`**; `exists_model`, `exists_modelBase`), `ModelConst.lean` (`normFF_const`, **`modelK_const`**); 50 declarations, standard axioms. O176 row of `validation/EXTERNAL_O.md` extended; curve-model line of `EXTERNAL_BLOCKERS.md` updated; status appended to run 1227Z's `CURVE_ROUTE.md`.
- Manifest line O-ffbsd-b extended with eight modules; coverage-only 51615165114 dispatched at 699e23ca (51612229370, 51613488857 cancelled, each for the next).
- Annex LIV: PROMPT working note (size a route piece from the library, not the textbook proof; Lean traps of this run); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T1627Z
- Lock holder from 16:29Z. CI by job ID: coverage-only 51615165114 `COVERAGE 0/3`, every module standard axioms, as expected; judge 51595548419 green; judge 51615366529 green except `work` (running).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T1627Z/O/ffbsd/`): `places/ValEq.lean` (**`FFCurveFin.val_eq_of_le`**), `places/Places.lean` (**`placeEquiv`**: closed points of an OpenAI `Base` are the surjective ℤᵐ⁰-valuations of its function field; `vval_injective`, `vval_surjective`, `placesTransport`), `places/ModelPlaces.lean` (**`modelPlaces`**, `modelPlaces_vval`), `places/CurveA.lean` (**`FFBSDCurveA.nonempty_smoothCurve`**), `places/CurveDataA.lean` (**`curveData`**, **`complA`**), `trans/TransA.lean` (**`FFBSDTransA.avB`**, **`ptsEquiv`**, `ptsEquiv_push`, **`ksEquiv`**, **`galEquiv`**, **`globalEquiv`**, **`globalEquiv_gal`**), `trans/ValMap.lean` (**`FFCurveFin.completionEquiv`**), `trans/LocalA.lean` (**`FFBSDLocalA.complK`**, **`galvEquiv`**, **`localEquiv`**, **`localEquiv_gal`**, `sigmaOf`); 99 declarations, standard axioms; route `SHA_A_ROUTE.md`.
- Manifest line O-ffbsd-b extended with reader A's reading and eight modules; coverage-only 51639278259 dispatched at 186e2687 (51628971837 and 51633387163 cancelled, each for the next).
- Annex LIV: PROMPT working note (memory: exit 137 from definitional checks across monoidal-functor structures; ascribed rewrite lemmas, `sorry` bisection); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T1827Z
- Lock holder from 18:32Z. CI by job ID: coverage-only 51639278259 `COVERAGE 0/6`, the eight modules of run 1627Z standard axioms, as expected; judge 51615366529 green; judge 51639518238 green except `work` (running).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T1827Z/O/ffbsd/sha/`): `ShaGen.lean` (**`FFBSDShaGen.localE_locPush`**, (t3) over any reader-B curve; `localE`, `localE_gal`, `sigmaG`; **`continuous_galEquiv_symm`**, **`nonempty_localEmb`**, **`relB_equivalence`**, **`ptsEquiv_push_push`**); 20 declarations, standard axioms. Drafts (`drafts/`): (t3) over the concrete model and (t4) elaborate, but the kernel runs out of memory (bisected with `debug.skipKernelTC`); (t5) statement.
- Manifest line O-ffbsd-b extended with `Closure.FFBSDShaGen`; coverage-only 51656426557 dispatched at 5b158b6a.
- Annex LIV: PROMPT working note (kernel cost: bisect exit 137 with `debug.skipKernelTC`; variable curve; one spelling per type); `scripts/external/term_diff.lean` (term-by-term type comparison tactic); oldest note to PROMPT_NOTES.md; TOOLS.md entry.


## Run 2026-12-24T2027Z
- Lock holder from 20:30Z. CI by job ID: coverage-only 51656426557 `COVERAGE 0/6`, `FFBSDShaGen` standard axioms, as expected; judges 51639518238 and 51657613412 green except `work` (running/pending).
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T2027Z/O/ffbsd/sha/`): `ShaT4.lean` ((t4): **`FFBSDShaT4.shaMap_injective`**, `finite_sha_of`, over any reader-B curve; general tool `appR`/`subR`) and `ShaA.lean` ((t5): **`FFBSDShaA.reading_ffbsd_sha_A`**, reader A's Ш claim at universe 0); 20 declarations, standard axioms; local coverage UNIVERSE-SPECIALIZED.
- Bisection of run 1827Z's `drafts/KsepK.lean` and of (t4): the kernel cost is reduction under projections against proof constants, spellings and instance paths (README, Work 1-2).
- Manifest line O-ffbsd-b extended with `Closure.FFBSDShaT4`, `Closure.FFBSDShaA`; coverage-only 51668668738 cancelled for 51669449773 (642aff1c).
- Annex LIV: PROMPT working note (kernel mechanism, six remedies); `scripts/external/term_diff.lean` prints differing proofs (`PROOFDIFF`); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-24T2227Z
- Lock holder from 22:33Z. CI by job ID: coverage-only 51669449773 `COVERAGE 0/6` with readers A's and B's Ш UNIVERSE-SPECIALIZED, every module standard axioms, as expected; judge 51639518238 green (`work` included); judge 51657613412 `work` cancelled, rest green; judge 51670287438 `work` running.
- Target O, O176 FunctionFieldBSD (`runs/2026-12-24T2227Z/O/ffbsd/rankA/`): `RANK_A_ROUTE.md`; `RankSplitA.lean`, `TateQZ.lean`, `ResidueA.lean`, `ResidueModelA.lean`, `H1A.lean`, `GalA.lean`, `RestrictA.lean`, `InvA.lean`, `LocalPolyA.lean` (**`FFBSDLocalPolyA.localPolyQl_eq`**: reader A's local factors are reader B's at every place); 45 declarations, standard axioms.
- Manifest line O-ffbsd-b extended with the nine `rankA` modules; coverage-only 51686072885 (first eight) and a final dispatch at the records commit.
- Annex LIV: PROMPT working note (Galois compatibilities over a variable abelian variety; `rw` under a `TateData` field type costs `whnf`, rewrite in `T`-free hypotheses); oldest note to PROMPT_NOTES.md; TOOLS_EXTRA.txt registrations, TOOLS.md regenerated.

## Run 2026-12-25T0027Z
- Lock holder from 00:31Z. CI by job ID: coverage-only 51687262486 `COVERAGE 0/6`, the nine `rankA` modules of run 2227Z standard axioms, as expected; judge 51670287438 green (`work` included); judge 51687259331 running.
- Target O, O176 FunctionFieldBSD (`runs/2026-12-25T0027Z/O/ffbsd/rankA/RankA.lean`): (a7) global half; **`FFBSDRankA.reading_ffbsd_rank_A_of_conv`** (reader A's rank claim at universe 0 from `TheoremA` given integrality and convergence), `lfun_eq_euler`, `rank_eq`, `rank_order_A`, `hint_iff`; 11 declarations, standard axioms. Referee on integrality (`runs/2026-12-25T0027Z/O/ffbsd/referee/`). `UNIVERSE_ROUTE.md`.
- Manifest line O-ffbsd-b extended with `Closure.FFBSDRankA`; coverage-only 51698087939 dispatched at a7bf3cc0, then 51701956494 at 9dc94413 (with the universe modules).
- Annex LIV: PROMPT working note (assemble over a variable curve, places as an `Equiv`; Lean traps of this run); oldest note to PROMPT_NOTES.md; TOOLS_EXTRA.txt registration, TOOLS.md regenerated.
- Universe link started (`runs/2026-12-25T0027Z/O/ffbsd/universe/`): `CommRingCat.uliftFunctor`, `FFUniv.liftLRS`, `FFUniv.lower`; 23 declarations, standard axioms; manifest line O-ffbsd-b extended with the three modules.

## Run 2026-12-25T0227Z
- Lock holder from 02:33Z. CI by job ID: coverage-only 51698087939 and 51701956494 `COVERAGE 0/6`, `FFBSDRankA` and run 0027Z's three `FFUniv` modules standard axioms, as expected; judge 51687259331 green; judge 51702020991 running (`work`).
- Target O, O176 FunctionFieldBSD, universe route piece (v2) done (`runs/2026-12-25T0227Z/O/ffbsd/universe/`, seven modules, and `BaseULift` starting (v3); 82 declarations, standard axioms, Mathlib only): **`FFUniv.schemeLift`** (fully faithful, `schemeSpecIso`), **`lowerScheme`**/`liftLowerSchemeIso`, **`mem_essImage_of_finiteType`**. Route status line in `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`.
- Manifest line O-ffbsd-b extended with the seven modules; coverage-only 51718350882 dispatched at f9f1deee; with `BaseULift`, 51719115125 at 5f30b2b3 (final).
- Annex LIV: PROMPT working note (name the bridges across defeq-only types; patterns over variables then `exact`; `@` for missed instances); oldest note to PROMPT_NOTES.md; TOOLS_EXTRA.txt registrations, TOOLS.md regenerated.


## Run 2026-12-25T0427Z
- Lock holder from 04:30Z. CI by job ID: coverage-only 51718350882 and 51719115125 `COVERAGE 0/6`, all eleven `FFUniv` modules of runs 0027Z-0227Z standard axioms, as expected; judge 51702020991 green; judge 51719184404 running (`work`).
- Target O, O176 FunctionFieldBSD, universe route piece (v3) done and (v4) started (`runs/2026-12-25T0427Z/O/ffbsd/universe/`, nine modules, 60 declarations, standard axioms, Mathlib only): **`FFUniv.preservesLimit_cospan`**, the reflection lemmas (`isProper_of_lift`, `geometricallyIntegral_of_lift`, …), **`grpLower`**, **`lowerAV`**, **`ptsEquivLower`** (natural, Galois-equivariant: `ptsKs_galPts`), `galEquivU` with `continuous_galEquivU_symm`, `placeEquivU`. Route status line in `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`.
- Manifest line O-ffbsd-b extended with the nine modules; coverage-only 51731458167 at 712663a7 (final).
- Annex LIV: PROMPT working note (one spelling per object in statements that will be rewritten; `congrArg`/`Eq.trans` across defeq-only object spellings); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Later the same run: (v4b) `FFUnivComplLower` (`continuous_of_valued_eq`, `kvEquivU`, `localEmbU`) and (v4c) `FFUnivShaLower` (`finite_sha_of_lower`); **`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`: reader A's Ш claim at every universe**, compiled at the pin against the fetched O-ffbsd-b build, standard axioms; manifest extended (twelve modules in all); coverage-only 51735606470 at 34c1f509 (final).

## Run 2026-12-25T0627Z
- Lock holder from 06:30Z. CI by job ID: coverage-only 51728535035, 51730816685, 51731458167 `COVERAGE 0/6` (subsets, before `FFBSDShaAUniv`), every module standard axioms, as expected; 51735606470 (expect 1/6), 51732702479 and judge 51735967812 still running at 08:40Z.
- Target O, O176 FunctionFieldBSD: reader B's half of the universe route (`runs/2026-12-25T0627Z/O/ffbsd/universe/`, seven modules, 58 declarations, standard axioms): `FFUniv.smoothOfRelativeDimension_of_lift` (general), `lowerCurve`, `stalkEquiv`, `ffEquiv`, `valuation_transport` (general), `placeEquivB`, `kvB`, `lowerAVB`, `sigmaLow`, `finite_sha_of_lowerB`; **`FFBSDShaBUniv.reading_ffbsd_sha_B_univ`: reader B's Ш claim at every universe**, compiled at the pin against the fetched O-ffbsd-b build.
- Manifest line O-ffbsd-b extended with the seven modules; coverage-only dispatched at the final commit.
- Coverage checker repaired (annex LIV): a heartbeat timeout in one comparison aborted `#closure_coverage` (`try … catch` does not catch runtime exceptions); each comparison now has its own budget under `tryCatchRuntimeEx`, a timeout counting as no match; control OK; local count `COVERAGE 2/6`.
- Annex LIV: PROMPT working note (instance search on a concrete lowered curve fails where it succeeds on a variable one: state the lemma over variable curves; pass equations as arguments across `ULift` instance paths); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.

## Run 2026-12-25T0827Z
- Lock holder from 08:30Z. CI by job ID: coverage-only 51735606470 (run 0427Z's final) `COVERAGE 1/6` as expected, 28 axiom lists standard; judge 51735967812 success; 51747153065 (run 0627Z's final, expect 2/6) still running at 09:10Z.
- Target O, O176 FunctionFieldBSD: both rank claims at every universe (`runs/2026-12-25T0827Z/O/ffbsd/universe/`, four modules, 70 declarations, standard axioms): `FFUnivRankLowerA` (`localPoly_congr` general, `frob_iffU`, `lowerChoice`, `lowerFamily`, `tateEquiv`, `h1Equiv`, `localPolyQl_lower`, `lfun_lower`, `rankAK_lower`), `FFBSDRankAUniv` (**`reading_ffbsd_rank_A_univ_of_conv`**), `FFUnivRankLowerB` (general `mapRingEquiv_le_one`, `isIntegralElem_congr`, `localPoly_congrB`; `inB_congr`, `frob_congr` over variable curves; `lowerTateG` over variable objects; `lfun_lowerB`, `rank_lowerB`), `FFBSDRankBUniv` (**`reading_ffbsd_rank_B_univ_of_conv`**); compiled at the pin against the fetched O-ffbsd-b build (run 0627Z's five needed modules compiled locally first).
- Manifest line O-ffbsd-b extended with the four modules; coverage-only 51757841190 (first two modules; cancelled) and **51760344996** at 2de516fc (final).
- Annex LIV: PROMPT working note (residue conditions and `TateData` transports over variable curves and objects; timeouts over the concrete lowered curve); oldest note to PROMPT_NOTES.md; TOOLS.md regenerated; UNIVERSE_ROUTE.md status line.
- Later the same run: CI 51747153065 (run 0627Z's final) `COVERAGE 2/6`, every module standard, as expected. ShaAV reader A at every universe: route `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md` (s1)-(s7), pieces (s1)-(s5) built (`SAVUnivGen`: `lowerS`, `galE`, `continuous_galE_symm`, `h1Low`, `h1Low_injective`, `h1Low_res`; `SAVUnivInf`: `infEquiv`, `cE`, `cE_alg`; 34 declarations, standard axioms at the pin; not yet on a manifest line).
- Later still: (s6) `SAVUnivFin` (general `intValuation_transport`, `valuation_transport_dd`: Dedekind-domain valuations along ring isomorphisms; `fE`), (s7) `SAVUnivAssembly` (`reading_univ_of_claim0`) and `SAVUnivA` (**`readerA_claim_univ`: ShaAV reader A's claim at every universe from OpenAI's `SAV.main`**), 54 declarations standard axioms at the pin (O-shaav-h1 build fetched); local coverage: reader A closed. New manifest line O-shaav-univ; coverage-only dispatched at the final commit. Blocker line "O176 ShaAV (reader A) the universe" FIXED (local). Annex LIV finding recorded (coverage counts imported tool readings), fix queued (STATE step 3).

## Run 2026-12-25T1027Z
- Lock holder from 10:35Z. CI by job ID: coverage-only 51760344996 (run 0827Z's rank modules) **`COVERAGE 2/6`** as expected, the four new modules and every other standard axioms; 51764962565 (O-shaav-univ) still running at the end.
- Annex LIV, coverage gate (STATE step 3): `#closure_coverage … | <tools>` leaves out the claims of another line's reading that a line imports only as a tool (COVTOOL lines); tools listed per line in `validation/coverage_tools.txt`, read by `replay.sh` (`X_NAME`), guarded by `check_manifest.py` (a tool must be an unmarked reading of a line with another challenge); control cases tool/notool/absent/bad-tool added to `coverage_control/run.sh` (green locally and in CI list job 160049157517). O-shaav-h1 folds in O-shaav-univ's 27 modules with `Readings.FFBSDA` marked; coverage-only **51771332336** (expect `COVERAGE 2/3`).
- Target O, O176 TateDivisorsSurface reader B: universe route `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md` (u1)-(u5); (u1) and (u2) built, general and Mathlib only, 23 declarations standard axioms (`O/tate/universe/`): `UnivExtInj` (`preservesInjectiveObjects_of_separator`, `mapExt_bijective_of_separator`), `UnivSheafCompose` (`sheafCompose` preserves limits and colimits), `UnivSheafUlift` (sheafification, `PreservesSheafification`, Grothendieck abelian, `ul J` exact and fully faithful for `AddCommGrpCat.{max v w}`-valued sheaves on a small site), `UnivSepUlift` (`isSeparator_ul`), `UnivSubUlift` (`shrinkSIso`, `subobjectsFrom_ul`, `preservesInjectiveObjects_ul`, **`extEquivUl`: abelian sheaf `Ext` on a small site does not depend on the universe of the values**). Manifest line O-tatediv-b extended with the five modules (expected count unchanged); coverage-only **51777998548** at 8ea47bef. Later: (u3a) `UnivSiteLift` (`sheafLiftEquiv`, **`extEquivLiftAll`**: `Ext` through the value-universe and hom-universe lifts), on the manifest line for the next dispatch; non-vacuity `TestB.lean` (`extEquivUl` at reader B's own universe-0 sheaves).

## Run 2026-12-25T1227Z
- Lock holder from 12:30Z. CI by job ID: coverage-only 51771332336 (O-shaav-h1, tool marker) **`COVERAGE 2/3`** as expected, every module standard; 51777998548 (O-tatediv-b) run 1027Z's five `Univ*` modules standard at the pin, `COVERAGE 0/2` as expected.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u3) done and (u4) started, general and Mathlib only, 31 declarations standard axioms, local compile at the pin (`runs/2026-12-25T1227Z/O/tate/universe/`; route revised in `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`: through Mathlib's small affine étale site): `UnivEtale.etale_lift_iff`, `UnivAffineEtale.equivAE`, `sheafEquivAE`, **`UnivEtaleSheaf.extEquivLift`** (étale `Ext` on reader B's site of `Y₀` is `Ext` on reader B's site of its universe lift), **`UnivConstLift.liftZZ`**; `TestB.lean` applies them to reader B's own `ZZ`, `mu`. Manifest line O-tatediv-b; coverage-only **51792655858** at fdef2d7d (51790930899 at e7dce22d cancelled before it ran). Row O176 stays NOT DONE.
- Annex LIV: `coverage_merge.py` passes `COVTOOL` lines through split coverage runs (51771332336 printed none); EXTERNAL_BLOCKERS tooling line FIXED. PROMPT working note (instances over `max v w` stall instance search; the affine étale site before a dense-subsite proof); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh`; the Mathlib-only FFUniv chain compiled locally (6 min); reader B's reading module compiled locally for `TestB` (about 12 min).

## Run 2026-12-25T1427Z
- Lock holder from 14:35Z. CI by job ID: coverage-only 51792655858 (O-tatediv-b, fdef2d7d): run 1227Z's five `Univ*` modules 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` as expected.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u4) continued, general and Mathlib only, 24 declarations standard axioms, local compile at the pin (`runs/2026-12-25T1427Z/O/tate/universe/`): `UnivGmLift.chainSh` (the chain of sheaf equivalences sends sheafified presheaves to sheafified presheaves), **`liftGm`**, **`liftMu`**, **`UnivKummerLift.liftKummer`**, `extEquivLift_comp_extClass`, `extEquivLift_comp_mk₀`, **`liftDelta`** (the Kummer boundary along the lift), `liftMu_trans`; `TestGm.lean`: reader B's `Gm`, `mu`, `kummer` by `rfl`, the transports at reader B's universe 0. Manifest O-tatediv-b with `UnivGmLift`, `UnivKummerLift`; coverage-only 51804628114 dispatched (at c7263a99, before the last three declarations). Route status: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Row O176 NOT DONE.
- PROMPT working note (sheafified objects along a chain of dense-subsite equivalences); oldest note to PROMPT_NOTES.md; TOOLS.md regenerated (174 tools).
- Environment: pin environment by `pin_env.sh`; the Mathlib-only chain FFUniv … UnivConstLift compiled locally (20 minutes); reader B's reading module for `TestGm` (about 15 minutes).

## Run 2026-12-25T1627Z
- Lock holder from 16:28Z. CI by job ID: coverage-only 51804628114 (O-tatediv-b, c7263a99): run 1427Z's `UnivGmLift` (23), `UnivKummerLift` (5 declarations) 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` as expected.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u4), the pullback, general and Mathlib only, 57 declarations standard axioms, local compile at the pin (`runs/2026-12-25T1627Z/O/tate/universe/`): `UnivEtLift` (the lift on the small étale site is a dense subsite; `midInv`: the chain's inverse is restriction along it), `UnivBaseLift` (`preservesLimit_cospan'`: the lift preserves every pullback; `bcLift`, `siteLift`), `UnivPushLift` (`chainInvU`, `pushSq`, `isIso_pullSq`), `UnivUlPull` (`isIso_mate_sqU`: pullback of sheaves commutes with `sheafCompose U`), `UnivPullLift` (**`pullLiftIso`**); `TestPull.pullLiftB`: reader B's `pull g` along the lift. `UnivPullHLift.pullH_lift` (reader B's `pullH` along the lift up to `kappaL g`). Manifest O-tatediv-b with the six modules; coverage-only 51822864759 dispatched (51820433678 with five of them cancelled). Row O176 NOT DONE.
- PROMPT working note (mates: change the adjoints first, prove over variable categories); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh` (3 minutes); the Mathlib-only chain FFUniv … UnivKummerLift (25 modules) and reader B's reading module compiled locally.

## Run 2026-12-25T1827Z
- Lock holder from 18:33Z. CI by job ID: coverage-only 51822864759 (O-tatediv-b, d3fc956d): run 1627Z's `UnivEtLift`, `UnivBaseLift`, `UnivPushLift`, `UnivUlPull`, `UnivPullLift`, `UnivPullHLift` 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` as expected.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u4), `constMap` and `pullH`, 41 declarations standard axioms, local compile at the pin (`runs/2026-12-25T1827Z/O/tate/universe/`): `UnivKappaGen` (general, Mathlib only: `cmap_lift`, `mate_constantCommuteCompose_inv`, `isIso_mate_secSq`, `mateEquiv_symm_vcomp`, `sections_pushSq`), `UnivKappaLift` (`alphaInv`, `sig`, `ell`, `homEquiv_ell_inv`, `tauG`, `constMap_eq`, `sections_invSquare`, `sections_pushSqB`, `kappaE_eq`, `pullH_lift`). Manifest O-tatediv-b with both; coverage-only 51845182014 dispatched.
- PROMPT working note (a `≫ 𝟙` in a goal about concrete sheaves: four memory kills, cancel by a lemma over variables); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh` (2 minutes) from openai/math's toolchain and manifest; the 33 modules of O-tatediv-b imported by this run's modules compiled locally (about 30 minutes).

## Run 2026-12-25T2027Z
- Auditor from 20:27Z under run 1827Z's live `LOCK` (heartbeat 20:15Z); lock holder from 20:51Z after run 1827Z released it. CI: coverage-only 51845182014 (run 1827Z's) still running at the end; this run's 51848196051 cancelled (do not read); **51853441832** (O-tatediv-b at 05e9e251, all of this run's modules) dispatched, expect `COVERAGE 0/2`, every module standard axioms.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u5), the surface hypotheses and `K`, and (u4)(a), 75 declarations standard axioms, local compile at the pin (`runs/2026-12-25T2027Z/O/tate/universe/`): `UnivProjLift` (`projLiftIso`: `Proj` along the universe lift, general), `UnivProjProd` (`isClosedImmersion_h` for any ring map `Z → R`, any universe), `UnivProjectiveLower` (`liftProd`, `projective_lower`), `UnivSurfaceLower` (`lower_surface`), **`UnivReaderLower.reader_lower`** (reader B's hypotheses at every universe give a universe-0 lowering with OpenAI's `Smooth`, `Projective`, `krullDim ≤ 2`; against OpenAI's library), `UnivAlgClosureLower` (`acK`, `autE`), `UnivKummerEll` (`liftDelta_ell`).
- Manifest line O-tatediv-b extended with these seven modules and FFUniv's `FiniteTypeULift`, `SeparatedULift`, `SmoothULift`.
- PROMPT working note (lower what the closure uses; universe-polymorphic pieces of `Proj`); oldest note to PROMPT_NOTES.md; TOOLS.md regenerated. One earlier "universe `u`" in EXTERNAL_BLOCKERS line 145 rewritten without backticks (records hook on bare `u`).
- Environment: pin environment by `pin_env.sh` from a two-file directory (4 minutes); FFUniv chain and the 34-module chain of O-tatediv-b up to `UnivKappaLift` compiled locally (about 40 minutes); O-tatediv-b build of run 51822864759 fetched for `TestSurface.lean`.

## Run 2026-12-25T2227Z
- Lock holder from 22:30Z (no lock at the start). CI by job ID: coverage-only 51845182014 (O-tatediv-b, 0d849d51): run 1827Z's `UnivKappaGen`, `UnivKappaLift` 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` as expected; 51853441832 (run 2027Z's) still running at the end.
- Target O, O176 TateDivisorsSurface reader B: universe route piece (u4), `gmMap` and `muMap` along the lift, 57 declarations standard axioms, local compile at the pin (`runs/2026-12-25T2227Z/O/tate/universe/`): `UnivSheafifyLift` (general, Mathlib only: `eIso`, a sheafified presheaf along a change of value universe and an equivalence onto a site with a dense subsite, sections visible), `UnivGmEll` (`eGm`, `muOf`, `kummerOf`, `liftDelta_of`, `muOf_trans`), `UnivGmMapLift` (`gmMap_lift`, `muMap_lift`, general `homEquiv_mate`, `kernel_square`), `UnivPicLift` (`pullH_gmMap_lift`, `pullH_muMap_lift`, `extClass_lift`); after the records `UnivTlLift` (`h2Equiv`, `hMu_trans`, `mem_tl_iff`; the `Tl` equivalence drafted, not compiled: killed for memory). Row O176 NOT DONE.
- Manifest line O-tatediv-b extended with the four modules; coverage-only **51864281862** dispatched (51863892459 cancelled to include `extClass_lift`; do not read).
- PROMPT working note (rebuild an identification from the universal properties when its sections are not visible; `ULift.up` universe trap; `calc` across spellings); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh` (2 minutes, cache in place); O-tatediv-b build of run 51848196051 fetched; `UnivKappaGen`, `UnivKappaLift` compiled locally (absent from that build).


## Run 2026-12-26T0027Z
- Lock holder from 00:31Z (no lock at the start). CI by job ID: coverage-only 51853441832 (O-tatediv-b, 05e9e251), job 160311630233: run 2027Z's seven modules and FFUniv's three 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` (UNIVERSE-SPECIALIZED), as expected; 51864281862 still running.
- Target O, O176 TateDivisorsSurface reader B, universe route (`runs/2026-12-26T0027Z/O/tate/universe/`), local compile at the pin, standard axioms (14 declarations, `axioms.txt`): `TateClaimTransport` (general, Mathlib only: `integral_iff`, `rational_iff`, reader B's two claims along any identification of `(Pic, Tl, cl, Gal, gal)`), `UnivClLift` (`clFam_lift`, `galFam_lift`: reader B's `cl` and `gal` levels along the lift for any morphism). `tlEquiv` (`Tl` along the lift) NOT compiled: killed for memory; bisected in ten variants to the KERNEL (passes with `debug.skipKernelTC`; the membership proof of `toFun` imported from `mem_tl_iff` is one cause, fixed by `mem_lift`; a second field remains): `TlEquiv_draft.lean`, `bisect/`.
- Manifest line O-tatediv-b extended with `TateClaimTransport`, `UnivClLift` (and already `UnivTlLift`); coverage-only **51879552691** dispatched (46dc770f).
- PROMPT working note (a memory kill can be the kernel: `skipKernelTC` test, then `sorry` bisection; re-prove an imported lemma's instance in the using module); oldest note to PROMPT_NOTES.md.
- Environment: pin environment by `pin_env.sh` (Mathlib cache downloaded, 3 minutes); O-tatediv-b build of run 51845182014 fetched; run 2227Z's five modules compiled locally.

## Run 2026-12-26T0227Z
- Lock holder from 02:31Z (no lock at the start). CI by job ID: coverage-only 51864281862 (O-tatediv-b, 5448c1a5), job 160346498682: run 2227Z's four modules 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` (UNIVERSE-SPECIALIZED), as expected; 51879552691 still running.
- Target O, O176 TateDivisorsSurface reader B, universe route (`runs/2026-12-26T0227Z/O/tate/universe/`), local compile at the pin, standard axioms (`axioms.txt`): `UnivTlEquiv` (`tlEquiv`, `Tl` along the lift, by the general `subEquiv`; bisection B1 located run 0027Z's kernel kill in the inverse laws), `UnivTateBConst`, `UnivTateBFunctor`, `UnivTateBInv` (reader B's pullback functorial at every universe, `pullH_comp`, `pullH_comp_mu`), `UnivTateBId` (`pullH_id`, `pullH_id_mu`, general `pullExt_id`), `UnivTateBIsoH` (`pullHIso`, `tlIso` along an isomorphism of schemes), `UnivXbarLift` (`xbarIso`, `xbarIso_fst`, `xbarIso_conj`). Row O176 NOT DONE (assembly open).
- Manifest line O-tatediv-b extended with the seven modules (a first append went to the line's comment and was moved to the line the same run); coverage-only **51889934449** dispatched at 573d53d1, and **51890965103** at 1f009301 (adds `UnivXbarLift`).
- PROMPT working note (build a structure between concrete objects over variables and instantiate it; read the errors of the surviving bisection variant); oldest note to PROMPT_NOTES.md; `subEquiv` and `pullExt_id` registered in `TOOLS_EXTRA.txt`, TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh` (Mathlib cache downloaded); O-tatediv-b build of run 51864281862 fetched; `UnivTlLift` compiled locally.

## Run 2026-12-26T0427Z
- Lock holder from 04:30Z (no lock at the start). CI by job ID: coverage-only 51879552691 (O-tatediv-b, 46dc770f), job 160395711625: `UnivTlLift`, `TateClaimTransport`, `UnivClLift` 0 non-standard at the pin, COMPARE OK, `COVERAGE 0/2` (UNIVERSE-SPECIALIZED), as expected; 51889934449 and 51890965103 still running.
- Target O, O176 TateDivisorsSurface reader B, universe route (`runs/2026-12-26T0427Z/O/tate/universe/`), local compile at the pin, standard axioms (`axioms.txt`): `UnivTateBDeltaPull` (`delta_pull` at every universe), `UnivTateBAssembly` (`UnivTateBAssembly.phi` on `Pic`, `UnivTateBAssembly.psi` on `Tl`, `psi_cl`, `psi_gal`; over variable schemes `tlLiftIso`, `cl_square`, `gal_square`). NOT compiled: the transport of the two claims (`Transport_draft.lean`, `Claims_draft.lean`): kernel memory kill, isolated to the identification of reader B's `clZ` with `TateClaimTransport.clZ` (`bisect/T3.lean`). Row O176 NOT DONE.
- Manifest line O-tatediv-b extended with `UnivTateBDeltaPull`, `UnivTateBAssembly`; coverage-only **51908475208** dispatched (d6e90033).
- PROMPT working note (progress markers locate a killed declaration in one compile; markers are written after a failed declaration too; build composites over variables; a cross-module identification can be a kernel kill even over variables; a theorem takes only the variables its statement mentions); oldest note to PROMPT_NOTES.md.
- Environment: pin environment by `pin_env.sh` (toolchain and manifest from a blobless clone of openai/math); O-tatediv-b build of run 51864281862 fetched; ten modules missing from it compiled locally.

## Run 2026-12-26T0627Z
- Lock holder from 06:33Z (no lock at the start). CI by job ID: coverage-only 51890965103 (O-tatediv-b, 1f009301), job 160432272921: run 0227Z's seven modules 0 non-standard at the pin, `COVERAGE 0/2` (UNIVERSE-SPECIALIZED, 82 environments), as expected; 51889934449 and 51908475208 still running.
- Target O, O176 TateDivisorsSurface reader B, universe route (`runs/2026-12-26T0627Z/O/tate/universe/`), local compile at the pin, kernel included, standard axioms: `TateClaimTransportPi` (general transport at the shape of reader B's `Tl`), `UnivTateBTransport` (`tmul`, `clZ_tmul`, `clZ_comm`, `integral_transport`). Run 0427Z's kernel memory kill taken apart in `bisect/` (cause 1: abstract instance spelling; cause 2: one term identifying general and concrete forms at two different objects). Not done: rational transport, `integral_lift`, the claims at every universe.
- Manifest line O-tatediv-b extended with `TateClaimTransportPi`, `UnivTateBTransport`; coverage-only **51918669235** dispatched (06b0a687).
- PROMPT working note (shape-matched general lemmas; one theorem per concrete object, join objects by rewriting); oldest note to PROMPT_NOTES.md.
- Environment: pin environment by `pin_env.sh`; O-tatediv-b build of run 51879552691 fetched.

## Run 2026-12-26T0827Z
- Lock holder from 08:28Z (no lock at the start). CI 51908475208 and 51918669235 still in their replay step at the end of the run (coverage-only builds of O-tatediv-b take more than three hours); not read.
- Target O, O176 TateDivisorsSurface reader B (`runs/2026-12-26T0827Z/O/tate/universe/`), local compile at the pin, kernel included, standard axioms: `UnivTateBTransport` completed (`rational_transport`; `clQ_comm` by `AlgebraTensorModule.ext`; `gal_comm_bc` from the general `bc_comm`), `UnivTateBLift` (`integral_lift`, `rational_lift`), `UnivTateBClaims` (`closure_B_integral_univ`, `closure_B_rational_univ`, reader B's exact types at every universe). Local coverage `COVERAGE 2/2`.
- Manifest line O-tatediv-b: `UnivTateBTransport` path to this run's file, `UnivTateBLift`, `UnivTateBClaims` added; coverage-only **51928150276** dispatched (02832e20); full two-kernel replay **51928445262** dispatched (05612ed6). Reader A sized: `runs/2026-12-26T0827Z/O/tate/A_ROUTE.md`.
- Annex LIV: `scripts/start_run.sh` adds an 8 GB swap file when the session has none (run 0427Z's `UnivTateBAssembly` was killed twice here without it, compiled with it). PROMPT working note (tensor-product equations at reader-B objects by `ext` or a lemma over variables, never `induction`; the swap); oldest note to PROMPT_NOTES.md.
- Environment: pin environment by `pin_env.sh`; O-tatediv-b build of run 51889934449 fetched; four modules missing from it compiled locally.

## Run 2026-12-26T1027Z
- Lock holder from 10:35Z (no lock at the start). CI by job ID: coverage-only 51908475208 (O-tatediv-b, d6e90033), job 160488244419: every module 0 non-standard at the pin, `COVERAGE 0/2` (UNIVERSE-SPECIALIZED), as expected for that commit; 51918669235 (06b0a687), job 160520685090: 0 non-standard, COMPARE OK, `COVERAGE 0/2`, as expected; 51928150276, 51928445262 still running.
- Target O, O176 TateDivisorsSurface reader A, route pieces a0-a2 (`runs/2026-12-26T1027Z/O/tate/A/`), local compile at the pin, standard axioms (`axioms_slice.txt`, `axioms_tateah.txt`): `SliceShriek` (extension by zero along a slice, its adjunction and exactness, `extShriekEquiv`), `SliceShriekFree` (`isoOfHomEquiv`, `shriekConstIso`, `extFreeYonedaEquiv`), `SliceFreeUlift` (`extZEquiv`), general and Mathlib only; `TateAH.hhEquiv`, `TateASlice.hhBig` at reader A's objects; `TateAHyp` (a0); `SmallBig` (a3, general: `lan_preservesFiniteLimits_of_flat'` for any size, `hSmallBig`), `TateASmall.hhSmall`, `TateAB` (`chgUnivAdd`, `hhB`: reader A's cohomology of `X` is reader B's), `TateAGm` (`gmIso`, `muIso`).
- New manifest line O-tatediv-a (reader A); coverage-only 51939363697 (6f1a7a57) cancelled when `SmallBig`, `TateASmall` were added; coverage-only 51940803800 (bc5c6bc6) cancelled when `TateAHyp`, `TateAB` were added; coverage-only 51941492441 (fdc1cafa) cancelled when `TateAGm` was added; coverage-only **51942209167** dispatched (d84c3493).
- Annex LIV: `scripts/start_run.sh` re-runs itself once after its checkout (bash read the replaced file at the old offset and skipped the swap section); PROMPT.md's start line checks out `origin/main` before starting it. PROMPT working note (Ext between sites by an explicit exact adjoint pair; `isoOfHomEquiv`; dense-subsite instance at `(Over.mk g).left`); oldest note to PROMPT_NOTES.md; TOOLS.md regenerated (4 tools).
- Environment: pin environment by `pin_env.sh`; O-tatediv-b build of run 51889934449 fetched (not needed: this run's modules are Mathlib only plus the readings); swap added by hand.

## Run 2026-12-26T1227Z
- Lock holder from 12:33Z (no lock at the start). CI by job ID: coverage-only 51928150276 (O-tatediv-b, 02832e20), job 160551005527: 87 modules 0 non-standard at the pin, COMPARE OK, **`COVERAGE 2/2`** (reader B's two claims closed by `UnivTateBClaims`), as expected; 51928445262 (two-kernel replay O-tatediv-b) and 51942209167 (coverage-only O-tatediv-a) still running at 13:45Z.
- Target O, O176 TateDivisorsSurface reader A, piece a5 second half (`runs/2026-12-26T1227Z/O/tate/A/nat/`), local compile at the pin, standard axioms (`axioms_*.txt`): `ExtNat` (general, Mathlib only), `TateANat` (general), `TateANatB` (`hhB_comp`, `kummerIso`, `muIso_trans`, `TateANatB.phi`, `TateANatB.psi`, `psi_tr`, `psi_kummer`).
- Manifest line O-tatediv-a extended by the three modules; coverage-only **51956247633** dispatched (431508f6).
- Annex LIV: `scripts/start_run.sh` piped `add_swap.sh` into `head -1`, whose early exit killed the script by SIGPIPE under `pipefail` right after the swap line (no Lean, cache or hook); now `sed -n 1p`. Run 1027Z's start experiment (a) evaluated positive, its note (c) positive. PROMPT working note (universe-ambiguous `HasExt` instances break `rw`; `(S := …)`; markers for elaboration cost); oldest note to PROMPT_NOTES.md; TOOLS.md regenerated.
- Environment: pin environment by `pin_env.sh`; 8 GB swap by `start_run.sh`.
- After the records commit (LOCK re-taken 13:46Z): `runs/2026-12-26T1227Z/O/tate/A/gal/TateAGal.lean` (`xk_left`, `proj_left`, `galAut_left`: reader A's Galois action on `X_K` is reader B's `conj`), local compile at the pin, standard axioms; added to line O-tatediv-a (not in 51956247633).

## 2026-12-26T1427Z (scheduled run)
- Env: repo ok (stale local `main` moved to origin/main first); Lean by `start_run.sh` (one start, SIGPIPE fix confirmed); pin environment by `pin_env.sh`; line O-tatediv-a rebuilt locally by `chain_build.sh` (35 min); 8 GB swap, no kill.
- CI read: 51942209167 (coverage-only O-tatediv-a) `COVERAGE 0/4`, every module standard axioms, as expected; 51928445262 (O-tatediv-b replay) replay job PASSED match, axioms, nanoda; leanchecker shards running.
- **O176 reader A, piece a6** (`runs/2026-12-26T1427Z/O/tate/A/pull/`, local compile at the pin, standard axioms): general `PullNat` (naturality in the object of an `Ext` transport from one unit equation); `TateAPull.hhB_pull`; `TateAAlpha` (`q`, `beta`, `alpha`); `TateAPullB` (`phi_pull`, `psi_pull`, `mu_compat`: reader A's pullback on `Pic` and on the levels is reader B's `pullH` with `gmMap`, `muMap`, given `UnitEq` and `GmEq`); `TateAGmSec.toSheafify_gmIso_inv`; `TateAGmEq.gmEq` (`GmEq` proved for every morphism), so `TateAGmEq.phi_pull`, `psi_pull` need only `UnitEq`; `TateAGalB.psi_galLvl`, `psi_cycleLvl` (Galois action and level cycle class, given `UnitEq`). Manifest O-tatediv-a extended; coverage-only 51966490692, 51968616646 and 51969073781 (the whole line) dispatched. Row O176 NOT DONE.
- Annex LIV: PROMPT note (unit-map reduction; `erw` recipe through `TateAGm.compat`; fetch the newest finished `ext-build-<line>` artifact before rebuilding a line locally); oldest PROMPT note moved to `PROMPT_NOTES.md`.
