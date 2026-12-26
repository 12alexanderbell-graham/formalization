# BLUEPRINT

## Trust track T1 (definition fidelity), `Checked/Fidelity/` (specs, pins) and `Work/Fidelity/` (benchmarks, blind originals)
- Specs + `meets_spec`: LumDistSpec, LumDistSpec2, HubbleSpec, DecelSpec, AngDistSpec, FlatLCDMSpec: **PROVED** (CI 41114284138). Run 2028Z: FlatLCDMSpec2 + FriedmannLCDM (blind), RedshiftSpecCore, CosmoCoeffSpecCore, YRedSpec, Omega0Spec, CurvKSpec (blind, verbatim): AUDITED (`runs/2026-10-30T2028Z/audit_friedmann.md`, `audit_pins2.md`), CI in STATE.
- Pins (17 definitions): `lumDistSpec2_pins`, `hubbleSpec_pins`, `decelSpec_pins`, `angDistSpec_pins` (PROVED); run 2028Z: `flatLCDMSpec2_pins` + `isFlatLCDM_iff_friedmann` (PROVED, CI 41125393349), `redshiftCore_pins`, `cosmoCoeffCore_pins`, `yRedSpec_pins`, `omega0Spec_pins`, `curvKSpec_pins`, `lumDistFlat_pins`, `comoving_pins`, `flatCPL_pins` + `isFlatCPL_iff_friedmannCPL`, `ricciSpec_pins`, `rhoM_eq_dust`, `friedmannEq_iff_blind`, `masterEq_iff_blind` (AUDITED; CI in STATE).
- Trust map (`scripts/trust/StatementDeps.lean`, `TRUST_MAP.md`, CI step): per headline, the definitions its statement rests on. 77 of 82 physics headlines rest only on pinned definitions. Unpinned: `dQFlat` (F5), `transverse` (helper).
- Mutation benchmark: 30/30 blind + 10/10 author refuted (Work). Spec gaps: 4 + 4 found, all closed by pins.
- Run 2228Z: `transverse` pinned (`Checked/Fidelity/TransverseSpec.lean`, blind ODE law, `transverseSpec_pins`); `dQFlat` PRINTED. 101/101 headlines on pinned definitions; CI-blocking.

## Trust track T2 (statement fidelity), `Checked/Trust/`
- `NonVacuity.lean` (obligation generator, `nonvacuity%`), `Witnesses.lean` (62 witnesses): **PROVED**-level checks in CI (blocking). Adversarial review `runs/2026-10-30T2228Z/nv_adversary.md`.
- Next: hypothesis necessity (T2b).
- Run 2026-11-04T2228Z: generated claims `scripts/trust/Claims.lean` → `CLAIMS.md` (151 headlines; phrases `scripts/trust/phrases.txt`, lint `scripts/trust/check_claims.py`), CI-blocking; red team J results `runs/2026-11-04T2228Z/t5/RESULTS.md`.
- Run 2026-11-08T2228Z: phrase roles, signs and names from blind readers — `scripts/trust/phrase_roles.txt` (copies of `runs/2026-11-08T2228Z/roles/ROLES.txt`, `names/NAMES.txt`), `check_claims.py` P3–P6, `scripts/trust/phrase_polar_baseline.txt` (shrink-only); round Z `runs/2026-11-08T2228Z/t5/`.
- Run 2026-11-09T0228Z: phrases generated from blind texts — clause reader `runs/2026-11-09T0228Z/clauses/CLAUSES.txt`, letter reader `symbols/SYMBOLS.txt` (copied into `scripts/trust/phrase_roles.txt`), exclusions `scripts/trust/phrase_clause_baseline.txt` (shrink-only), generator `runs/2026-11-09T0228Z/scripts/gen_phrases.py`; `check_claims.py` P7 `coverage` (`p7_tokens`, `_match`, `_verb_ok`, `registry_names`), P8 `registry_complete`, `registry_removals`, P9 `clause_baseline`; judge `runs/2026-11-09T0228Z/t5/judge_AA.py`.

## Trust track T5 checks added run 2026-11-04T1028Z (after blind red team G, 8/8 accepted)
- Number rule (rule 5 of `scripts/trust/check_prose.py`): blocking; units read; citations only from `scripts/trust/citations.txt`.
- Frozen docstrings of every Checked declaration (`doc:` entries from `scripts/trust/StatementDeps.lean`).
- `scripts/trust/check_trusted_defs.py --base`: every new or changed TRUSTED_DEFINITIONS.md line disclosed.
- `scripts/trust/AuditClosed.lean` + `scripts/trust/audits.txt` (418 closed audit theorems) + `check_audits.py`: closed audits stay closed (CI work job).
- Next node: parameter-level prose (G02/E08).

## B1 (THE RESULT part 2), `Checked/Cosmography/B1Truncation.lean`
- Bridge `lumDistFlat_flatLCDM` (FTC, substitution v = (1+z)^{-1/2}): **PROVED** (AUDITED).
- Certified enclosures of ∫ 2/√(Ω+(1−Ω)v⁶) (Riemann sums, tangent/secant bounds; `J_lower`, `J_upper`, tool lemmas `rsum_le_integral`, `integral_le_lsum`, `tangent_le`, `le_secant`): **PROVED** (helpers).
- `cubic_misses_z3`, `cubic_misses_z7`, `cubic_shape_miss`: **PROVED** (AUDITED). Witness `exists_flatLCDM_on`: PROVED.
- `Checked.Cosmography.B1Sep.cubic_separation` (any cubic agreeing with exact ΛCDM within 0.05 mag at z = 3, 7 up to an offset lies > 5/4 from the ΛCDM point) and `cubic_direction` (on the side a₂ − a₂^ΛCDM < 7 log₁₀2 (a₃ − a₃^ΛCDM)): **PROVED** (AUDITED, run 0828Z; frozen first; both blind restatements closed in Lean; referee STANDS-WITH-CORRECTIONS; NV witness `B1SepWitness.hyps_satisfiable`).
- Run 2026-11-04T0228Z: second-order certified quadrature (`Checked/Cosmography/B1FitTools.lean`: `cell_lower`, `cell_upper`, `sum_lower`, `sum_upper`; certificates `B1FitCerts.lean`); `Checked.Cosmography.B1Fit.fit_direction` (fit level: three quasar-range redshifts, Ω ∈ [0, 1]) and `Checked.Cosmography.B1FitRL19.rl19_box_unmatched` (C27): **PROVED** (AUDITED; frozen first; blind restatements closed in Lean; referee STANDS-WITH-CORRECTIONS; NV witnesses `B1FitWitness.hyps_satisfiable`, `B1FitRL19.hyps_satisfiable`).
- Run 2026-11-04T1228Z: `Checked.Cosmography.B1L19.l19_sq_central`, `l19_sqg_central`, `l19_sq_box`, `l19_sqg_box` (Lusso et al. 2019 Table 2 quasar fits vs exact flat ΛCDM: residual rises > 7/20, > 3/10 mag between 1 + z = 2√2 and 4√2, and strictly beyond the 1σ ends, every Ω ∈ [0, 1]): **AUDITED** (frozen first 6dd5bc8; blind restatement closed in Lean; referee STANDS-WITH-CORRECTIONS; NV witnesses `B1L19.hyps_satisfiable_central`, `hyps_satisfiable_box`) and **PROVED** (promotion CI 41836943693 green). Certificates `B1L19Certs.lean` (ratio 2J₅/J₃ ≥ 2.84, 8 Ω-pieces).
- Run 2026-11-04T2028Z (Work, promotion next run): `Work/Cosmography/B1L19CurvedTools.lean` (integrand gC m k v = 2/√(m + k v² + (1−m−k)v⁶), positivity on the domain, bridge `comoving_eq` and `lumDist_eq` for the pinned `lumDist K`, tangent/chord cells linear in (m, k), `cell_y` side conditions from rational checks), certificates `B1L19CurvedCerts{0,1,2}.lean` + dispatch `B1L19CurvedRatio.lean` (42 boxes), reduction `B1L19CurvedProof.lean` (`S_ratio`: sin bounds; `delta_core`: shared with the audit), statements `B1L19Curved.lean`, audit `B1L19CurvedAudit.lean` (`comoving_eq_within`: one-sided derivatives, free H₀).
- Next node: the least-squares/minimax fit as a Lean object with certified residuals; σ comparison needs the RL19 covariance (not printed).

## Trust track T3 (transcription fidelity), `Checked/Trust/`
- `SecondReading.lean` (blind second transcription, 23 coefficients), `Transcriptions.lean` (23 agreement theorems). Next: remaining 15 PRINTED definitions.

Target 1: cosmographic (low-redshift) expansions. Nodes with statuses (annex XXXVIII). Mathlib-only; definitions mirror Physlib's.

- `peano2` (Peano 2nd-order Taylor at a point, a differentiable near, a′ differentiable at t₀): PROVED (helper, Checked).
- `peano3` (3rd order): PROVED in Work (helper; copy in Checked).
- M1 `lookback_second_order` (o(z²)): **PROVED** (Checked, AUDITED).
- M1b `lookback_second_order_bigO` (O(z³), C³): **PROVED** (Checked, AUDITED).
- M2 d_L = (c/H₀)[z + ½(1 − q₀)z² + o(z²)], needs χ = c∫dt/a expansion and r = S_k(χ): **flat case done in y** (F4 node; to y³); z version and curved S_k not started.
- Tool `littleO_of_hasDerivAt` (R(t₀)=0, R′ = o((t−t₀)ⁿ) ⇒ R = o((t−t₀)ⁿ⁺¹); mean-value inequality) + FTC for χ = ∫dt/a: **PROVED** (Checked, in `BambaDLy`). Gives the comoving distance to any order from the Taylor polynomial of 1/a.
- M3 d_L z³ coefficient −(1/6)[1 − q₀ − 3q₀² + j₀ + kc²/(H₀²a₀²)] (curvature enters): not started.
- M4 series inversion to fifth order: **done for lookback time** (`Checked.Cosmography.CCS.inversion`: if u = A(x) + o(x⁵) with A the quintic of (A1), then x − P(1/u − 1) = o(x⁵); truncated-power method with sympy-generated remainder polynomials, `runs/2026-10-30T0628Z/scripts/gen2.py`). Reusable for d_L, d_Q, χ series (C1, M2, M3) by changing A and P.
- F1 (was C2) `flatLCDM_coeffs`, `avilesL0Claim_false`, `avilesM0Claim_false`, `printedL0_false_at`, `printedM0_false_at`: **PROVED** (Checked, AUDITED). Method reusable: polynomial Friedmann identity, repeated `step`, generated certificates.
- F2 (was C4) `Checked.Cosmography.CPL.flatCPL_coeffs` (q₀…l₀ of flat matter + CPL, every Ω, w₀, wₐ), `printedL0_ne`, `clsL0Claim_false`, `CPLExistence.exists_flatCPL`, `printedL0_false_at`: **PROVED** (Checked, AUDITED; CI in STATE). Reusable: `CPLExistence.exists_local_model` (any smooth law H/H₀ = E(a/a₀) has a C⁵ model near t₀; Picard–Lindelöf), and the two-identity generator `runs/2026-10-30T0430Z/scripts/gen_cpl.py` (auxiliary function for non-polynomial factors + chain-rule identity).
- F3 (was C3) `Checked.Cosmography.CCS.lookback_fifth_order` (general fifth-order lookback series, any C⁵ a), `printedD4_fails`, `printedD4_fails_past`, `ccsD4Claim_false`, `ccsD4ClaimPast_false`: **PROVED** (Checked, AUDITED; CI in STATE).
- R⁵_D (CCS 2008 A5, comoving distance in powers of H₀D/c, l₀/6 vs l₀/720): sympy only; would need χ(x) = ∫dx/A(x) expansion (Taylor of 1/a, integrate): not started.
- F5 (was C1) `Checked.Cosmography.CVdQ.dQ_y_third_order` (flat d_Q(y) to y³), `printedQ2_fails_past`, `cvdQClaim_false`, `cvdQClaimPast_false`: **PROVED** (Checked, AUDITED; CI in STATE). Tool `rpow_expansion` ((1−u)^{3/2} to u², by two MVT steps).
- F4 (was C5) `Checked.Cosmography.BambaY.lumDist_y_third_order` (flat d_L(y) to y³, any C³ a), `printedD2y_fails`, `printedD2y_fails_past`, `bambaD2yClaim_false`, `bambaD2yClaimPast_false`: **PROVED** (Checked, AUDITED; CI in STATE).
- F6 (was C6) `Checked.Cosmography.BambaK.lumDist_y_fifth_order` (curved d_L(y) to y⁵, every real K, any C⁵ a; d_L = a₀(1+z)S_K(∫dt/a)), `printedD3y_fails[_past]`, `printedD4y_fails[_past]`, `bambaD3yClaim[Past]_false`, `bambaD4yClaim[Past]_false`, Milne instances: **PROVED** (Checked, AUDITED; CI in STATE). Helper `Checked.Cosmography.Transverse.transverse_expansion` (S_K(χ) to χ⁵). Tool: truncated-series algebra `approx_mul`/`approx_pow` (f ≈ p means f − p(X) = o(X⁵)), generator `runs/2026-10-30T1028Z/scripts/gen_curved.py`.
- F7 (was C7) `Checked.Cosmography.BambaA.angDist_y_fifth_order` (curved d_A(y) to y⁵), `printedDA3_fails[_past]`, `printedDA4_fails[_past]`, `bambaDA*Claim*_false`, Milne D⁴ instance: **PROVED** (Checked, AUDITED; CI in STATE). Corollary: (1−y)²·F6 theorem + one `ring` identity.
- F8 (was C9) `Checked.Cosmography.BambaZ.lumDist_z_fifth_order`, `angDist_z_fifth_order` (curved d_L(z), d_A(z) to z⁵, every real K, any C⁵ a), `printedDL4z_fails_past`, `printedDA4z_fails_past`, `bamba*Claim*_false`, Milne instance: **PROVED** (Checked, AUDITED; CI in STATE). Method: exact identity (1+z)⁵[S_y(z/(1+z)) − S_z] = z⁶W (`runs/2026-10-30T1232Z/scripts/gen_z.py`) + `transfer` (o(y⁵) → o(z⁵)).
- F9 (was C13, C11) `Checked.Cosmography.FRCosmo.fR_values` (metric F(R) FLRW: F(R₀), F″(R₀), F‴(R₀) from q₀…l₀, every model, no nondegeneracy), `curv_derivs`, `exists_LCDM_model`, `printedR3Claim_false`, `printedF0Mul_false_at`, `printedF0ClaimMul_false`, `printedF0_false_at`, `printedF0Claim_false`: **PROVED** (Checked, AUDITED; CI in STATE). Method: differentiate the master equation as an eventual identity (derivative uniqueness), H-derivatives from cosmography (`hvals`), sympy certificates (`runs/2026-10-30T1428Z/scripts/cert_lean.py`).
- F10 (was C14) `Checked.Cosmography.FREta.eta_ratios`, `eta20_hasDerivAt`, `eta30_hasDerivAt`, `printedEta20_false_at`, `printedEta30_false_at`, `printedEta*Claim_false`, `eta_numbers`: **PROVED** (Checked, AUDITED; CI 41093965309). Tool: `hasDerivAt_mul_cont` (ε·K(ε) has derivative K(0) when K is only continuous at 0).
- F11 (was C15, C16) `Checked.Cosmography.DemianskiZ.flat_corrections`, `demDL4_fails_past`, `demDA4_fails_past`, `demD*zClaim*_false`: **PROVED** (Checked, AUDITED; CI in STATE). Pattern: any printed z-series to z⁵ is checked against `BambaZ.lumDist_z_fifth_order`/`angDist_z_fifth_order` in one subtraction (`not_isLittleO_self_past_z`).
- C10 (R⁴_D, R⁵_D): next; comoving distance in powers of H₀D/c via `littleO_of_hasDerivAt`, then S_K.
- C11–C14 (Sec. XI F(R) cosmography): algebraic relations between R-derivatives and (q₀, j₀, s₀, l₀); Lean route: R = −6(Ḣ + 2H²) derivatives at t₀ as polynomial identities in a⁽ⁿ⁾(t₀) (no asymptotics).
- T5 (run 0028Z): false-acceptance benchmark `runs/2026-10-31T0028Z/t5/` (24 seeded defects, 3 red teams, judge harness). Checks added: frozen registry (`scripts/trust/frozen.txt`, `check_relock.py`), unused binders, pin shape, records citations, Work-import ban, stale map. Before 15/15 accepted, after 6/15 (A+B).
- Chemistry (run 0628Z) `Checked.Chemistry.CubicEOS.isCritical_iff`, `critCubic_existsUnique`, `exists_unique_critical`, `vdW_constants`, `rk_constants`, `pr_constants`: **PROVED** (Checked, AUDITED). Methods: critical conditions → one cubic by `linear_combination`; root uniqueness by the convexity identity; constants by reduction modulo the critical cubic (sympy quotient `runs/2026-10-31T0628Z/scripts/red.py`) + root enclosure (`root_bounds`). Pin `Checked.Fidelity.CriticalSpec.criticalSpec_pins`.
- Chemistry (runs 2026-10-31T1228Z/1428Z, 2026-11-04T0028Z) `Checked.Chemistry.Coexistence.vdW_coexistence_exists`, `vdW_coexistence_unique`: **PROVED** (Checked, AUDITED; frozen 1432f15). Methods: reduced variables; uniqueness window by Rolle, root localisation of g′ (divided difference) and rational brackets with one log bound per side (`CoexistenceReduced.reduced_window`); existence by continuity of compact suprema of ψ_π on two windows + IVT, interior maximizers lie on the isotherm (`CoexistenceExists.reduced_exists`); ω from the window (`acentric_window`). Pin `Checked.Fidelity.MaxwellSpec.maxwellSpec_pins` (equal-chemical-potential law); mutants 10/10 refuted (`Work/Fidelity/MaxwellMutantsReject.lean`).
- T2c prose and meaning (run 1028Z): `scripts/trust/check_prose.py` (blocking) checks docstrings, names and statement shape against `.lake/meaning.jsonl` (pinned definitions and written-out pinned laws each headline reaches; shape after unfolding the program's claims); docstrings of headlines and pinned definitions frozen. Closed T5 holes A04, A05, B04, D04; red team E judged in `runs/2026-10-31T1028Z/t5/RESULTS.md`.
- T5 blind round F (run 2026-11-04T0428Z): red team F (Sonnet, 8 defects against 7221e29) all accepted by the checks of 7221e29; new checks: independent second readings (StatementDeps), frozen `doc:`/`moduledoc:` entries, code-span decimals (`check_numbers.py`), `check_trusted_defs.py`. Table `runs/2026-11-04T0428Z/t5/RESULTS.md`. Open: STATE.md numbers and prose, fractions in FINDINGS.

- T5 blind round H (run 2026-11-04T1428Z): red team H (Sonnet, 8 defects against d714f04) all accepted by the checks on main; new: check_prose rule 6 (parameters: generalising words must name universally bound data; `bound`/`roles`/`fixed` in meaning.jsonl, equation-fixed parameters, registry `param_nouns.txt`, TRUST_MAP 'Fixed by the statement' column, packet line), rule 5 sign and per-headline citations (`citation_owners.txt`), rule 7 (module-doc numbers), guarded 'unchecked prose' banner in README/STATE; rule 6 blind on its class 3/4; after all fixes 1/8 (`runs/2026-11-04T1428Z/t5/RESULTS.md`).

## Rigorous simulation (THE RESULT part 1), `Work/Sim/` (run 2026-11-04T0628Z)
- Tools `ODETools.lean` (`evalQ`, `dEvalQ`, `hasDerivAt_evalQ`, `abs_evalQ_le`, `evalQ_ge`, `evalQ_le`, `gronwallBound_le_cell`): PROVED (Work).
- `DuffingCell.lean` (`lip_box`, `in_box`, `right_of_Icc`, one-cell Grönwall step): PROVED (Work). `DuffingCerts.lean` (24 generated steps): PROVED (Work).
- `DuffingExists.lean` (clamped Hamiltonian field, Picard–Lindelöf, exact invariant): PROVED (Work).
- `Duffing.lean`: core theorem for one-sided solutions, `duffing_first_zero`, `duffing_exists`: PROVED (Work), frozen 3cf671f. `DuffingAudit.lean`: blind closed, spec met.
- Promotion to Checked (run 0628Z): `Checked/Sim/`, `IsDuffingSolution` pinned; PROVED (CI 41795488679).
- Run 2026-11-04T0828Z: `Validated.lean` (`tube_cell`: confinement by the enclosure, continuous induction, any normed space): PROVED (Work). `MMCell.lean` (reduced Michaelis–Menten field, `lip_box`, cell step for any field equal to it on the box, `lower_of`/`upper_of`), generated `MMCerts.lean` (57 steps) and `MMEnclose.lean` (chaining): PROVED (Work). `MichaelisMenten.lean`: `mm_half_conversion`, `mm_solution_exists` (clamped field + same enclosure): PROVED (Work), frozen f764635. `MMAudit.lean`: blind closed, spec met. Checked copies on branch `wip/mm-checked`.
- Michaelis–Menten promotion: PROVED (main CI 41813186514, read run 1028Z).
- Run 2026-11-06T0428Z: logarithmic-norm cell step `OneSided.lean` (`onesided_cell`: weighted 2-D norm, touching-point comparison) and Robertson (`RobCell.lean`, generated `RobCerts{0..4}.lean`, `RobExists.lean`, `Robertson.lean`): PROVED (Work), blind closed (`RobAudit.lean`), spec + pin (`RobPin.lean`).
- Run 2026-11-06T0628Z: Robertson promoted (`Checked/Sim/{OneSided,RobCell,RobCerts0..4,RobExists,Robertson,RobPin}.lean`, `Checked/Fidelity/RobSpec.lean`, `Checked/Trust/SecondReadingRob.lean`); per-cell weight `Work/Sim/RobCellD.lean` (`cellD`, `stepD`, `weight_down`).
- Next node: shear-weight cell step (weight d²e₂² + (e₃ + c e₂)², μ ≈ −2/t) and Robertson at t = 10¹¹; n-dimensional one-sided step; generator for arbitrary polynomial fields.

## Data claims (THE RESULT part 1, "test suites"), `Checked/Data/` (run 2026-11-04T1628Z)
- `FR13Tools.lean`: generic over any H(z) table: closed form of the H₀-marginalised χ² (Gaussian integral), √ bounds without certificates, log comparison, group lemma. `FR13Certs.lean`, `FR13ValCerts.lean`: generated (`runs/2026-11-04T1628Z/scripts/gen_fr13.py`). `FR13Val.lean`: continuity, value and log bounds. `FR13.lean`: the eight headlines. PROVED (Work 8a6faf3; Checked: STATE).
- `Work/Data/FR13Audit.lean` (+ `FR13GapCerts.lean`, `gen_gap.py`): blind restatement closed. `Work/Data/FR13Transcription.lean`: second reading agrees.
- Next node: bridge to pinned `hubble`/`redshift` (`IsFlatLCDM`); profile-likelihood intervals; a second, larger data set.

## Chemistry: Redlich–Kwong coexistence, `Checked/Chemistry/RK*.lean` (run 2026-11-04T1828Z)
- `RKReduced.lean`: reduced isotherm g θ x = θ/(x−1) − 1/(x²+x), primitive ψ, critical-point quartic q θ (linear in θ), `reduced_window` for every θ in a rational interval; generated certificates (`runs/2026-11-04T1828Z/scripts/gen_rk.py`); `rk_unique_core` (θ and P_c from the critical point via `CubicEOS.reduced`, √0.7 and x_c enclosed).
- `RKExists.lean`: equal maxima on liquid [1.1, 1.5] and gas [60, 110] windows, IVT (`gen_rk_exists.py`). `RKAcentric.lean`: the two headlines.
- `Work/Chemistry/RKAcentricAudit.lean`: blind restatement closed.
- Next node: SRK/PR with Soave's κ(ω) on the same template (two α parameters enclosed instead of one).

## Mathematics: Lane–Emden n = 3 constants, `Work/Math/` (run 2026-11-05T0028Z)
- `LEStart.lean`: singular start (comparison from the singular end, `bound_from_zero`; continuous induction), interface `start`.
- `LECell.lean`: time-dependent tube cell (`tube_cell_t`), Lipschitz bound on a slab, Lane–Emden cell step. `LECerts.lean` (start instance), `LECerts1–3.lean` (90 cells, generated by `runs/2026-11-05T0028Z/scripts/emit_le.py` from `gen_le.py`), `LEChain.lean` (`chain`).
- `LaneEmden.lean`: `core` on [0, 69/10] and the frozen headline. `LaneEmdenBlind.lean` + `LEBlindBridge.lean`: blind restatement closed.
- `LEExistsLeft.lean` (Volterra fixed point on [0, 1/2]), `LEExistsRight.lean` (Picard–Lindelöf on [1/2, 7], clamped energy), `LEExists.lean` (`glue`, `exists_solution`); `LaneEmdenAudit.lean` (blind closure against Checked, non-vacuity).
- Promoted (run 2026-11-05T0228Z) to `Checked/Math/` (same module names, namespace `Checked.Math`), by `runs/2026-11-05T0228Z/scripts/promote_le.py`.
- Next node: uniqueness (Grönwall on the Volterra form); n = 3/2, Bonnor–Ebert on the same machinery.

## Data claims: Moresco et al. 2016 Table 5, `Work/Data/` (run 2026-11-05T0428Z)
- `Moresco16.lean`: `m16Table` (Table 4, PRINTED), `e2OL`, `chiSqOL`, `chiSqLine`; helpers `term_bound`, `log31_lt`, `log35_lt`; frozen `table5_{oL,pw,line}_inconsistent`, `oL_bic_exceeds`, `line_bic_exceeds`.
- `Moresco16Certs.lean`: generic step `term_le` (√y within ε of s ⇒ bound on (c√y − d)²/σ²) and certificate vectors (`runs/2026-11-05T0428Z/scripts/gen_m16.py`). `Moresco16Blind.lean` (Sonnet) + `Moresco16BlindClosed.lean`: blind restatement closed.

## Mathematics audit: `Work/Math/LaneEmdenNearMiss.lean` (run 2026-11-05T0428Z)
- `near_miss_initial` (scaling symmetry of the n = 3 equation applied to `Checked.Math.LEExists.exists_solution`), `mutant_n5` (θ5 = (1 + ξ²/3)^(−1/2)), `mutant_n1` (sinc; right derivative at 0 from `sin_lt`, `sin_gt_sub_cube`; φ continuity from `sin_bound`, `cos_bound`).


## Part 2: certified minimum of a fit statistic, `Work/Data/Moresco16Min*.lean` (run 2026-11-05T0628Z)
- `Moresco16MinTools.lean`: `Lf`, `alf`, `gam` (tangent bound of β, α, γ of the H₀-quadratic), `ge_of_point`, `box_bound` (corners ⇒ box), ℚ mirrors `tQ`, `LfQ`, `alfQ`, `gamQ` with cast bridges, `BoxOK` (decidable), `box_boundQ` (closes a box from `decide +kernel`).
- `Moresco16MinCerts0–3.lean` (leaves), `Moresco16MinCover.lean` (bisection tree, root `n` on [−1, 1] × [0, 4]): generated by `runs/2026-11-05T0628Z/scripts/emit_min.py` from `gen_min.py`'s tree.
- `Moresco16Min.lean`: the five frozen headlines. `Moresco16MinBlind.lean` (Sonnet) + `Moresco16MinBlindClosed.lean`: blind restatement closed.

## Part 3: definition labels with evidence, `Checked/Trust/{SecondFormulation,SecondFormulationCosmo,Formulations,FormulationsCond}.lean` (run 2026-11-05T0828Z)
- `SecondFormulation.lean` (blind, chemistry/data), `SecondFormulationCosmo.lean` (blind, sympy-derived series coefficients; uses `SecondReading.D1…`, `P0…Q3`): copied verbatim from `runs/2026-11-05T0828Z/blind/`.
- `Formulations.lean`: `agree_<name> : @program = @SecondFormulation.<name>` for 20 definitions (generated, `runs/2026-11-05T0828Z/scripts/gen_formulations.py`); `FormulationsCond.agree_margChiSq_pos` (σ > 0 only).
- Rules in `scripts/trust/StatementDeps.lean` (labels FORMULA/MATH/WITNESS/PRINTED need agreements or baseline; COMPOSITE/CLAIM structural; SPEC used by a pin; label whitelist), baseline guard `scripts/trust/check_formulas.py`, baseline `scripts/trust/formula_baseline.txt`; CLAIMS.md wording in `scripts/trust/Claims.lean` (`explain`).

## Moresco 2016 in Checked, `Checked/Data/Moresco16*.lean`, `Checked/Trust/*M16.lean` (run 2026-11-05T1028Z)
- `Moresco16Certs`, `Moresco16`, `Moresco16Lower`, `Moresco16MinTools`, `Moresco16MinCerts0–3`, `Moresco16MinCover`, `Moresco16Min`: the Work modules of runs 0428Z/0628Z, copied by `runs/2026-11-05T1028Z/scripts/promote_m16.py` (namespace Checked.Data, specific imports), module docs by `moddocs_m16.py`.
- `SecondReadingM16` (blind restater's table), `TranscriptionsM16.agree_m16Table`; `SecondFormulationM16` (blind, brief `runs/2026-11-05T1028Z/blind/briefM.md`), `FormulationsM16.agree_{e2OL,chiSqOL,chiSqLine}`.
- `Work/Data/Moresco16PromotionAudit.lean`: Work = Checked definitions (rfl); blind claims from the Checked headline.

## Peng–Robinson at ω = 1, `Checked/Chemistry/PR{Reduced,Core,Exists,Acentric}.lean` (run 2026-11-05T1228Z)
- `PRReduced`: reduced isotherm g θ x = θ/(x−1) − 1/(x²+2x−1), primitive ψ with (√2/4)(log(x+1+√2) − log(x+1−√2)), sign polynomial q; generated from `RKReduced` by `runs/2026-11-05T1228Z/scripts/emit_pr.py` (certificates `gen_pr.py`); `window_of_maxwell`.
- `PRCore`: θ_c = (x−1)²(2x+2)/(x²+2x−1)², Soave factor, p_s/P_c = π_s·α·(x²+2x−1)²/(x²−2x−1), certified logs; `pr_unique_core`.
- `PRExists`: from `RKExists` (`emit_pr_exists.py`); `theta_bounds`, `pr_exists_core`.
- `PRAcentric`: headlines `pr_omega1_unique`, `pr_omega1_exists`. Audit `Work/Chemistry/PRAcentricAudit.lean`.

## Peng–Robinson with the revised (1978) κ at ω = 1, `Checked/Chemistry/PR78{Reduced,Core,Exists,Acentric}.lean` (run 2026-11-05T1828Z)
- Same route as the 1228Z PR modules, regenerated for κ(1) = 1716915/10⁶ by `runs/2026-11-05T1828Z/scripts/` (gen_pr78.py, emit_pr78*.py); promoted by `promote_pr78.py`.
- `PR78Acentric`: headlines `pr78_omega1_unique`, `pr78_omega1_exists`. Audit `Work/Chemistry/PR78AcentricAudit.lean`. Work-only sibling `Work/Chemistry/PRCantera{Reduced,Core,Exists,Acentric}.lean` (Cantera coded κ; candidate C31).

## Soave–Redlich–Kwong with Soave's κ at ω = 1, `Checked/Chemistry/SRK{Reduced,Exists,Acentric}.lean` (run 2026-11-06T0028Z)
- `SRKReduced`: the RK isotherm and route (`RKReduced`) with certificates regenerated for θ = 0.7(3x − 9 − 9/x)/α, α = (1 + κ(1)(1 − √0.7))², κ(1) = 939/500 (`runs/2026-11-06T0028Z/scripts/gen_srk.py`, `emit_srk.py`); spinodal windows [7/5, 17/10], [19, 25]; `window_of_maxwell`; Soave-α core `srk_unique_core` (no sign of R or T_c assumed; `srk_core.lean.txt`).
- `SRKExists`: from `RKExists` (`emit_srk_exists.py`; windows [1.1, 1.4], [400, 1200]); `theta_bounds`, `srk_exists_core`.
- `SRKAcentric`: headlines `srk_omega1_unique`, `srk_omega1_exists`; promoted by `promote_srk.py`. Audit `Work/Chemistry/SRKAcentricAudit.lean`.
- Work-only sibling `Work/Chemistry/SRKGD{Reduced,Exists,Acentric}.lean` (Graboski–Daubert κ; 0.994), emitted by `variant.py variant_srkgd.json` from the SRK modules: any κ(1) whose spinodal windows and enclosures match SRK's is one config file.

## Second readings of source claims and the last baselined formulas, `Checked/Trust/` (run 2026-11-05T2028Z)
- `SecondReadingClaims{A,B,C}.lean`: blind readers' data (verbatim from `runs/2026-11-05T2028Z/second_reading_claims/`); `SecondReadingClaims.lean`: the 28 grandfathered CLAIMs and `dQFlat` with those data substituted (generated, `runs/2026-11-05T2028Z/scripts/gen_claim_readings.py`); `TranscriptionsClaims.lean`: 30 agreements.
- `SecondFormulation{D,E}.lean` (blind, briefs `runs/2026-11-05T2028Z/blind_formulation/brief{D,E}.md`); `Formulations{D,E}.lean`: `agree_{RoundsTo,coshBounce,eta20Of,eta30Of,Jfam,remA,correctR,margChiSq}`.
- `scripts/trust/claim_baseline.txt`, `formula_baseline.txt`: empty (headers only).

## Provenance of second versions, `scripts/trust/` (run 2026-11-05T2228Z)
- `check_provenance.py` (blocking): generated claim readings reproducible by `gen_claim_readings.py`; data-only substitution (token diff); no borrowed or aliased program constants in second versions; reader copy under `runs/` with a brief, committed first; `provenance_baseline.txt` (6, shrink-only).
- `StatementDeps.lean`: agreements of propositions without program theorems; CLAIMs with any inline arithmetic need a second reading.
- Part 3: blind round L, `runs/2026-11-05T2228Z/t5/RESULTS.md` (5/6 accepted before; 0/5 after, blind).

## Robertson at long horizons, `Work/Sim/{ChebBound,RobShear,RobLCerts*,RobLChain,RobExistsLong,RobLong,RobLongAudit}.lean` (run 2026-11-06T0828Z)
- `ChebBound`: `chebMono` (Clenshaw on ℚ lists), `scaleL`, `cheb_bound`, `cheb_range`, `bound_of_eq`, `range_of_eq` (kernel-checked list equalities via `decide +kernel`).
- `RobShear`: `Al`, `Be`, `Ga`, `Φ`, `CornerOK`, `Corners`, `shear_onesided`, `cellS`, `stepS`, `shear_switch`, `start_shear`, `shear_comp`, `exp_le_inv`.
- `RobLCerts{0..7}` (generated, 77 cells `stepL0`…`stepL76`), `RobLChain` (`chainL`, `finalL`), `RobExistsLong` (`exists_clamped_long`), `RobLong` (headlines `rob_state1e11`, `rob_printed_y3_low`, `rob_exists_1e11`), `RobLongBlind` + `RobLongAudit` (blind closure).

## Gelfand problem as a PDE, `Work/Math/{RadialLaplacian,GContFrom,GelfandODEBound,GelfandPDE,GelfandPDEBlind,GelfandPDEBlindClosed}.lean` (run 2026-11-06T1628Z)
- `RadialLaplacian`: `hasFDerivAt_norm` (x ≠ 0), `laplacian_radial` (Δ(f∘‖·‖)(x) = f'' + (finrank − 1)/‖x‖·f', any finite-dimensional real inner product space).
- `GContFrom`: `lipF'`, `normF'`, `contF'`, `exists_from` (Picard–Lindelöf for (w, s²φ) from any a > 0, clamps inactive by monotonicity).
- `GelfandODEBound`: `glue_at` (one-sided derivatives glued at any c), `ode_bound` (radial ODE on (0, 1) with f'(0) = 0, f(1) = 0 ⇒ λ ≤ 3.321992119 via `Checked.Math.Gelfand.gelfand_ball_critical`).
- `GelfandPDE`: headline `gelfand_pde_radial_bound`; `GelfandPDEBlindClosed`: `blind_closed`, `nonvacuous_zero`.
- `RadialC2`: `hasFDerivAt_zero_of_sq`, `IL`, `contDiffAt_zero_radial` (radial function C² at 0), `hasFDerivAt_radial_zero`, `laplacian_radial_zero` (Δ at 0 = n·L); `GProfile`: `profile_bounds` (centre bounds of any Gelfand solution); `GelfandPDEExists`: `contDiffOn_two_of_derivs`, headline `gelfand_pde_radial_exists`; `GelfandPDEExistsBlindClosed`: `blind_closed`, `bound_sharp`.

## Thomas–Fermi initial slope, `Work/Math/{TFCell,TFReduce,TFCerts*,TFChain,ThomasFermi,ThomasFermiBlind,ThomasFermiBlindClosed}.lean` (run 2026-11-06T1828Z)
- `TFCell`: `neg_left_of_deriv`, `nonneg_of_left`, `first_touch` (two functions positive at a, each with positive derivative wherever it vanishes while the other is ≥ 0, stay positive), `super_cell`, `sub_cell` (polynomial barriers for w' = tP/w, P' = 2w³), `hasDerivAt_evalQ_sub`, `continuous_evalQ_sub`, `cube_le`.
- `TFReduce` (from the headline's hypotheses): `phi_neg` (y' < 0 on [0, ∞)), `cont_W`, `cont_P`, `deriv_W`, `deriv_P` (t = √x, w = √y), `W_pos`, `W_zero`, `P_zero`, `zero_event` (small w with steep negative P forces a zero), `rpow_three_halves`.
- `TFCerts*`, `TFChain` (generated by `runs/2026-11-06T1828Z/scripts/emit_tf.py`): `sup_chain` (slope < −1.58807103 ⇒ w(27/4) < 13/625, P(27/4) < −771·10⁻⁷), `sup_event`, `sub_chain` (slope > −1.58807102 ⇒ P(15/2) > 0).
- `ThomasFermi`: headline `tf_initial_slope`; `ThomasFermiBlindClosed`: `deriv_near`, `blind_closed`.
- `TFExBase` (clamped field `F`, `g` = v^{3/2} extended by 0), `TFExFlow` (`lipschitz_F`, `norm_F_le`, `exists_flow`, `consistent`, `zero_backward`), `TFExEvents` (`phi_mono`, `excl`, `low_event`, `high_event`), `TFExConvert.convert` (t = √x back to x), `TFExAssemble.main` (shooting: supremum slope, positivity, decay), `ThomasFermiExists.tf_exists` (run 2026-11-06T2028Z; Work, and Checked copies on promotion).
- Part 3, closed-vocabulary paraphrases (run 2026-11-06T2228Z): `scripts/trust/check_claim_vocab.py` (V1 words ⊆ generated claim minus author names ∪ function words ∪ `scripts/trust/prose_vocab.txt`; V2 vocabulary without strength words; V3 baseline `claim_vocab_baseline.txt`; V4 vocabulary growth disclosed; V5 junk-value conclusions; V6 numerals), `scripts/trust/check_status_lines.py` (status lines name Checked headlines), goal guard LOCK rule. Blind rounds P, Q: `runs/2026-11-06T2228Z/t5/`.

## Gelfand problem as a PDE in Checked, `Checked/Math/{RadialLaplacian,GContFrom,GelfandODEBound,GelfandPDE,RadialC2,GProfile,GelfandPDEExists}.lean` (run 2026-11-07T0028Z)
- Copies of the Work modules of run 2026-11-06T1628Z (`runs/2026-11-07T0028Z/scripts/promote_gpde.py`): `RadialLaplacian.laplacian_radial`, `GContFrom.exists_from`, `GelfandODEBound.ode_bound`, `RadialC2.contDiffAt_zero_radial`, `GProfile.profile_bounds`; headlines `gelfand_pde_radial_bound`, `gelfand_pde_radial_exists`. Reader constants `Checked/Trust/SecondReadingGelfandPDE.lean` (gelfandPdeSpace, gelfandPdeBall, gelfandPdeClosedBall, gelfandPdeRegular, gelfandPdeContinuous, gelfandPdeLamRange).
- Part 3: `check_claim_vocab.py` V7 (quantifier kind order and binder scope), V8 (strength words in headline names).

## Townes soliton shooting bracket, `Work/Townes/{TStart,TCell,TCertsA*,TCertsB*,TChainA,TChainB,TownesShooting,TownesBlind,TownesBlindClosed}.lean` (run 2026-11-07T0228Z)
- `TStart`: `g_sub_le` (|(a − a³) − (b − b³)| ≤ (1 + 3(M + η)²)|a − b|), `core`, `start` (every solution with θ(0) = c₀ stays within r²/4·(Lη + R) of a polynomial reference whose residual (rq)' − r(p − p³) is ≤ rR, closed by continuous induction while r₀²L/4 < 1).
- `TCell`: field `tF`, `lip_slab` (K ≥ 1/t₀ + 1 + 3TH²), `cell` (one Grönwall step via `Work.Math.LECell.tube_cell_t`, defect (t₀+σ)p_φ' + p_φ − (t₀+σ)(p_θ − p_θ³) without division), `lower_of`, `upper_of`.
- `TCertsA*`/`TChainA` (θ(0) = 2.2062008646, θ > 0 invariant, φ(68/5) > 0) and `TCertsB*`/`TChainB` (θ(0) = 2.2062008647, φ < 0 invariant, θ(68/5) < 0), generated by `runs/2026-11-07T0228Z/scripts/emit_townes.py` from `gen_townes.py`: `startI`, `step0`–`step122`, `chain`.
- `TownesShooting`: headlines `townes_under`, `townes_over`; `TownesBlindClosed`: `left_end`, `right_end` (one-sided end derivatives from a continuous derivative), `hyps`, `blind_under`, `blind_over`.

## The judge's tooling, `scripts/ci_changes.py`, `scripts/nanoda_shard.sh`, `scripts/nanoda/ShardMain.lean` (run 2026-11-07T0428Z)
- `ci_changes.py`: base of every base-diff check = newest ancestor with a fully green run (Actions API, fail-closed); `lock_only`; `checked_hash` (memo key of the nanoda shards). `--selftest` runs in CI.
- `ShardMain.lean`: lean4export driver (built inside the pinned v4.35.0 clone) exporting shard i of k of the default constant list by module hash; `nanoda_shard.sh` = `nanoda_checked.sh` with that export. Partition tested on `Checked.Math.TFCell`, k = 2.

## Townes ground state existence, `Work/Townes/{TExLeft,TExFlow,TExLimit,TExAssemble,TownesExists,TownesExistsBlind,TownesExistsBlindClosed}.lean` (run 2026-11-07T0628Z)
- `TExLeft`: clamp `cl` to [−3, 3], `g y = cl y − cl y³`, kernel `Real.negMulLog`; `Tmap c` on `BoundedContinuousFunction (Icc 0 (1/5)) ℝ`, `contracting` (13/25), `θL`, `φL`, `A`, `B`, `J_subst`, `deriv_θL`, `deriv_φL`, `θL_lip`, `φL_lip`; `left` (the singular start for every c ∈ [2.2, 2.21], Lipschitz in c with K = 6).
- `TExFlow`: field `F t p = (cl 5 φ, −cl 5 φ / max t (1/5) + h(cl 3 θ))`, `lipF`, `normF`, `exists_flow` (Picard–Lindelöf from t = 1/5, Lipschitz in the initial state), `consistent`, `equilibrium_backward`, `F_zero`, `F_one`, `F_eq`; clamped energy `Ψ`, `W`, `start_energy`, `bounds` (clamps inactive from |θ| ≤ 5/2, |φ| ≤ 3).
- `TExLimit`: `right_lt`, `right_gt`, `left_gt` (local sign from a derivative), `pos_neg` (no event ⇒ θ > 0, φ < 0 on (0, ∞)), `limit` (… and θ → 0).
- `TExAssemble`: `glue` (one-sided derivatives at 1/5), `pos_near` (a positive event on a compact window persists under uniform Lipschitz dependence), `flow`, `core` (the existence theorem from the two shooting statements as hypotheses).
- `TownesExists`: headline `townes_exists` = `core townes_under townes_over`. `TownesExistsBlindClosed`: `of_program` (the frozen conclusion ⇒ the blind `IsRadialProfile` via the even extension), `closed`.
- `TownesSolutions`: `ivp_exists` (for every c ∈ [2.2, 2.21] and S > 1/5 a pair θ, φ satisfying every hypothesis of `townes_under`/`townes_over` with θ(0) = c: the non-vacuity witness for their promotion).
- `Work/Sim/QPoly.lean` (run 2026-11-07T0828Z): `qadd`, `qsmul`, `qsub`, `qmul`, `qderiv`, `qeval`, `qabs`; `evalQ_qadd`, `evalQ_qsmul`, `evalQ_qsub`, `evalQ_qmul`, `dEvalQ_eq`, `qeval_cast`, `abs_le_qabs`, `lower_q`, `upper_q`, `evalQ_zero_head`.
- `Work/Townes/TCellQ.lean`: `Cell`, `defect2`, `CellProp`/`cellOK`, `cellOK_basic`, `defect2_eval`, `cell_q`, `linkOK`, `posOK`, `negOK`, `chainTo`, `endOK`, `chainOK`, `segOK`, `chainTo_head`, `cell_facts`, `abs_link`, `chain_gen`, `chain_q`, `seg_q`; `Start`, `startRes`, `startC`, `StartProp`, `shootOK`, `evalQ_cons_zero_head`, `start_q`, `shoot_q`; `icc_glue`, `ioc_glue`. `TQDataA`/`TQDataB`: `start`, cells `c0`–`c122`, `start_ok`, `seg0_ok`–`seg4_ok`, `chain`.
- `Work/Townes/TownesPromotionAudit.lean`: `blind_under`, `blind_over`, `blind_exists` (from the Checked headlines; branch).

## Kernel-evaluated chains in Checked, `Checked/Math/{TFCellQ,TFQData,LECellQ,LEQData,LELast,GCellQ,GQData}.lean` (run 2026-11-07T1028Z)
- `TFCellQ`: `BCell` (t0, h, qw, qp), `d1`, `d2` (computed defects of the two barrier inequalities), `lo`, `hi`, `SupProp`, `SubProp`, `d1_eval`, `d2_eval`, `lo_le`, `le_hi`, `TFSol` (the hypotheses on (w, P) as one structure), `sup_q`, `sub_q`, `supLink`, `subLink`, `supChain`, `subChain`, `sup_chain_q`, `sub_chain_q`, `sup_seg_q`, `sub_seg_q`, `supEnd`, `subEnd`, `sup_end_q`, `sub_end_q`. `TFQData`: cells `u0–u53`, `l0–l59`, `useg0–5_ok`, `lseg0–5_ok`. `TFChain`: `sup_chain`, `sup_event`, `sub_chain` (statements as before).
- `LECellQ`: the Townes `TCellQ` chain layer for `LECell.cell` (`Cell`, `defect2`, `CellProp`, `cell_q`, `cell_facts`, `linkOK`, `chainTo`, `chain_gen`, `chain_q`, `seg_q`, `icc_glue`, `ioc_glue`). `LEQData`: `c0–c89`, `seg0–5_ok`, `c0_t0 …`, `c89_t0 …`. `LELast`: `step89`, `lastFacts` (verbatim). `LEChain.chain` (statement as before).
- `GCellQ`: `Cell` (with EH, PH), `defect1`, `defect2`, `invA`, `invB`, `CellProp`, `InvProp`, `Inv`, `cellOK`, `cell_q`, `cell_facts`, `linkOK`, `chainTo`, `endOK`, `chain_gen`, `seg_q`, `end_q`, `icc_glue`, `ioc_glue`. `GQData`: `c0–c91`, `seg0–6_ok`, `last_ok`. `GChain.chain` (statement as before).
- Converters `runs/2026-11-07T1028Z/scripts/conv_{tf,le,g}.py`, installer `install_tf.py`; old modules in `_archive/Checked/Math/`.

## Blasius boundary layer, `Work/Blasius/` (run 2026-11-07T1228Z)
- `Blasius.lean`: `blasius_wall_shear` (frozen 4db71de). `BlasiusExists.lean`: `blasius_exists` (frozen 4db71de). `BlasiusBlind.lean` (verbatim blind file), `BlasiusBlindClosed.lean`: `wall_shear_bounds`; `BlasiusExistsBlindClosed.lean`: `exists_blasius_solution`.
- `BTail.lean`: `IsSol`, `at_pos`, `contOn`, `lip_lin`, `bound_on`, `zero_back`, `zero_fwd`, `q_pos`, `q_neg`, `shear_pos`, `scale`, `tail`.
- `BCell.lean`: `blF`, `slab`, `lip_slab`, `cell` (3-D `tube_cell_t` step). `BCellQ.lean`: `Cell`, `defect3`, `CellProp`, `cellOK`, `cell_q`, `Sol`, `InBox`, `AtEnd`, `linkOK`, `chainTo`, `link_box`, `chain_gen`, `seg_q`, `endOK`, `end_q`, `chainTo_head`, `seg_q0`, `end_q0`. `BQData.lean` (generated): `c0–c287`, `seg0–47_ok`, `FG`, `FP`, `FQ`, `R`, `chain`.
- `BExBase.lean`: `cl`, `vF`, `cl_of_abs_le`. `BExFlow.lean`: `exists_flow` (Picard–Lindelöf on [0, n], glued). `BExBounds.lean`: `inactive` (clamps inactive, true system, monotone limit).
- Generator `runs/2026-11-07T1228Z/scripts/gen_blasius.py`, emitter `emit_blasius.py`, float study `blasius_float.py`.
- Promoted run 2026-11-07T1428Z: the same modules under `Checked/Blasius/` (namespace `Checked.Blasius…`), headlines `Checked.Blasius.blasius_wall_shear`, `Checked.Blasius.blasius_exists`; reading `Checked/Trust/SecondReadingBlasius.lean` (`blasiusRhs`, `blasiusHalfLineTyped`, `blasiusHalfLine`, `blasiusWall`, `blasiusEdge`, `blasiusShear`); NV witness in `Checked/Trust/Witnesses.lean`; promotion script `runs/2026-11-07T1428Z/scripts/promote_blasius.py`.

## Trust checks: controls (run 2026-11-07T1428Z)
- `scripts/trust/controls/prose_rule_controls.py`: `section`, `run_vocab`, `CASES` (V1, V6–V11 positive and clean controls), S2 controls; called first by `check_claim_vocab.main` and `check_status_lines.main`.
- `check_claim_vocab.py`: `unpinned_names` (V9), `bound_numerals`/`BIND`/`NUMWORD` (V10), `quoted_spans` (V11), `name_strength` (V8, heading excluded). `check_status_lines.py`: `NARROW`, `s2_words` (S2).

## Defect identities by kernel evaluation, `Checked/Sim/{QResid,QResidRob}.lean` (run 2026-11-07T1628Z)
- `QResid`: `allZero`, `evalQ_of_allZero`, `evalQ_eq_of_allZero`, `qscale`, `evalQ_qscale`; oscillator cells `dufA`, `dufB`, `duf_a`, `duf_b`; enzyme-kinetics cells `mmA`, `mmB`, `mm_a`, `mm_b`, `mm_sum`. `QResidRob`: `robA`, `robB`, `evalQ_robA`, `evalQ_robB`, `rob_a`, `rob_b`, `rob_a_s`, `rob_b_s` (rescaled variable u/R).
- Used by `Checked/Sim/{DuffingCerts,MMCerts,RobCerts0–4,RobLCerts0–7}.lean` (converter `runs/2026-11-07T1628Z/scripts/conv_ring.py`; statements unchanged).

## Weighted one-sided cells, `Work/Sim/OneSided3.lean`, `Work/Blasius/{BCellW,BWData}.lean` → `Checked/…` (run 2026-11-07T1628Z)
- `OneSided3`: `onesided3_cell` (three-component logarithmic-norm cell step in the norm w1·e1² + w2·e2² + e3²), `quad3_nonneg` (Sylvester/LDL for a symmetric 3×3 form), `wnorm_add` (weighted triangle inequality).
- `BCellW`: `Cell` (t0, h, δ, ε, B, μ, w1, w2, r1, pg, pp, pq), `defect3`, `det3`, `psdOK`, `mlo`, `qlo`, `qhi`, `CellProp`, `cellOK`, `cellOK_basic`, `defect3_eval`, `Sol`, `Sol.mono`, `V`, `InBox`, `AtEnd`, `exp_le_inv'`, `comp_le`, `os_blasius` (one-sided bound of the Blasius field from two Sylvester checks), `quad_of_psd`, `cell_w`, `Vq`, `linkOK`, `chainTo`, `link_box`, `chain_gen`, `seg_q`, `endOK`, `abs_link`, `end_q`, `chainTo_head`, `seg_q0`, `end_q0`.
- `BWData`: `c0–c35`, `seg0–5_ok`, `FG`, `FP`, `FQ`, `R` (same values as the archived `BQData`), `chain` (same statement). Generator `runs/2026-11-07T1628Z/scripts/gen_blasius_w.py` (args `9 4 24 19 1 10`), emitter `emit_blasius_w.py`, promotion `promote_bw.py`, float study `bl_study.py`; old `Checked/Blasius/BQData.lean` in `_archive/Checked/Blasius/`.

## Hiemenz stagnation-point flow (Falkner–Skan β = 1), `Work/Hiemenz/` (run 2026-11-07T2028Z)
- `Hiemenz.lean`: `hiemenz_under`, `hiemenz_over`, `hiemenz_exists` (frozen 41967e1). `HiemenzBlind.lean` (verbatim blind file), `HiemenzBlindClosed.lean`: `under_closed`, `over_closed`, `exists_closed`.
- Promoted (run 2026-11-07T2228Z, 5556e24) to `Checked/Hiemenz/` (same eleven modules, `runs/2026-11-07T2228Z/scripts/promote_hiemenz.py`) plus `HIVP.lean` (`box_spec`, `HUDataC.boxC`, `HODataC.boxC`, `ivp_lo`, `ivp_hi`: IVP solutions on [0, 15/2] for the NV witnesses); literal reading `Checked/Trust/SecondReadingHiemenz.lean`.
- `HCellW.lean`: weighted one-sided cells for (p, q, −g q − 1 + p²): `Cell` (… r1, r2 …), `defect3`, `psdOK` (μ, w1, w2, m, P3, s), `plo`, `phi`, `CellProp` (four Sylvester corners), `qf`, `os_hiemenz`, `quad_of_psd`, `cell_all` (whole-cell enclosure), `cell_w`, `sideU`/`sideO` + `_spec` (p < 1 / q > 0 on a cell), `chainS` (chain with a per-cell side condition), `chainS_gen`, `segS_q0`, `endU`, `endO`, `endS_q0`, `endSO_q0`. `HUData`, `HOData`: 60 cells each, `chain`.
- Existence: `HExBase.lean` (`cl`, `vH` clamped field, `Under`, `Over`, `not_under_and_over`); `HExFlow.lean` (`exists_sol`, `flow`, `flow_zero`, `flow_deriv`, `unique_left`, `unique_right`, `flow_cont`); `HCellWC.lean` (HCellW for the clamped field `SolC`, six box conditions per cell, `onesided3_cell_t`); `HUDataC`, `HODataC` (`chainC`: `Under`/`Over` of every clamped trajectory from the two start values); `HExLimit.lean` (`no_event`); `HExAssemble.lean` (`under_open`, `over_open`, `under_lo`, `over_hi`, `exists_bvp`).
- Generators `runs/2026-11-07T2028Z/scripts/gen_hiemenz_w.py` (args `A 15/2 8 12 20 1/2 2 under|over`), `gen_hiemenz_wc.py`, emitters `emit_hiemenz_w.py`, `emit_hiemenz_wc.py`, float study `hz_fast.py`.

## Certified-number selectors, `scripts/trust/StatementDeps.lean` + `scripts/trust/check_numbers.py` (run 2026-11-08T0028Z)
- StatementDeps: `letBinds`, `roundsSel` (selector of `x` in `RoundsTo x d k`: `@Def`, numeral arguments by binder, `let` arguments), `posRoundsToSels`, `posRoundsToXs` (pretty-printed quantity); `ratLits` reads `let` values. `.lake/records_numbers.tsv` columns: record, value, selector, quantity.
- check_numbers: `parse_sel_tsv`, `parse_sel_tag`, `check_text` (S1–S4, P1–P2), `generated_table` / `--write`, `selftest` (11 controls), shrink-only `scripts/trust/records_selector_baseline.txt`.

## Lane–Emden of any integer index; index 2, `Checked/Math/LEN*.lean`, `Checked/Math/LE2*.lean` (run 2026-11-08T0228Z)
- Generic in n: `LENStart.pow_sub_le_of`, `LENStart.start n`; `LENCell.leF n`, `pow_sub_le_slab`, `lip_slab n`, `cell n`; `LENCellQ.qpow`, `evalQ_qpow`, `defect2 n`, `CellProp n`, `cellOK`, `chainTo`, `segOK n`, `cell_q`, `chain_gen`, `seg_q n`.
- Index 2: `LE2Start.startI`, `LE2QData` (cells, `seg0_ok`–`seg4_ok`), `LE2Last.stepL`, `lastFacts`, `LE2Chain.chain`, `LaneEmden2.core`, headline `laneEmden2_constants`; existence `LE2ExistsLeft` (fixed point, clamped square), `LE2ExistsStart`, `LE2ExistsCell` (clamped field `Fc`, `cellC`, `boxOK`, `chainC`), `LE2ExistsData`, `LE2Exists.exists_solution`.
- Generators: `runs/2026-11-08T0228Z/scripts/gen_len.py <n>` (window table `WIN`), `emit_len.py <n> <T_num> <T_den> <ω_lo> <ω_hi>`, `gen_exists.py`, `promote_le2.py`. Audit: `Work/Math/LaneEmden2BlindClosed.lean`; reader `Checked/Trust/SecondReadingLE2.lean`.

## Homann axisymmetric stagnation-point flow, `Work/Homann/`, `Checked/Homann/` (run 2026-11-08T0428Z)
- Cells: `HmCellW` (`defect3` with 2·pg·pq, `os_homann`, `CellProp` with `psdOK` at 2·mlo and the doubled q-corners, `cell_all`, `sideU_spec`/`sideO_spec`, `chainS`, `segS_q0`, `endS_q0`, `endSO_q0`); data `HmUData.chain`, `HmOData.chain` (96 cells, 12 segments each).
- Existence: `HmExBase` (clamped field `vH`, `Under`, `Over`), `HmExFlow` (`lip` with 2T + 12, `norm_le` 4T + 13, `flow`, `flow_cont`), `HmExLimit.no_event`, `HmCellWC` + `HmUDataC.chainC`/`HmODataC.chainC`, `HmExAssemble.exists_bvp`; headlines `Homann.homann_under`, `homann_over`, `homann_exists`; NV helper `HmIVP` (`boxC`, `solves`, `ivp_lo`, `ivp_hi`).
- Generators: `runs/2026-11-08T0428Z/scripts/gen_homann_w.py`, `gen_homann_wc.py`, `emit_homann_w.py`, `emit_homann_wc.py`, `port_homann.py`, `promote_homann.py`, `emit_hmivp.py`. Audit: `Work/Homann/HomannBlindClosed.lean`; reader `Checked/Trust/SecondReadingHomann.lean`.

## Roles of certified numbers, `scripts/trust/check_numbers.py` + `Checked/Records/Findings.lean` (run 2026-11-08T0628Z)
- check_numbers: `load_kinds`, `_tokens`/`_parse`/`_outer` (outermost program definitions of a pretty-printed quantity), `role_of` (printed / derived / free / difference(A−B)), `head_of` and `SYMBOLS` (R4; guarded by the frozen phrases of `decel`, `cosmoCoeff`), rules R0–R4 in `check_text`, role selector items (`(printed)`, `(derived)`, `(difference)`) in S1/S2, role column of the generated table; `selftest` 22 controls. `--base` compares certified pairs without role items.
- Records: `Checked.Records.printedAvilesL0`, `printedCLSL0` (PRINTED); agreements `Checked/Trust/TranscriptionsRecords.lean` (`agree_printedAvilesL0`, `agree_printedCLSL0`, with the blind readings of run 2026-11-05T2028Z). `F9_values` through `FRCosmo.P0/Q0/printedR/correctR`, `FREta.qL/jL/sL/lL`.
- check_literals (a1): a negative RoundsTo value `(-d)` is a target. Migration script `runs/2026-11-08T0628Z/scripts_add_roles.py`; replay `runs/2026-11-08T0628Z/replay/make_defects.py`.
- Run 2026-11-12T1028Z: `Checked/Records/FalknerSkan.lean` (`F12_separation`, `F13_wall_shear`, `F14_reversed_wall_shear`): a record over an ODE solution is a corollary of the window headline with the hypotheses copied verbatim (same literal readings, same NV witness, same necessity profiles: `Checked/Trust/NecessityN.lean` reuses NecessityE's three for F12); an existence record carries the conditions in its conclusion (no hypotheses). Value role `free` (`q 0`, `β` are bound variables).

## Falkner–Skan table rows by similarity scaling, `Work/FalknerSkan/`, `Checked/FalknerSkan/` (run 2026-11-08T0828Z)
- `FSScale.scale` (for c > 0: (f, p, q) solving f' = p, p' = q, q' = −a f q − b(1 − p²) within Ici 0 ↦ (c f(·/c), p(·/c), q(·/c)/c) solving it with a/c², b/c²), `FSScale.scale_lim`, rational √2 bounds `sqrt2_lt`, `lt_sqrt2`, `sqrt2_le'`, `le_sqrt2'`.
- Headlines `FalknerSkan.fs_half_exists` (from `Checked.Homann.homann_exists`, c = √2), `fs_zero_wall_shear` (from `Checked.Blasius.blasius_wall_shear`, c = √2). NV witness of `fs_zero_wall_shear`: `blasius_exists` rescaled with c = √(1/2).
- Bounded class (run 2026-11-08T1628Z): `HalfBounded.fs_half_bounded_window`, `fs_half_bounded_equal`, `fs_half_exists_bounded` from `Bounded.homann_*` by `FSScale.scale` (c = 1/√2; existence c = √2); audit `Work/FalknerSkan/HBBlindClosed.lean`, referee `runs/2026-11-08T1628Z/referee_fshalf.md`; script `runs/2026-11-08T1628Z/scripts/promote_hb.py`.
- Scripts: `runs/2026-11-08T0828Z/scripts/promote_fs.py`. Audit: `Work/FalknerSkan/FSBlindClosed.lean`; reader `Checked/Trust/SecondReadingFalknerSkan.lean`; referee `runs/2026-11-08T0828Z/referee_fs.md`.

## Monotone solutions of stagnation-point flows (Crocco comparison), `Work/FalknerSkan/`, `Checked/FalknerSkan/`, `Checked/{Hiemenz,Homann}/*ExMono.lean` (run 2026-11-08T1028Z)
- `CroccoMap.crocco` (q > 0 on [0, E): inverse ψ of p, z = q ∘ ψ, F = f ∘ ψ with dF/dt = t/z, dz/dt = −kF − (1 − t²)/z inside (0, p E)); `CroccoCompare.compare` (k ≥ 0, range ≤ 1: z₂ − z₁ ≥ z₂(0) − z₁(0)); `CroccoWindow.smono_Icc`, `smono_Ici`, `p_lt_one`, `exists_q_lt`, `le_of_over`, `ge_of_under` (generic in k ≥ 0).
- Headlines `MonotoneWindow.hiemenz_monotone_window`, `homann_monotone_window` (f'' > 0 ⇒ wall shear in the window; against `HIVP.ivp_lo/hi`, `HmIVP.ivp_lo/hi` and the shooting theorems), `MonotoneExists.hiemenz_exists_monotone`, `homann_exists_monotone` (from `HExMono.exists_bvp_pos` / `HmExMono.exists_bvp_pos`: the shooting construction with the positivity `no_event` proves), `hiemenz_monotone_same_wall_shear`, `homann_monotone_same_wall_shear` (`MonotoneExists.not_lt_wall` both ways). NV witnesses from the monotone solution.
- Scripts: `runs/2026-11-08T1028Z/scripts/mk_mono.py`, `promote_mw.py`; rejected route `gen_ball.py`, `probe.py`. Audit: `Work/FalknerSkan/MWBlindClosed.lean`, `MEBlindClosed.lean`; referee `runs/2026-11-08T1028Z/referee_mw.md`.

## Bounded class of stagnation-point flows (−1 ≤ f' ≤ 1), `Work/FalknerSkan/Bounded*.lean`, `Checked/FalknerSkan/Bounded*.lean` (run 2026-11-08T1228Z)
- `BoundedTools.stays_nonpos` (fencing with barrier 0 when q' < 0 at zeros of q), `le_start`, `pos_of_abs_lt_one` (any real k: |p| < 1, p → 1 ⇒ q > 0), `fsV` / `fsV_lip` (the field (f, p, q) ↦ (p, q, −kfq − 1 + p²), locally Lipschitz), `uniq_right` / `uniq_left` (forward / backward uniqueness, Lipschitz on the compact union of two trajectories), `triple`, `triple_cont`, `eq_of_start`, `start_of_touch` (a touch of ±1 forces p(0) = ±1 via the straight-line solutions), `abs_lt_of_abs_le`, `pos_of_abs_le`, `bounded_of_pos`.
- Headlines `Bounded.hiemenz_bounded_window`, `homann_bounded_window`, `hiemenz_bounded_equal`, `homann_bounded_equal`, `hiemenz_exists_bounded`, `homann_exists_bounded`. NV witnesses from the existence theorems. Literal reading `Checked/Trust/SecondReadingBound.lean`.
- Scripts: `runs/2026-11-08T1228Z/scripts/mk_frozen.py`, `promote_bd.py`. Audit: `Work/FalknerSkan/BBlindClosed.lean` (`toSys`, `ofSys`: C³ iterated `derivWithin` ⇄ first-order system); referee `runs/2026-11-08T1228Z/referee_bounded.md`. Next: β = 1/2 row by scaling (`runs/2026-11-08T1228Z/lean/FSHalfBounded.lean`).

## Phrase fidelity of generated claims, `scripts/trust/Claims.lean`, `scripts/trust/check_claims.py` (run 2026-11-08T1828Z)
- Claims.lean: PINNED definitions listed with phrase and Lean body; Prop phrases substituted with slot bindings (`k₃ := 10000`); `.lake/phrases.jsonl` carries `spec_text` (docstrings and field names of the `Checked.Fidelity` constants the pin theorem uses, two levels).
- check_claims.py: P1 (no formula characters), U1, U2 (first glossary term own), P2 (spec quotation; baseline `scripts/trust/phrase_vocab_baseline.txt`, shrink-only via `--base`), controls in `_controls()`.
- Judge tools: `runs/2026-11-08T1828Z/t5/scripts/judge_phrases.py`, `variants_X.py`; red teams `runs/2026-11-08T1828Z/t5/redteamX`, `redteamY`.

## Falkner–Skan table rows β = 1/K, `Work/FSFifth/`, `Checked/FSFifth/`, `Work/FSTenth/`, `{Work,Checked}/FalknerSkan/{Fifth,Tenth}Bounded.lean` (run 2026-11-08T2028Z)
- Coefficient-K stack (ported from Homann, K = 2): `F5CellW`/`F5CellWC` (`defect3` with `qsmul K c.pg`, `os_kK`, psd corners at K·mlo, K·qlo, K·qhi), data `F5{U,O}Data{,C}` (128 cells per side, 16 segments), `F5ExFlow` (`lip` KT + 4K + 4, `norm_le` 2KT + 4K + 5), `F5ExLimit`, `F5ExAssemble.exists_bvp`, `F5ExMono.exists_bvp_pos`, `F5IVP.ivp_lo/ivp_hi`, `FSFifth.k5_under/k5_over/k5_exists`, `F5Bounded.k5_monotone_window/k5_exists_monotone/k5_bounded_window/k5_bounded_equal/k5_exists_bounded`; same with F10/k10 for K = 10 (96 cells, horizon 3).
- Falkner–Skan statements by scaling (`FSScale.scale`, c = 1/√K): `FifthBounded.to_k5`, `sqrt5_lt`, `lt_sqrt5`, headlines `fs_fifth_bounded_window`, `fs_fifth_bounded_equal`, `fs_fifth_exists_bounded`; `TenthBounded.fs_tenth_*` (Work).
- Generators: `runs/2026-11-08T2028Z/scripts/gen_k_w.py`, `gen_k_wc.py` (FS_K = K), `port_k.py` (K = 5), `port_row.py` (any integer K), `make_row.py` (freeze / prove a whole row), `fix_ivp.py`, `promote_fsf.py`. Audits: `Work/FalknerSkan/FBBlindClosed.lean`, `FTBlindClosed.lean`; readers `Checked/Trust/SecondReadingFSFifth.lean`, `runs/2026-11-08T2028Z/fst_reader/`.

## Falkner–Skan with no bound on f', `{Work,Checked}/FalknerSkan/{UnrestrictedCore,Unrestricted}.lean` → `Checked/FalknerSkan/{LimitCore,Limit}.lean` (run 2026-11-09T0028Z)
- Calculus on [0, ∞) from `HasDerivWithinAt (Ici 0)`: `cont_of`, `at_of`, `smono`/`santi`/`mono`/`anti` (interior derivative signs), `right_nonneg`/`right_nonpos`/`left_neg` (one-sided slopes), `le_of_right`/`ge_of_right`, `weight` (W > 0, W' = a f W via exp of an FTC antiderivative of f ∘ max · 0).
- System lemmas: `le_one` (p ≤ 1), `rder`, `phider`, `wrder`, `omder` (identities L1), `q_eventually_pos` (L4), `last_zero` (L5), `descent_core`, `descent` (L6), `ascent` (L7), `omega` (L8), `q_pos_of_touch`, `touch_one`/`touch` (L3, backward uniqueness), `q_pos`, `in_class`.
- Headlines: `{hiemenz,homann,fs_half,fs_fifth}_limit_{window,equal}` from the `*_bounded_*` theorems; helper `fs_monotone_of_limit` (β-form, scaling by `FSScale.scale` with c = √β). Audit `Work/FalknerSkan/UBlindClosed.lean`; referee `runs/2026-11-09T0028Z/referee_unrestricted.md`; script `runs/2026-11-09T0028Z/scripts/promote_unres.py`.

## Falkner–Skan β = 1/10 in Checked and the general-β headline, `Checked/FSTenth/`, `Checked/FalknerSkan/{TenthBounded,LimitTenth}.lean` (run 2026-11-09T0428Z)
- `Checked/FSTenth/` (14 modules) and `TenthBounded.lean` copied from Work by `runs/2026-11-09T0428Z/scripts/promote_fst.py` (pattern `promote_fsf.py`; number-free module docs). `LimitTenth.lean`: `fs_tenth_limit_{window,equal}` = `fs_tenth_bounded_*` with the class from `Limit.fs_monotone_of_limit` + `BoundedTools.bounded_of_pos`. `fs_monotone_of_limit` registered (reader `Checked.Trust.SecondReading.fsBetaRhs`). Audit `Work/FalknerSkan/FTLBlindClosed.lean`. Research for β < 0: `runs/2026-11-09T0428Z/research/fs_negative_beta.md`.

## Falkner–Skan with adverse pressure gradient (β < 0), `Work/FalknerSkan/Neg*.lean`, `Work/FSNeg/` (run 2026-11-09T0828Z)
- Uniqueness for every β < 0 in the class f'' > 0 + super-exponential approach: scaling `NegCore` → Crocco map adverse sign `NegCrocco` → no-crossing `NegNoCross` (replaces the cooperative `CroccoCompare`) → `NegUPrime` (max wall shear) → `NegDecay`.
- β = −1/10 existence and non-uniqueness: `NBase` (clamped field, Over/Slow) → `NCellWC` + chains `NSlowHalf`, `NSlow34`, `NOver11` (generator `runs/2026-11-09T0828Z/scripts/gen_neg_wc.py`) → `NFlow`, `NSlowInv`, `NLimit`, `NRiccati`, `NLemma1`, `NUnclamp` → `NAssemble` (core theorems over `ChainTo`) → `NegTenth`.
- Promoted (run 2026-11-09T1028Z): `Checked/FSNeg/`, `Checked/FalknerSkan/Neg*.lean`; headline `NegOutside.fs_neg_tenth_outside_decay` (two solutions outside the decay class, from `NegTenth.fs_neg_tenth_not_unique`); readings `SecondReadingFSNeg`, `SecondReadingFSWall`; necessity witnesses for the decay hypotheses.
- Next: ten-decimal window; reversed-flow branch (Lemma D).

## Hypothesis necessity (trust track T2b), `Checked/Trust/NonVacuity.lean`, `Checked/Trust/Necessity.lean` (run 2026-11-09T0628Z)
- Obligations `necessity% thm i`, `dropped% thm i` (numbering as CLAIMS.md); classification in `scripts/trust/StatementDeps.lean` → TRUST_MAP.md "Hypothesis necessity" (report-only).
- Witnesses generated by `runs/2026-11-09T0628Z/scripts/{gen_nc.py,gen_y.py,emit_nc.sh}`; generic lemmas `expProfile`, `linF_deriv`, `linQ_deriv`, `linProfile`. 155 needed + 17 redundant of 794.
- Run 2026-11-11T0028Z: `Checked/Trust/NecessityB.lean` (run 2228Z's scratch batch repaired and completed, plus four families: junk critical points of the cubic isotherm `crit_of_unbounded`/`crit_at_b`/`crit_at_root`; de Sitter against the ΛCDM/CPL coefficient laws and records; the lookback expansions with the scale factor `flatStart` = 1 + t²; `ne_a0_of_hubble` (24 redundancies) and `not_littleO_core` (Hubble rate needed in 7 series)). 253 needed + 51 redundant of 843; 22/150 headlines fully classified.
- Ratchet (blocking): `scripts/trust/check_necessity.py` N1–N3 + planted controls; baseline `scripts/trust/necessity_open_baseline.txt` (exactly the open hypotheses).
- Next: the remaining series/curvature families (`Ω₀`-conditions of the `_fails` headlines, `ContDiffAt` redundancy by bootstrap), boundary-value families (`f 0 = 0`, far-field limits) via the certified IVP solutions.
- Runs 2026-11-11T1428Z, 1628Z (item 3e): per-part obligations `necessity% thm i j` / `dropped% thm i j` (`partsWalk`: through ∧, ∃, ∃!, ∀, ∀ᶠ, ↔, an implication's conclusion; part replaced by `True`); `necShape` (`bundled` = ≥ 2 parts, `restated` up to unfolding, `subtype` through type definitions) gates the fully-classified tally (N4, shape baseline); witnesses `Checked/Trust/NecessityF.lean` (cosmography: `a ↦ -a` invariance and law ⇒ differentiability). Blind round AG: `runs/2026-11-11T1628Z/t5/`.
- Run 2026-11-12T0828Z (blind red team AH): `partsWalk` opens set membership (`p ∈ {q | A ∧ B}`, intervals) into parts; StatementDeps `carriesProof` flags binder types with a proposition field (`ℝˣ`, `PLift P`, `Fin n`) as `subtype`; the "each alone, not together" label counts redundant hypotheses and parts together.
- Run 2026-11-11T2028Z: `Checked/FalknerSkan/BoundedLimit.lean` (`stays_nonpos_from`, `mono_le`, `anti_le`, `tendsto_of_pos`, `false_of_nonpos` → `tendsto_of_bounded` (k > 0), `tendsto_of_bounded_beta` (β > 0, via `FSScale.scale`)); witnesses `Checked/Trust/NecessityH.lean` (generator `runs/2026-11-11T2028Z/lean/gen_necG.py`): parts of the velocity bound by the `_limit_` headlines, the far-field condition by `BoundedLimit`.

## Falkner–Skan β = −1/10, reversed flow and ten-decimal windows, `Work/FSNeg/{NWin*,NWindow,L*}`, `Work/FalknerSkan/{NegWindow,NegReversed}.lean` (run 2026-11-09T1228Z)
- Attached window: certified Slow/Over at the scaled window ends (`NWinLo`, `NWinHi`), `NWindow.core_window` (supremum argument for any certified window lo < hi ≤ 11/10), uniqueness and largest shear from `NegDecay`.
- Reversed branch: Over and the lower Slow event `LCell.SlowL` at the window ends (`LOver`, `LSlow`), a tube for the whole window on [0, 3/2] (`LTube`, `LCell.endT`, `sideP`, `cell_box`), Lemma I for the clamped field (`LInv`), no clamp after 3/2 (`LUnclamp`), `LAssemble.core_lower`.
- Promoted (run 2026-11-09T1628Z, through CI): `Checked/FSNeg/{NWinLo,NWinHi,NWindow,LCell,LInv,LUnclamp,LAssemble,LOver,LSlow,LTube}`, `Checked/FalknerSkan/{NegWindow,NegReversed}.lean`; four headlines; NV witnesses for the two window theorems; necessity witnesses (f'' > 0 needed in `NegDecay`, reversed-flow counterexample).
- Next: β = −0.15 (K = 20/3) or the exact classical class (Hartman Ch. XIV).
- **Part 3 (run 2026-11-09T1828Z):** P13 — every SIGN/CLAUSE reader line of a phrase is a theorem of `Checked/Trust/PhraseCerts.lean` about its definition (registry `scripts/trust/phrase_certs.txt`; conditions printed after the phrase; `PHRASE_LINES.md`) or in the shrink-only `phrase_cert_baseline.txt`. Next: certify group A (34 owed), a check that a certificate's statement matches its line (AE d02), unpinned predicates in certificate hypotheses printed with their bodies (AE d04c).

## Falkner–Skan separation value, `Work/FSSep/`, `Work/FalknerSkan/Separation*.lean` (run 2026-11-11T0232Z)
- Existence: `SBase` (field `vS K`, events `Over`, `SlowS`, `ChainK`) → `SCellWC` (`CellProp K`, rational coefficient) + chains `SOverLo`, `SSlowHi` (generator `runs/2026-11-11T0232Z/scripts/gen_sep_wc.py`, emitter `emit_sep_wc.py`) → `SFlow` (`flowK`, `flowK_cont` in K) → `SUnclamp` (q(0) = 0) → `SAssemble.core_sep` → `Separation.fs_separation_exists`.
- Uniqueness: `UCrocco` (β-form Crocco map, q > 0 only on (0, E)) → `UCompare` (`SolB`, `start` by z², `no_cross_s`, `stepS`) → `UPair.sep_core` → `SeparationUnique.fs_separation_unique`.
- Audits: `SepBlindClosed.lean`, `SepUniqueBlindClosed.lean`.
- Modules: `Checked/FalknerSkan/Separation.lean`, `Checked/FalknerSkan/SeparationEqual.lean`, `Checked/Trust/SecondReadingFSSepW.lean`, `Checked/Trust/NecessityC.lean`.

## Hypothesis necessity: shape of the statement (run 2026-11-11T0428Z)
- `scripts/trust/StatementDeps.lean` `necConjuncts` (conclusion conjuncts through `let` and program definitions) → `necShape` (`conclusion`, `subtype`, `bundled i`, `restated i`) → `shape:` entry of each TRUST_MAP.md necessity line, excluded from the fully-classified tally → `scripts/trust/check_necessity.py` N4 with `scripts/trust/necessity_shape_baseline.txt` (shrink-only). Blind measurement: `runs/2026-11-11T0428Z/t5/` (red team AF). Next: per-conjunct necessity for the bundled predicates.

## Hypothesis necessity, fourth batch (run 2026-11-11T0628Z)
- `Checked/Trust/NecessityD.lean` (namespace `Checked.Trust.NCD`): models `cub c = 1 + t + c t³`, `kink n = 1 + t + tⁿ⁺¹|t|` (`pabs_hasDerivAt`), static `a = 1`; comparison `compare_general` / `not_littleO_decomp` with `comoving_bounds`, `lumflat_bound`, `angflat_bound`, `dQflat_bound`; bootstrap `contDiffAt_of_law` → `contDiffAt_of_flatLCDM`, `contDiffAt_of_flatCPL`, `exists_flatLCDM_any`; `not_hasDerivAt_of` (removable-looking singularity); toy Falkner–Skan profile `toyP`, `toyQ`; `not_unique_of_pole` (uses `NCB.crit_at_root`). Scratch history in `runs/2026-11-11T0628Z/lean/`. Next: the `_fails` smoothness hypotheses (junk fifth derivative with a prescribed true coefficient), B1 interval hypotheses, bundled predicates (item 0b).

## Falkner–Skan printed values (run 2026-11-11T0828Z)
- `Checked/FalknerSkan/SeparationPrinted.lean` (branch `wip/sep-printed-promo`): `Separation.fs_separation_exists` + `SeparationEqual.fs_separation_equal` → the printed β_min is outside the window. Reading `Checked/Trust/SecondReadingFSSepPrinted.lean`; necessity `Checked/Trust/NecessityE.lean` (profiles `1 − e^{−kη²}`, `min(η, 1)` with the linear q-solution); blind closure `Work/FalknerSkan/SepPrintedBlindClosed.lean` (branch `wip/sep-printed`).
- `Work/FalknerSkan/Neg1988.lean` (frozen): β = −0.1988 window and existence; route: template `Checked/FSNeg/` to K = 2500/497 (STATE exact next step 2).

## Falkner–Skan attached rows, generic in K (run 2026-11-11T1028Z)
- `Checked/FSAtt/ABase` (`SlowA`, `ChainA K α E`) → `AFlow` (flow of `SBase.vS K` from (0, 0, α), continuous in α; `SFlow` lemmas) → `AUnclamp` → `AAssemble` (`over_open`, `slow_open`, `slow_not_over`, `neither_class`, `slow_class`) → `AWindow` (`core_window`, `window_of_chains`, with `NegDecay.fs_neg_decay_equal`).
- Row β = −1988/10000 (K = 2500/497): `N1988Lo`, `N1988Hi` (generated chains on `FSSep.SCellWC`), `N1988Core` (√K bounds), headlines `Checked/FalknerSkan/NegWallShear.lean`; Work: `Work/FalknerSkan/Neg1988.lean`, blind closure `Neg1988BlindClosed.lean`.
- Attached rows by generator (run 2026-11-12T1428Z): `runs/2026-11-12T1428Z/scripts/rows.py` (float shooting → windows, shooting values) → `gen_neg_wc_theta.py` (cells, `runs/2026-11-12T1428Z/cells/`) → `make_rows.py` (emits `Work/FSAtt/R<Row>{Lo,Hi,Core}` and `Work/FalknerSkan/AttachedRows.lean`, rows −0.15, −0.17, −0.18, −0.19, −0.195, −0.198) → `make_closures.py` (`AttachedRowsBlindClosed`) → `promote_rows.py` (rows −0.17, −0.18, −0.19 → `Checked/FSAtt/R*`, headlines `Checked/FalknerSkan/NegWallShearRows.lean`, reading `Checked/Trust/SecondReadingFSAttRows.lean`).
## Falkner–Skan reverse-flow branch, generic in K (runs 2026-11-11T1228Z, 1828Z)
- `Checked/FSRev/RBase` (`SlowR`, `PhiT`, `TubeR K`) → `RCell` → `RInv` → `RUnclamp` → `RIdent` (`ident`, `cell_box_lt`, `uS`, `PhiS`) → `RAssemble.core_rev`; row K = 2500/497: `R1988Over`, `R1988Slow`, `R1988Tube`, `R1988Printed` (ball around the printed value), `R1988PrintedEnd` (end state at t = 4); global continuation `RGlobal` (`vT`, `Q`, `W`, `tail`) → `RPrintedNV.printed_ivp_exists`; headlines `Checked/FalknerSkan/NegReversedWallShear.lean`; necessity `Checked/Trust/NecessityG.lean`.
## Suction witnesses for wall conditions (run 2026-11-11T2228Z)
- `Checked/Suction/<T>Flow` (`flowS a0 α`, `flowS_cont`) → `<T>Limit.no_eventS` (0 ≤ a0 ≤ 2) → `<T>UData`/`<T>OData` (cells from (a0, 0, lo/hi)) → `<T>Assemble.exists_bvpS`, for T = HS (Hiemenz), HmS (Homann), F5S, F10S (coefficients 5, 10); witnesses `Checked/Trust/NecessityI.lean` (Blasius, β = 0), `NecessityJ.lean` (Hiemenz), `NecessityK.lean` (Homann, β = 1/2, 1/5, 1/10).
## Necessity witnesses for the B1 family and the pinning theorems (run 2026-11-12T0227Z)
- `Checked/Trust/NecessityL.lean` (`Checked.Trust.NCL`): `diff_of_law`, `H0_pos_of_redshift` (generic redundancies of the law), `flat_arg_pos`, `curved_arg_pos`; `model_ratio` (exact ΛCDM at Ω = 1/5: `d₅ ≤ 4 d₃`) → `no_rise` → `box_fails`; radiation model `rad_*` (`a = √t`, `rad_dL`: `d_L = 2z`) → `rad_diff_le`; off-domain spec witnesses `hubbleOff`, `decelOff`, `yredOff`, `omega0Off`, `curvKOff` (each meets its specification).

## Bonnor–Ebert critical sphere, `Work/Math/BE*.lean`, `Work/Math/BonnorEbert*.lean` (run 2026-11-12T0427Z)
- Start `BEStart.startBE` (Gelfand start template, [0, 1/64], domain [0, 7]) → cells `BEQData` (381, `GCellQ.Cell`, `bchainTo` with `BECellQ.BInvProp` modes 1/2) → `BEChain.chain` (φ²/2 < e^w on [1/64, A], bracket-cell enclosure on [A, B], e^w < φ²/2 on [B, 7]) → `BEMain.bonnor_ebert_critical` (with `GProfile.profile_bounds` on (0, 1/64], `GFinal.derivs_at`) → `BonnorEbert.bonnor_ebert_critical` (frozen statement).
- Audit: `BonnorEbertBlind.lean` (verbatim blind file), `BonnorEbertBlindClosed.lean`.
- Checked (run 2026-11-12T0628Z, from run 0427Z's branch): `Checked/Math/{BECellQ,BEStart,BEQData,BEChain,BEMain,BonnorEbert}.lean`; NV `Checked.Trust.NV.bonnor_ebert_critical` (Gelfand existence at 7); necessity `Checked/Trust/NecessityM.lean` (`scaled_hyps`: u(s) = w(cs) + 2 log c; hypotheses 1–5 classified; also Gelfand 5, Thomas–Fermi 1, Gelfand PDE 2–3); literal reading `Checked/Trust/SecondReadingBE3.lean`.
- Next: promotion to `Checked/Math/` (STATE 0e); the maximum over all radii.
- Maximum over all radii (run 2026-11-13T2228Z): `BEEnd.chain_end` (state at 7 from the same cells, `bend_val`) → `BETail.tail` (Volterra's function V = u + v − log u − 2 log(v/2) of the homology variables u = s e^w/(−φ), v = −sφ: V' = −(u − 1)²/s; `dual` convex-duality bound; `uv_bound`: u v³ < 175634/10000 on the sublevel set; five `log_*` enclosures) → `BonnorEbertMax.bonnor_ebert_max` (Checked; Work original `Work/Math/BonnorEbertGlobal.lean`, blind closure `BonnorEbertGlobalBlindClosed.lean`; necessity `Checked/Trust/NecessityZ.lean`).
- First minimum (run 2026-11-14T0428Z): `BEEnd.chain_end` (state at 7) → `BEHChain.chain` (cells `BEHCell` in homology variables u = s e^w/(−φ), v = −sφ, data `BEHData`, 156 cells on [7, 150]: 2u − v < 0, bracket cell with (2u − v)' > 0, 2u − v > 0, state at 150) → `BEHTail.uv_lower` (Volterra's function from below: u v³ > 6.059) → `BEHMain.main` (IVT for ξ₂, u v³ monotone on either side, values from v = 2u, tail on [150, S], maximum from `bonnor_ebert_critical`/`BETail.tail`) → `BonnorEbertMin.bonnor_ebert_min`. Audit: `Work/Math/BonnorEbertMinBlind.lean`, `BonnorEbertMinBlindClosed.lean`. Necessity `Checked/Trust/NecessityAC.lean`.
- Second maximum (run 2026-11-14T1028Z): `BEHChain.chain` (state at 150) → `BEH2Chain.chain` (cells `BEHCell`, data `BEH2Data`, 131 cells on [150, 2000]: 2u − v > 0, bracket cell with (2u − v)' < 0 checked by `neg_G`, 2u − v < 0, state at 2000) → `BEH2Tail.uv_upper` (Volterra's function from above: u v³ < 8.65) → `BEH2Main.main` (`BEHMain.main`'s assembly continued: IVT for ξ₃, u v³ monotone on [ξ₂, ξ₃] and [ξ₃, 2000], values from v = 2u, tail on [2000, S]) → `BonnorEbertMax2.bonnor_ebert_second_max`. Audit: `Work/Math/BonnorEbertMax2Blind.lean`, `BonnorEbertMax2BlindClosed.lean`. Necessity `Checked/Trust/NecessityAE.lean`.
- Second minimum (run 2026-11-14T1428Z): `BEHChain.chain` (state at 150) → `BEOChain.chain` (one-sided cells `BEOCell` in the weighted norm of the focus, data `BEOData`, 153 cells on [150, 20000]: 2u − v > 0, second-maximum bracket with (2u − v)' < 0 and a box, 2u − v < 0, second-minimum bracket with (2u − v)' > 0 and a window of u, 2u − v > 0, state at 20000) → `BEOTail.uv_lower2` (Volterra's function from below) → `BEOMain.main` (with `BEH2Main.main` for the first three extrema) → `bonnor_ebert_second_min`.
- Third maximum (run 2026-11-14T1828Z): `BEOChain.chain` (state at 20000) → `BE3Chain.chain` (one-sided cells `BEOCell`, data `BE3Data`, 79 cells on [20000, 300000]: 2u − v > 0, third-maximum bracket [84497, 84516] with (2u − v)' < 0 and a window of u, 2u − v < 0, state at 300000) → `BE3Tail.uv_upper3` (Volterra's function from above: u v³ < 8.05) → `BE3Main.main` (with `BEOMain.main` for the first four extrema; the zero of 2u − v in the second-minimum bracket identified with ξ₄ by uniqueness) → `bonnor_ebert_third_max`. Audit: `Work/Math/BonnorEbertMax3Blind.lean`, `BonnorEbertMax3BlindClosed.lean`; necessity `Checked/Trust/NecessityAG.lean`.
- Every extremum (run 2026-11-15T0028Z, Work): `BE3Main` chains (exported by `BEState300`, `BE3Ext`: state at 300000 within 4·10⁻⁷, 2u − v < 0 on [84516, 300000], u v³ decreasing on [ξ₅, 300000]) → `BEFocus.tail` (no certificates: weighted ball about (1, 2) invariant, N → 0, zeros of 2u − v after every radius, transversal, |u − 1| decreasing at zeros) → `BEAllMain.main` (u v³ = 4π m², segments, envelope, band) → `BonnorEbertAll.bonnor_ebert_all_extrema`; existence on [0, ∞) `BEGlobalExists.exists_global`; blind closure `BonnorEbertAllBlindClosed`.
- Every extremum in Checked (run 2026-11-15T0228Z): `Checked/Math/{BEFocus,BEState300,BE3Ext,BEAllMain,BEGlobalExists,BonnorEbertExtrema}.lean` (copied by `runs/2026-11-15T0228Z/scripts/promote_be_all.py`, imports from `#min_imports`); headline `Checked.Math.BonnorEbertExtrema.bonnor_ebert_extrema`; readings `Checked/Trust/SecondReadingBEAll.lean`; NV from `BEGlobalExists`; necessity `Checked/Trust/NecessityAJ.lean` (`scaled_hyps_Ici`, `cont_at_zero_Ici`).
- Monotone segments (run 2026-11-15T0828Z): `Checked/Math/BEMonoExt.lean` (the third-maximum assembly repeated: brackets → zeros of 2u − v by IVT, identified with the extrema by strictness; P = u v³ monotone between them from the chain signs; first maximum's pieces from `bonnor_ebert_critical`) → `Checked/Math/BEMonoMain.lean` (every-extremum assembly + the three monotone conjuncts; tail from `BEFocus.tail`) → headline `Checked.Math.BonnorEbertMonotone.bonnor_ebert_extrema_monotone`; readings `Checked/Trust/SecondReadingBEMono.lean`; necessity `Checked/Trust/NecessityAN.lean` (projection from `NecessityAJ`).
- Gelfand turning points (run 2026-11-15T1228Z, no certificates): `Checked/Math/GelfandExtremaMain.lean` (λ = s² e^w = u v in the homology variables; λ' = s e^w (2 − v); Volterra's function `H` with derivative −(u − 1)²/s orders the extrema (at v = 2 it is u − 1 − log u, λ = 2u); transversal zeros of v − 2 (u = 1 there forces H = 0 from then on, so the mass is constant, against the strict band of `bonnor_ebert_extrema`); `no_two_neg`/`no_two_pos` on D = 2e^w − φ² between two mass maxima give a sign change of v − 2 after every radius; `zeros` builds the sequence; `BEAllMain.envelope` on −λ; windows from `gelfand_ball_critical` at S = 5; limit from π m² = λ at the turning points) → headline `Checked.Math.GelfandExtrema.gelfand_extrema`; reading `Checked/Trust/SecondReadingGelfandExtrema.lean` (`gelfandSingularLambda`); necessity `Checked/Trust/NecessityAO.lean`; audit `Work/Math/GelfandExtremaBlind.lean`, `GelfandExtremaBlindClosed.lean`.
- Gelfand multiplicity (run 2026-11-15T1828Z, no certificates): `Checked/Math/GelfandPDEManyMain.lean` (`radial_of_radius`: the radial solution W(s‖x‖) + log(s²/λ) from a radius s with s² e^{W(s)} = λ, the construction of `GelfandPDEExists` with the data window as a parameter; `radial_global` for the global solution of `BEGlobalExists`; `ne_of_centre`: centre value log(s²/λ) injective in s; `main_centre`: IVT on the segments of `gelfand_extrema`) → `Checked/Math/GelfandPDEManyCentre.lean`. The fallen first freeze's `main` (distinctness on the whole space) stays in the module as a helper.
- Gelfand exact counts (run 2026-11-18T0428Z, no certificates): `Checked/Math/IsoUniq.lean` (`uniq_Icc`, `uniq_global`: uniqueness of the regular solution of w'' + (2/s)w' + e^w = 0 with given centre value; `uniq_right`/`lipG` the Lipschitz part on [h, T] for any h > 0); `Checked/Math/GelfandPDECountMain.lean` (`reduce`: radial PDE solution → profile f along an axis with the radial ODE, the reduction of `GelfandPDE`; `profile`: every radial solution is W(k‖x‖) + log(k²/λ) on the closed ball, k² e^{W(k)} = λ; `main`: the count); headline `Checked/Math/GelfandPDECount.lean`; blind closure `Work/Math/GelfandPDECountBlindClosed.lean`; promotion script `runs/2026-11-18T0428Z/scripts/promote_gelfand_count.py`.
## Necessity of the chemistry acentric-factor hypotheses (run 2026-11-12T1228Z)
- `Checked/Trust/NecessityO.lean` (`Checked.Trust.NecessityO`): `not_ii_of_pole` → `maxwell_zero_of_pole` (junk Maxwell states at pressure 0); `crit_RT_pos` (from `CubicEOS.reduced`); `big_pressure`; per EOS `*_junk_maxwell`, witnesses `*_h<i>`, RK redundancies `rk_coexistence_{unique,exists}_r{1,2}` (`rk_no_crit`). PR/PR78 emitted from SRK by `runs/2026-11-12T1228Z/scripts/gen_pr.py`.
- `Checked/Trust/MaxwellRight.lean` (`Checked.Trust.MaxwellRight`): `integral_gt_of_strictConcave`, `integral_lt_of_strictConvex`; `p1`, `p2`, `hasDerivAt_p1`, `deriv2_eq` (second derivative on an open set through `EventuallyEq.deriv_eq`), `p2_neg`, `p2_pos`, `p_ne_zero` → `maxwell_right` → `srk_omega1_unique_r5`, `rk_coexistence_unique_r7` (with `SRKExists.theta_bounds`, `RKExists.theta_bounds`).
- `Checked/Trust/NecessityP.lean`: FR13 `fr13_zda{68,738}_h{3,5}`, `_r4` (`gt_neg_one_of_cube`); `eta_ratios_r2`.

## Necessity of the Falkner–Skan edge, coupling and sign hypotheses with adverse pressure gradient (run 2026-11-12T1628Z)
- `Checked/Trust/NecessityR.lean` (`Checked.Trust.NCS`): `lim_one` (β ≤ 0, f' = p, p' = q, the equation, q ≥ 0 on [0, ∞) and the decay class ⇒ p → 1: p is increasing; staying below 1 − δ forces q ≥ 1 eventually, so p is unbounded; passing 1 + δ makes f eventually positive and q eventually decreasing while the class forces q → ∞) → window/decay redundancies `*_r6`, `fs_neg_decay_*_r{7,15}`; `beta_nonpos` (q(0) = 0, q > 0 to the right ⇒ q'(0) = −β ≥ 0, slope limit) + `lim_sep` → separation redundancies `*_r7`, `fs_separation_equal_r16`; `P2`/`F2`/`G2`/`Q2` (velocity `min η 1`, shear by integrating factor, wall value one) → `*_window_h2`, `F13_wall_shear_h2`; `Checked.Trust.NCP.f2/p2/q2` against `fs_separation_exists` → `fs_separation_equal_h{2,11}`; the certified reverse-flow solutions (`fs_neg_tenth_reversed`, `fs_neg_reversed_wall_shear_exists`) → `*_h7` at β = −1/10 and −0.1988.

## Reversed-flow Falkner–Skan rows β = −0.15, −0.17, −0.18, −0.19 (run 2026-11-12T1828Z)
- Certificates (generated, helpers): `Checked/FSRev/R{Fifteen,Seventeen,Eighteen,Nineteen}{Over,Slow,Tube}.lean` — per row an overshoot chain below the window (L = 5), a lower slow-approach chain above it (L = 17/4; 5 for −0.18, −0.19) and a tube over the window (L = 3/2); `Checked.FSRev.RAssemble.core_rev` turns them into a reversed-flow solution in the fast-approach class with its wall value between the two scaled shooting values.
- Work headlines: `Work/FalknerSkan/ReversedRows.lean` (`fs_rev_<row>_exists`, `fs_rev_<row>_two_decay`), blind closure `Work/FalknerSkan/ReversedRowsBlindClosed.lean`.
- Part 1: `Checked/Trust/NecessityS.lean` (`rev_witness`: any row's chains give a witness with every hypothesis of the attached window but q > 0, and q(0) < 0).
- Pipeline scripts: `runs/2026-11-12T1828Z/scripts/` (PROMPT note "Reverse-flow rows are one command each").

## Reversed-flow Falkner–Skan table, rows β = −0.04 … −0.09, −0.11 … −0.14, −0.16 (run 2026-11-12T2228Z)
- Generic: `Checked/FSRev/RTubeA.lean` (`TubeRA K lo hi L`: the tube shape with end time L) and `Checked/FSRev/RAssembleA.lean` (`core_revA`: as `RAssemble.core_rev` for every L ≥ 1; the Slow-event index is taken past max(2, L)).
- Certificates (generated, helpers): `Checked/FSRev/R{Four,…,Nine,Eleven,…,Fourteen,Sixteen}{Over,Slow,Tube}.lean`; tubes of rows −0.04 … −0.08 end at 7/4 and prove `TubeRA`.
- Work headlines: `Work/FalknerSkan/ReversedTable.lean` (`fs_rev_<row>_exists`), blind closure `Work/FalknerSkan/ReversedTableBlindClosed.lean`.
- Pipeline scripts: `runs/2026-11-12T2228Z/scripts/` (`plan_rev.py`, `chain.sh` with every generator parameter explicit, `emit_rows.py`, `make_table.py freeze|prove`, `make_rev_closures.py`).
- Checked headlines (run 2026-11-13T0028Z): `Checked/FalknerSkan/NegReversedWallShearRows.lean` (`fs_neg_reversed_wall_shear_<k>_exists`, k = 4 … 9, 11 … 16, row 15 from `Work/FalknerSkan/ReversedRows.lean`), promoted by `runs/2026-11-13T0028Z/scripts/promote_rev_table.py`; β literal readings `Checked/Trust/SecondReadingFSRevTableRows.lean` (`fsRevRow<k>Rhs`, blind reader of Ganapol 2010 Table 7).
- Findings layer (run 2026-11-13T0028Z): `scripts/trust/check_findings.py` FB7 (prose of verified findings frozen against the CI base; blind round AJ in `runs/2026-11-13T0028Z/t5/`).
- Part 1 (run 2026-11-13T0228Z): `Checked/Trust/NecessityT.lean` (`Checked.Trust.NCU`): `qT`/`linQ` (the shear from its own linear equation, q = e^{−kG}(q₀ + ∫ e^{kG} s), G = ∫ f; positivity by splitting the integral where the forcing changes sign), witnesses for `hiemenz_monotone_window`/`homann_monotone_window` 2, `fs_neg_tenth_monotone_lt` 1–3, `fs_monotone_of_limit` 1, 4, 5, 9.
- Part 1 (run 2026-11-13T0228Z): `Checked/Trust/NecessityU.lean` (`Checked.Trust.NCV`): `Dom`, `dom_rescale`, `dom_translate`, `lumOff`/`angOff` with `lumOff_spec2`, `angOff_spec`; `jump` (`jump_not_cont`, IVT); witnesses 2–4 of the four distance pins.
- Part 1 (run 2026-11-13T0228Z): `Checked/Trust/NecessityV.lean` (`Checked.Trust.NCW`): `RD`, `rd_exp`, `rd_pow`, `rd_scale`, `rd_translate`, `ricciOff` with `ricciOff_spec`; `cornerD`; witnesses 2–4 of `ricciSpec_pins`.
- Row β = −0.03 (run 2026-11-13T0228Z): `Work/FalknerSkan/ReversedRowThree.lean` (frozen), `ReversedRowThreeBlindClosed.lean`; generators `runs/2026-11-13T0228Z/scripts/make_row3.py`, `make_row3_closure.py`, `promote_row3.py`.
- Row β = −0.03 proved and promoted (run 2026-11-13T0428Z): certificates `Checked/FSRev/RThree{Over,Slow,Tube}.lean`, headline `Checked/FalknerSkan/NegReversedWallShearRows.lean` `fs_neg_reversed_wall_shear_3_exists`, reading `Checked/Trust/SecondReadingFSRevRowWanted.lean` (`fsRevRowWantedRhs`); generator with exact square root `runs/2026-11-13T0428Z/scripts/gen_rev_q.py` + `chain.sh`; q-clamp-as-parameter variant `gen_rev_wide.py` (feasibility of rows −0.02, −0.01).
- Rows β = −0.02, −0.01 (run 2026-11-13T0628Z): generic stack with the shear clamp level `Cq ≥ 2` as a parameter, `Checked/FSRevW/` — `WBase` (`vW Cq K t`, `ChainW`, `PhiW`, `TubeW`), `WFlow` (flow from (0, 0, α), uniqueness, continuity in α), `WCell` (weighted cells with the clamp in `CellPropW`; `chainW`, `segW_q0`, end/side lemmas), `WInv`, `WUnclamp`, `WAssemble` (`core_revW`); certificates `WTwo{Over,Slow,Tube}`, `WOne{Over,Slow,Tube}` (clamp 4); Work headlines `Work/FalknerSkan/ReversedRowTwo.lean`, `ReversedRowOne.lean`, blind closure `ReversedRowsTwoOneBlindClosed.lean`; Checked headlines `fs_neg_reversed_wall_shear_2_exists`, `fs_neg_reversed_wall_shear_1_exists` in `Checked/FalknerSkan/NegReversedWallShearRows.lean`, readings `Checked/Trust/SecondReadingFSRevRowTwo.lean`, `SecondReadingFSRevRowOne.lean`; scripts `runs/2026-11-13T0628Z/scripts/` (`port_wcell.py`, `port_wrest.py`, `chain.sh`, `emit_wide.py`, `make_row2.py`, `make_row1.py`, `make_rows21_closure.py`, `promote_row2.py`, `promote_row1.py`).

## Findings layer: generated Correct lines (run 2026-11-13T1028Z)
- `scripts/trust/check_findings.py` FB8 (each verified finding shows a record `F<k>_…` of its own; legacy F4–F7 in `findings_norecord_baseline.txt`; every heading in the section is `### F<k>`), FB9 (a new or changed Correct line equals `generated_correct`: quantifier, FB6 class phrases, direction of each certified difference; `--write-correct F<k>`).
- Measured by blind rounds AK, AL (`runs/2026-11-13T1028Z/t5/`). Next: blind-reader route for Scope and printed-value attribution lines.

## Necessity witnesses: cubic-EOS co-volume, printed η₂₀/η₃₀, RK existence (runs 2026-11-13T0828Z, 1522Z)
- `Checked/Trust/MaxwellRightVdW.lean` (`maxwell_right`, `no_maxwell_neg`, `no_maxwell_zero`; `vdW_coexistence_unique_r3`, `_r4`), `MaxwellRightPR.lean` (`maxwell_right_pr`; `pr_omega1_unique_r5`, `pr78_omega1_unique_r5`), `NecessityEta.lean` (`printedEta20/30_false_at_h4`, `_r1`–`_r3`, `printedEta30_false_at_h1`), `NecessityW.lean` (`pW_anti`, `pW_neg`, `rk_coexistence_exists_h3`).

## Attached Falkner–Skan rows β = −0.13 … −0.16 (run 2026-11-13T1640Z)
- Work: `Work/FalknerSkan/AttachedRowsTop.lean` (frozen 67f8eef), `Work/FalknerSkan/AttachedRowsTopBlindClosed.lean`, certificates `Work/FSAtt/R{Thirteen,Fourteen,Sixteen}{Lo,Hi,Core}.lean`; generators `runs/2026-11-13T1640Z/scripts/` (`rows.py`, `make_rows.py`, `make_closures.py`, `promote_rows.py`).
- Checked: `Checked/FSAtt/R{Thirteen,Fourteen,Fifteen,Sixteen}{Lo,Hi,Core}.lean`, headlines `Checked/FalknerSkan/NegWallShearRowsTop.lean`, readings `Checked/Trust/SecondReadingFSAttRowsTop.lean`, `SecondReadingFSAttRowTop.lean`, necessity `Checked/Trust/NecessityX.lean` (namespace `Checked.Trust.NCX`), NV witnesses in `Checked/Trust/Witnesses.lean`.

## Findings layer: generated layout (run 2026-11-13T1828Z)
- `scripts/trust/check_findings.py` FB10 (layout: heading labelled *Author's title, unchecked:*, generated Printed line, generated Correct line, certified blocks, **Unchecked notes** marker, indented author lines; fail closed before the first finding, on duplicate findings, on look-alike block openers), FB11 (generated Printed line from PRINTED definitions, agreement theorems `Checked/Trust/Transcriptions*.lean` and the earliest ancestor reader file under runs/), FB12 (class phrases through assumption/condition atoms only), `--write-layout`; `check_numbers.py` `generated_printed_ok`; `validation/make_packet.py` strips the heading label. Measurement: `runs/2026-11-13T1828Z/t5/` (brief, red team AM, judges BEFORE/AFTER).

## Findings layer: generated heading and fixed frame (run 2026-11-14T0028Z)
- `scripts/trust/check_findings.py` FB13 (generated heading: records + binding of each printed value; author title as first note), FB14 (fixed frame of FINDINGS.md; generators read records only inside generated blocks; notes cannot render as structure), FB15 (new class-phrase registry lines: no quantifier word, no symbol outside the atom); `validation/make_packet.py` reads the title note. Blind round AN: `runs/2026-11-14T0028Z/t5/`.

## Findings layer: generator inputs (run 2026-11-14T1228Z)
- `scripts/trust/check_findings.py` FB16 (one line splitter; no line-break character but `\n` in FINDINGS.md, CLAIMS.md, LEDGER.md, `scripts/trust/*.txt`), FB17 (class phrases plain text; new registry lines copied from blind readings `runs/<run>/<dir>/class_phrases_reading*.txt`, `class_phrase_readings`, `fb17_route`), FB18 (fixed reading guide, `PREAMBLE`); planted route controls `fb17*` in `scripts/trust/route_control.py`; `validation/make_packet.py` Source label. Blind round AO: `runs/2026-11-14T1228Z/t5/` (brief, red team output, judge, RESULTS).

## Findings layer: fresh blind readings and notes that fail closed (run 2026-11-14T1628Z)
- `Checked/Trust/SecondReadingFreshCCS.lean` (`ccs08PrintedD4z`), `SecondReadingFreshBambaYb.lean` (`bambaYReadDL2`, `bambaYReadDL3`, `bambaYReadDL4`, `bambaYReadDA3`, `bambaYReadDA4`), `SecondReadingFreshCV.lean` (`cv07PrintedQ2`), `SecondReadingFreshBambaFR.lean` (`bamba12PrintedP0`, `bamba12PrintedQ0`, `bamba12PrintedR`, `bamba12LCDMq0`, `bamba12LCDMl0`, `bamba12PrintedEtaDen`): copies of blind readings under `runs/2026-11-14T1628Z/reader_*/`; `Checked/Trust/Transcriptions.lean`, `TranscriptionsFR.lean`: 13 agreements repointed. `scripts/trust/check_findings.py` FB19 (`NOTE_LINE`, `HTML_TAG`), FB20 (`fb20`, `fold`, `ALLOWED_LETTER_SCRIPTS`); selftest controls `ap`. Red team AP and judge: `runs/2026-11-14T1628Z/t5/`.

## Findings layer: the reader page is generated, no author prose on it (run 2026-11-15T1628Z)
- `scripts/trust/make_verified_page.py` (FB26, blocking): `VERIFIED_FINDINGS.md` = generated heading, Printed and Correct lines and certified blocks of every verified finding + the certified-numbers table, fails closed on any other line; `FINDINGS.md`'s fixed reading guide points to it. Why: blind readers acted on a labelled withdrawal note 6/6 (`runs/2026-11-15T1628Z/t5/READERS.md`); readers of the generated page 2/2 correct. Blind red team AU (same run) reached the page only through the class-phrase registry (forged route); the page's Correct line is now re-generated with the fixed word `hypothesis` in place of every phrase.

## Findings layer: rendered text bound, candidates section labelled (run 2026-11-15T1028Z)
- `scripts/trust/check_findings.py` FB24 (written blind to round AS: FB14's marks over the visible text of every cmark-gfm block of the whole file, FB22's mention and certified-tag rules over the visible text of every candidates block — entities, escapes, comments, inline markup cannot spell `F<k>`, '✓' or a generated mark; no `$`, emoji shortcode, fenced block with an info string or GitHub alert anywhere; the candidates section's cmark-gfm and markdown-it blocks, inline markup and text per line equal; fails closed), FB25 (the candidates heading is followed by exactly `CAND_BANNER`, the fixed label of the section as unchecked prose that says nothing checked about any verified finding; nothing in the section renders as a link). Controls 121 → 150. Round AS in `runs/2026-11-15T1028Z/t5/`.

## Findings layer: GitHub's renderer is checked too (run 2026-11-15T0428Z)
- `scripts/trust/check_findings.py` FB23 (cmark-gfm render of FINDINGS.md compared with markdown-it-py: same headings at the same lines in the whole file; no footnote or task-list box; same blocks, inline markup and text per source line in the verified section; no `$` or emoji shortcode there; fails closed; in `--render` mode too), FB21 (no HTML but comments in the whole file), FB20 (no combining mark), FB22 (no new candidates mention of `F<k>` or `F<k>_…`; the pointer-row exception removed); `.github/workflows/lean.yml` pins cmarkgfm==2024.11.20. Blind round AR: `runs/2026-11-15T0428Z/t5/RESULTS.md`.

## Findings layer: the rendered page is checked (run 2026-11-14T2028Z)
- `scripts/trust/check_findings.py` FB21 (markdown-it-py render of the whole FINDINGS.md: verified section's block structure equals the line model; no reference definitions; only frame/finding/candidate headings; no link, image or inline HTML in the generated part; fails closed; `--render` mode), FB22 (candidates: no certified tags; a mention of a verified finding grandfathered or a bare pointer bound to "(was …)"; `scripts/trust/candidates_mention_baseline.txt`, shrink-only), FB20 Latin rule and NFKD fold; `.github/workflows/lean.yml` (pinned renderer; `--render` in the goal-guard job); blind round AQ `runs/2026-11-14T2028Z/t5/` (brief, judge, red team output, RESULTS).

## Necessity witnesses: wall conditions of the decelerating attached-flow windows (run 2026-11-13T2028Z)
- `Checked/FSRev/RFlowCells.lean` (namespace `Checked.FSRev.RFlowCells`: `core_rev_flow`, `chain_box`, `cell_bounds`, `cell_start`, `qshift`, `sub_bounds`, `pos_after`, `shift_deriv`, `shift_lim`, `shift_dec`, `flow_sol`, `cross`), `Checked/Trust/NecessityY.lean` (namespace `Checked.Trust.NCY`, generated by `runs/2026-11-13T2028Z/scripts/gen_necY.py`): `fs_neg_wall_shear_<k>_window_h4`, `_h5` (k = 13 … 19), `fs_neg_wall_shear_window_h4`, `_h5`, `F13_wall_shear_h4`, `_h5`.

## Necessity witnesses: fast-approach comparison/equality, separation pair, printed overshoot (run 2026-11-14T0228Z)
- `Checked/Trust/NecessityAA.lean` (namespace `Checked.Trust.NCAA`): `trans_p`, `trans_g`, `attached` (row β = −13/100), explicit profiles `toyG_all`, `toyF_all`, `toyL_all`; `fs_neg_decay_max_shear_h2`, `_h3`, `_h4`, `_h5`, `_h10`, `_h11`, `_h12`, `_h14`; `fs_neg_decay_equal_h2` … `_h6`, `_h10` … `_h14`; `fs_separation_below_printed_h6`, `F12_separation_h6`, `fs_separation_equal_h6`, `_h15`; `fs_neg_reversed_printed_overshoots_h1`.
- `Checked/FSNeg/LFlowCells.lean` (namespace `Checked.FSNeg.LFlowCells`: `core_lower_flow`, `chain_box`, `cell_bounds`, `cell_start`, `sub_bounds`, `flow_sol`), `Checked/Trust/NecessityAB.lean` (namespace `Checked.Trust.NCAB`: `ball_c0`, `cross_p`, `cross_g`, `fs_neg_tenth_window_h4`, `_h5`, `fs_neg_tenth_monotone_lt_h5`).

## Records of findings F4–F7, `Checked/Records/Findings.lean` (run 2026-11-14T0628Z)
- `Checked.Records.F4_values` (`printedD2y`/`correctD2y`), `F5_values` (`printedQ2`/`correctQ2`), `F6_third`, `F6_fourth` (`printedD3y`, `printedD4y` and corrections), `F7_third`, `F7_fourth` (`printedDA3`, `printedDA4` and corrections): de Sitter (`Real.exp` at 0), curvature constant 0 (F4, F5) or 1 (F6, F7); private helpers `dS_hubbleR`, `dS_decelR`, `dS_coeffR`, `dS_omega0R`.

## Necessity witnesses: smoothness of the past-only printed-coefficient headlines (run 2026-11-14T0828Z)
- `Checked/Trust/NecessityAD.lean` (namespace `Checked.Trust.NecessityAD`): kinked family `G`, polynomial `PQ`, derivative lemmas `G_deriv_succ`, `G_deriv_zero`, `junk`, `PQ_deriv`; coefficient bundles `G1_coeffs`, `G2_coeffs`, `G3_coeffs`, `P1_coeffs`, `P2_coeffs`, `P3_coeffs`; past agreement `G1_past`, `G2_past`, `G3_past`, `agree_*`; witnesses `printedD4_fails_past_h1`, `printedD2y_fails_past_h1`, `printedQ2_fails_past_h1`, `printedD3y_fails_past_h1`, `printedD4y_fails_past_h1`, `printedDA3_fails_past_h1`, `printedDA4_fails_past_h1`, `printedDL4z_fails_past_h1`, `printedDA4z_fails_past_h1`, `demDL4_fails_past_h1`, `demDA4_fails_past_h1`, `lookback_second_order_bigO_h1`; `decelDiff`, `decelDiff_spec`, `decelSpec_pins_h2`, `dmul_iff`, `dadd_iff`, `dneg_iff`, `rpow_d2`, `decelDiff2`, `decelDiff2_spec`, `decelSpec_pins_h3`.

## Necessity witnesses: smoothness of the two-sided printed-coefficient headlines (run 2026-11-14T2228Z)
- `Checked/Trust/NecessityAH.lean` (namespace `Checked.Trust.NecessityAH`): oscillating family `osc A B = A(t) sin(1/t) + B(t) cos(1/t)` with `osc_hasDerivAt` (t ≠ 0), `sq_osc_hasDerivAt_zero` (t² · osc has derivative 0 at 0), `osc_not_continuousAt` (A(0) ≠ 0, B(0) = 0); `t⁸ sin(1/t)` and four derivatives `F0`…`F4`, `t⁴ sin(1/t)` (`Y.E0`…`E2`), `t⁶ cos(1/t)` (`KW.U0`…`U3`); witnesses `W b f = 1 + t + b t² + f t⁵ + t⁸ sin(1/t)` (junk l₀), `Y.V = 1 + t + (11/3) t³ + t⁴ sin(1/t)` (junk j₀), `KW.Ug b c = 1 + t + b t² + c t⁴ + t⁶ cos(1/t)` (junk s₀); series theorems with the Taylor expansion as a hypothesis (free coefficients, continuous scale factor): `core` (lookback, from `CCS.inversion`), `Y.core` (flat d_L(y)), `K.core` (d_L(y) with curvature), `KW.coreA` (d_A(y)); witnesses `printedD4_fails_h1`, `printedD2y_fails_h1`, `printedD3y_fails_h1`, `printedD4y_fails_h1`, `printedDA3_fails_h1`, `printedDA4_fails_h1` (hypothesis 1 NEEDED in the six two-sided companions). Generator of the derivative formulas: `runs/2026-11-14T2228Z/scripts/eps_derivs.py`.
- `Checked/Trust/NecessityAI.lean` (namespace `Checked.Trust.NecessityAI`): `FRCosmo.curv_derivs` — invariance under `a ↦ −a` (`hubble_neg`, `curv_neg`, `decel_neg`, `cosmoCoeff_neg`), `curv_derivs_r1` (a(t₀) > 0 REDUNDANT), `sq_hubble`, `curv_derivs_h2` (H₀ > 0 NEEDED, `1 + t²`), `K3 = 1 + t + t²|t|`, `K3_curv` (R near 0), `K3_curv_not_diff`, `curv_derivs_h3` (C⁵ NEEDED); `fR_values_h1` (the model bundle `IsFRCosmo` NEEDED: a = 0, F = 0, Ω = 0).

## Necessity witnesses: selection hypotheses of the decelerating Falkner–Skan family, and the domain of the pins (run 2026-11-15T0628Z)
- `Checked/Trust/AKSlow10.lean`, `AKSlow13.lean`, `AKSlow14.lean`, `AKSlow15.lean`, `AKSlow16.lean`, `AKSlow17.lean`, `AKSlow18.lean`, `AKSlow19.lean`, `AKSlow1988.lean` (namespaces `Checked.Trust.AKSlow…`): generated cells `c0` … and segment lemmas `seg…_ok`, `glue`, `chain : ChainA K α SlowA`.
- `Checked/Trust/NecessityAK.lean` (namespace `Checked.Trust.NCAK`): `slow_witness`; `fs_neg_wall_shear_13_window_h8` … `fs_neg_wall_shear_19_window_h8`, `fs_neg_tenth_window_h8`, `fs_neg_wall_shear_window_h8`, `F13_wall_shear_h8`, `fs_neg_decay_equal_h18`.
- `Checked/Trust/NecessityAL.lean` (namespace `Checked.Trust.NCAL`): `lim_of_pos`; `fs_neg_tenth_monotone_lt_r6`, `fs_neg_decay_max_shear_r15`.
- `Checked/Trust/NecessityAM.lean` (namespace `Checked.Trust.NCAM`): `Zj`, `Zj_of_pos`, `Zj_meets`, `redshiftCore_pins_h2`, `redshiftCore_pins_p2_1`; `Ck`, `Ck_of`, `rpow_ok`, `dS_ok`, `Ck_meets`, `kink0_not_C2`, `cosmoCoeffCore_pins_h2`, `cosmoCoeffCore_pins_p2_1`, `cosmoCoeffCore_pins_p2_2`, `cosmoCoeffCore_pins_p2_3`.

## Necessity witnesses: time order and scale-factor positivity of the B1 family (run 2026-11-15T1428Z)
- `Checked/Trust/NecessityAP.lean` (namespace `Checked.Trust.NCAP`): sign symmetry `hubble_neg`, `redshift_neg`, `comoving_neg`, `lumDistFlat_neg`, `transverse_neg`, `lumDist_neg`, `omega0_neg`; one sign of the scale factor `sign_of_law` (density below one), `no_zero_core` + `eds_deriv` + `sign_eds` (density one), `sign_flat`, `sign_curved`, `sign_of_nz`; junk witness `jb`, `jb_bigO`, `not_ii`, `comoving_junk`, `lumDistFlat_junk`, `wa` (values written in by `Function.update`), `wa_eq`, `wa_zero`, `wa_hubble`, `wa_redshift`, `wa_ld_pos`, `wa_ld_neg`, `wa_cm_pos`, `wa_cm_neg`, `vac`; positivity `logPoly3_pos`, `logPoly4_pos`. Witnesses: `*_h3`, `*_h4` (and `_h5` for `fit_direction`, `rl19_box_unmatched`) for the fourteen B1 headlines; `*_r4`/`*_r5`/`*_r6` for their positivity hypotheses.

## Necessity witnesses: the density bounds of the B1 family (run 2026-11-18T0028Z)
- `Checked/Trust/NecessityAQ.lean` (namespace `Checked.Trust.NCAQ`): the bridge for every Ω ≥ 0 `bridge` (`le_a0`: the scale factor is nondecreasing under the law; `inner_pos0`); closed-form flat model with Ω > 1 `sa` (`sa_hasDerivAt`, `sa_hubble`, `sa_z3`, `sa_law`, `sa_H0`, `sa_source`, `sa_hyps`, `tO`, `tO_props`, `tS`, `tS_props`, `tS_anti`, `sa_dL`, `two_bounds`, `H0_two`); integrand bounds for Ω ≥ 1 (`g_mono`, `g_ge`, `g_cont`, `int_bounds`, `int_piece`, `int_split`, `J73`); logarithms (`five_logb_nonpos`, `logb_div'`, `log10_gt`, `logb_small`); the Ω = 3/2 misses `misses_32`, `data_32`; bounce model resting at its minimum `ca` (`ca_hasDerivAt_nonpos` by `HasDerivWithinAt.union`, `ca_law`, `T₀`). Witnesses: `lumDistFlat_flatLCDM_r2`, `lumDistFlat_flatLCDM_h1`, `cubic_misses_z3_h2`, `cubic_misses_z7_h2`, `cubic_shape_miss_h2`, `cubic_separation_h2`, `cubic_direction_h2`; Ω = 10 (`data_10`, `v3_bd`, `v5_bd`, `J53`, `log10_bd`, `lam_bd`, `Bq`, `poly4_eq`, `ratio_10`, `box_core`, `logb_le_of_pow`): `l19_sq_central_h2`, `l19_sqg_central_h2`, `l19_sq_box_h2`, `l19_sqg_box_h2`.

## Necessity witnesses: fit residuals, source redshifts, the law, the curved pair (run 2026-11-18T0628Z)
- `Checked/Trust/NecessityAR.lean` (namespace `Checked.Trust.NCAR`): Einstein–de Sitter model `ea` (`ea_hasDerivAt`, `ea_hubble`, `ea_H0`, `ea_z3`, `ea_law`, `tE`, `tE_props`, `tE_anti`, `ea_hyps`, `ea_dL`, `ea_src`, `ea_S1`, `ea_S3`, `ea_S5`, `ea_ord`); residual intervals (`Bc`, `poly3_eq`, `log_s2`, `resid_small`, `resid_band`, `pos_of`, `v1_bd`, `d1_bd`, `d3_bd`, `d5_bd`, `log2L_bd`, `concl_neg`, generated bracket bounds `B_<witness>_<source>`). Witnesses: `fit_direction_h9`, `_h10`, `_h11`, `_h12`, `_h17`, `_h18`, `_h19`, `rl19_box_unmatched_h11`. Step sums of a monotone integrand (`inner_pos1`, `piece_lo`, `piece_up`, `J53_100`), the Ω = 100 model (`data_100`, `ratio_100`), `lumDist_zero`, `omega0_zero`, `curved_hH`: `l19_sq_curved_h2`, `l19_sqg_curved_h2`. Generators: `runs/2026-11-18T0628Z/scripts/eds_bounds.py`, `emit_witnesses.py`, `emit_main.py`, `emit_j100.py`; float scans `scripts/scan/`.

## Generated status on the claims page (run 2026-11-18T0228Z)
- `scripts/trust/Claims.lean`: Status line per headline (`collectAxioms`, module via `Environment.getModuleIdxFor?`; non-standard axiom = generator error); preamble paragraph. Parsers skipping it: `check_claim_vocab.sections`, `check_numbers.claim_sections`; control G1 in `scripts/trust/controls/prose_rule_controls.py`. Goal guard `STATUS_REF`. Reader test: `runs/2026-11-18T0228Z/t5/` (`reader_brief.md`, `READERS.md`, `S3_ADVERSARY.md`, `s3_not_shipped.patch`), pages by `runs/2026-11-18T0228Z/scripts/make_reader_pages.py`.

## Gelfand problem in the 3-D ball: the number of radial solutions in every band (run 2026-11-18T2228Z)
- `Checked/Math/GelfandPDECountTurningMain.lean`, `Checked/Math/GelfandPDECountTurning.lean`, `Checked/Trust/SecondReadingGelfandCount.lean`; scripts in `runs/2026-11-18T2228Z/scripts/`; the proof: `runs/2026-11-18T2228Z/README.md`.
- Run 2026-11-20T1628Z: `Checked/Math/GelfandPDECountTurningValues.lean` (the number of radial solutions with the branch parameter at its fourth extremum in a window, from `gelfand_turning_values`); the proof: `runs/2026-11-20T1628Z/README.md`.
- Run 2026-11-20T2228Z: `Checked/Math/GelfandPDEBound.lean` (the Gelfand bound for every solution, from `Checked.Math.GSymFree.bound_no_radial`), `Checked/Trust/NecessityBH.lean`; the proof: `runs/2026-11-20T2228Z/README.md`.

## Fidelity record, reader page, objection registry (run 2026-11-18T0828Z)
- `scripts/trust/Claims.lean`: the Status line carries a generated fidelity record — open objections (`scripts/trust/objections.txt`, resolved among registered headlines; a missing path or unresolved headline is a generator error), NV witness (same rule as StatementDeps; missing = error), necessity counts (`Checked.Trust.numHyps`, `necObligation`, `dropObligation`, exact-type match on Checked theorems), literal readings (`literal_readings.txt`), grandfathered literals (`literal_baseline.txt`), freeze (`frozen.txt`; missing = error), CI regeneration.
- `CLAIMS_READER.md`: written by the same script, CLAIMS.md's lines after its header minus the paraphrase spans, fixed header; a `> ` or paraphrase-label line on it is a generator error. CI: stale or untracked copy fails the trust step; author-files tarball includes it. Goal guard `READER_REF` (README/STATE banners).
- Reader test: `runs/2026-11-18T0828Z/t5/` (brief, READERS.md); pages by `runs/2026-11-18T0828Z/scripts/make_reader_pages.py`.
- `Checked/Math/GLamCell.lean`: chains of `BEHCell` cells with a parametrised invariant (`VI`: kind v > 2 / v < 2 / u > 1 / u < 1 / none, and a band for u), `vchainTo`, `vseg_q`, `vend_q`. `GLamData`/`GLamChain`: 230 cells from 4.071496844 to 428.95 (runs/2026-11-18T1028Z/scripts/gen_gl.py, emit_gl.py). `GLamBands.bands`: λ at the second and third turning points of any sequence with the `gelfand_extrema` monotonicity pattern; `no_both` (two-point identification). `GelfandPDECountValuesMain`/`GelfandPDECountValues`: the count with the band ends enclosed.
- `Checked/Math/BonnorEbertCountMain.lean`: `count_abstract` (exact root counts of a continuous f with f(0) = 0 and strict alternating extrema, one root per segment), `ident_max`/`ident_min` (extremisers on a bounded interval are terms of the global sequence). `Checked/Trust/NecessityAT.lean`: necessity witnesses through the strict global maximum.


## Necessity witnesses: a scale factor for every ΛCDM member; curved total density, law, farthest redshift, Ω ≤ 1 (run 2026-11-18T1228Z)
- `Checked/Trust/NecessityAS.lean` (namespace `Checked.Trust.NCAS`): general model (`mclamp`, `mg`, `mph`, `mtau`, `mph_lower`, `mtau_strictMono`, `mtau_surj`, `mV`, `mV_deriv`, `ma`, `ma_deriv`, `ma_hubble`, `ma_hubble0`, `ma_law`, `ma_pos`, `ma_tau`, `ma_redshift`, `ma_comoving`); closed model m = 1/2, k = −1 (`y2_lower`, `g2_lo4`, `g2_lo2`, `g2_up`, `J2_lower`, `J2_upper`, `q_sq`, `q_sqg`, `final_arith`, `closed2_core`): `l19_sq_curved_h9`, `l19_sqg_curved_h9`; flat step sums (`fy_pos`, `fy_mono`, `fg_cont`, `fpiece_lo/up`, `fsplit_lo/up`, `fshift`, generated `fJ1_lo/up`, `fJ3_lo/up`, `Bh12_1`, `Bh12_3`): `rl19_box_unmatched_h12`; Einstein–de Sitter at z = 3, 7 (`resid_band100`, `s8_bd`, `log_4`, `log_8`, `ea37`, `Bsep3/7`, `Bdir3/7`): `cubic_separation_h8`, `cubic_direction_h8`; Ω = 3/2 (`gsplit_lo/up`, `gshift`, generated `gJ1/3/5_lo/up`, `Bh2_1/3/5`, `sa_ratio`): `fit_direction_h2`. Generators: `runs/2026-11-18T1228Z/scripts/gen_h12.py`, `emit_h12.py`, `gen_law8.py`, `gen_h2.py`, `emit_h2.py`; float scans `scan_*.py`.

## Necessity witnesses: the Farooq–Ratra data headlines (run 2026-11-18T1828Z)
- `Checked/Trust/NecessityAU.lean`: its lemmas and theorems are listed in the run README, section What we did.

## Necessity witnesses: the Moresco et al. 2016 minimum statements (run 2026-11-19T0028Z)
- `Checked/Trust/NecessityAV.lean` (`regA`, `regB`, `regC`, `aicc_of`, the `_r`/`_h` theorems), `NecessityAVFar.lean` (`far_hi`), `NecessityAVJunk.lean` (`term_ge`, `chi_ge_quad`, `tangent_j`, `ge_of_point_j`, `aff_box`, `BoxOKJ`, `box_boundQJ`, `neg_row`, `CornersOK`, `hy_boxQ`), `NecessityAVCertsA`/`B`/`C.lean` (generated covers; generators in `runs/2026-11-19T0028Z/scripts/`).

## Necessity witnesses: flat ΛCDM F(R) models at every density (run 2026-11-19T0028Z)
- `Checked/Trust/NecessityAW.lean`: `sa_law'`, `sa_flat`, `deriv_hubble_sa`, `sa_cube`, `sa_model` (Ω > 1); `eds_model` (Ω = 1); `hubble_exp`, `exp_model` (Ω = 0); `ca`, `ca_hasDerivAt`, `ca_pos`, `ca_hubble`, `ca_cube`, `ca_law`, `deriv_hubble_ca`, `ca_model` (Ω < 0); `model_nonpos`, `facts_nonpos`; the `_r` theorems.

## Judge: the kernel replay in shards (run 2026-11-18T1828Z)
- `scripts/leanchecker_shard.py` (module list, FNV-1a partition, selftest), job `leanchecker` of `.github/workflows/lean.yml`; `scripts/check_commit_msg.py` (skip marker in a commit message).

## Hand-written status lines (run 2026-11-18T2028Z)
- `scripts/trust/check_stale_status.py` (pending status headings of STATE.md against the green base), called by `scripts/trust/check_headline_mentions.py --base`; the rebuilt `scripts/trust/mention_vocab.txt` and its inputs, reviews and cost replay in `runs/2026-11-18T2028Z/vocab/`.

## Lines naming a paper beside a listed statement; balanced judge shards (run 2026-11-19T0228Z)
- `scripts/trust/check_headline_mentions.py` rule M6 (`names_source`, `m6`, `m6_text`, `m6_grandfathered`, controls `M4_LINES`) and `scripts/trust/source_surnames.txt`; red team harness and lines in `runs/2026-11-19T0228Z/t5/`.
- `scripts/nanoda/shard_assignment.txt` (read by `scripts/leanchecker_shard.py` and `scripts/nanoda/ShardMain.lean`), generated by `leanchecker_shard.py --assign 4` from `scripts/nanoda/shard_times.txt` (`runs/2026-11-19T0228Z/scripts/times_from_logs.py`).

## Reader tests of lines naming a source; source readings on the claims page; surname closure (run 2026-11-19T0828Z)
- `runs/2026-11-19T0828Z/t5/` (briefs, page builders `make_pages*.py`, answers, results `READERS_LN.md`, `READERS_L2R.md`, `READERS_L2S.md`); `scripts/trust/Claims.lean` (source readings at the head of the Status line); `scripts/trust/check_headline_mentions.py` rule M7 (`m7`, `m7_missing`, `m7_binds`, `M7_NOT_NAMES`) and `scripts/trust/source_surnames.txt`.

## Sources pointed at without a name (run 2026-11-19T1428Z)
- `scripts/trust/check_headline_mentions.py` rule M8 (`m8_names`, `_m8_texts`, `M8_DOC_RE`, `M8_KIND_RE`, `m8_vocab_names`, `M8_EPONYMS`, `m8_grandfathered`, controls `M8_LINES`, `M8_RT_LINES`) and `scripts/trust/source_surnames.txt`; brief, red-team lines, judge and cost replay in `runs/2026-11-19T1428Z/t5/` (`M8_BRIEF.md`, `m5_lines.txt`, `m6r_lines.txt`, `judge_lines.py`, `cost_m8.py`).

## Hypothesis witnesses, F(R) model and positivity (run 2026-11-19T1228Z)
- Modules: run README `runs/2026-11-19T1228Z/README.md`, section What we did.

## Rule M9 and reader test EF; nanoda in parallel (run 2026-11-19T2028Z)
- `scripts/trust/check_headline_mentions.py` (M9), `runs/2026-11-19T2028Z/t5/`; `scripts/nanoda_shard.sh`, `scripts/nanoda/controls/`.

## Hypothesis lines of the records checked against the trust map (run 2026-11-20T2028Z)
- `scripts/trust/check_stale_necessity.py` (run by `scripts/trust/check_necessity_prose.py`), `runs/2026-11-20T2028Z/t5/`, `_archive/STATE_steps_2026-11-09_to_2026-11-15.md`.

## Second blind round on the claims page: four registry fields, three rules (run 2026-11-25T0228Z)
- `runs/2026-11-25T0228Z/t5/` (brief, red team output, judge, readers, results), `scripts/trust/check_literals.py` (rule 1 (c)), `scripts/trust/check_literal_targets.py` (T5), `scripts/trust/check_claims.py` (O2), `scripts/trust/source_clause_baseline.txt`, `scripts/trust/decorative_reading_baseline.txt`, `scripts/check_commit_msg.py`.

## Third blind round on the claims page: four registry fields, four rules (run 2026-11-25T0828Z)
- `runs/2026-11-25T0828Z/t5/` (brief, red team output, judge, readers, results), `runs/2026-11-25T0828Z/scripts/reader_material.py`, `scripts/trust/check_literals.py` (strict span, rule 1 (c) disclaimer, rule 1 (d)), `scripts/trust/check_templates.py` (rule 3), `scripts/trust/loose_span_baseline.txt`, `scripts/trust/namefree_reading_baseline.txt`.

## Every hypothesis of the a₃ bound classified; the RL19 box: its nearest redshift unused, its law needed (run 2026-11-25T0028Z)
- `Checked/Trust/NecessityBP.lean` (generated by `runs/2026-11-25T0028Z/scripts/emit_om3.py`, the generator of run 2026-11-21T1828Z), `Checked/Trust/NecessityBQ.lean`, `Checked/Trust/NecessityBR.lean`, `runs/2026-11-25T0028Z/scripts/eds_a3.py`, `runs/2026-11-25T0028Z/scripts/scan_r9.py`, `scripts/start_run.sh` (leftovers of a dead LOCK holder listed).

## A bound on a₃ of the B1 family (run 2026-11-21T1628Z)
- `Checked/Cosmography/B1A3Bound.lean`, `Checked/Cosmography/B1A3Tools.lean`, `Checked/Cosmography/B1A3Certs.lean`, `Checked/Trust/NecessityBO.lean`, `Work/Cosmography/B1A3Bound.lean`, `Work/Cosmography/B1A3BoundBlind.lean`, `Work/Cosmography/B1A3BoundAudit.lean`, `runs/2026-11-21T1628Z/scripts/`, `runs/2026-11-21T1628Z/referee_b1a3.md`.

## The generated claims page attacked blind; objection text off the page (run 2026-11-21T1428Z)
- `scripts/trust/Claims.lean` (objection entries print run and path only), `scripts/trust/check_claims.py` (O1), `runs/2026-11-21T1428Z/t5/` (brief, red team output, judge, readers, results).

## Hypotheses of two statements of the B1 family (run 2026-11-21T1228Z)
- `Checked/Trust/NecessityBN.lean`, `Checked/Trust/NecessityBNCerts.lean`, `runs/2026-11-21T1228Z/scripts/`; the proof: `runs/2026-11-21T1228Z/README.md`.

## Extrema of the radial Gelfand branch parameter after the fifth; band values of the number of radial solutions (run 2026-11-21T1028Z)
- `Checked/Math/GSegData7.lean`, `Checked/Math/GelfandLam6.lean`, `Checked/Math/GelfandTurningValuesSeven.lean`, `Checked/Math/GelfandPDECountTurningValuesFive.lean`, `Checked/Trust/NecessityBM.lean`, `Checked/Trust/SecondReadingGelfandSixthTurn.lean`, `Checked/Trust/SecondReadingGelfandSeventhTurn.lean`, `Work/Math/GelfandTurningSevenBlindClosed.lean`, `Work/Math/GelfandPDECountTurningValuesFiveBlindClosed.lean`, `runs/2026-11-21T1028Z/scripts/`.

## The rate of consecutive radii of the radial Gelfand branch parameter extrema, with bounds from index six on (run 2026-11-25T1028Z)
- `Checked/Math/GelfandLam6Pos.lean`, `Checked/Math/GelfandRadiiCore.lean`, `Checked/Math/GelfandTurningRadii.lean`, `Checked/Trust/NecessityBU.lean`, `Checked/Trust/SecondReadingGelfandTurnRadii.lean`, `Work/Math/GelfandTurningRadii.lean`, `Work/Math/GelfandTurningRadiiBlindClosed.lean`; the proof: `runs/2026-11-25T1028Z/README.md`.

## The rate of the radial Gelfand branch parameter between consecutive extrema (run 2026-11-25T0428Z)
- `Checked/Math/GelfandRatioCore.lean`, `Checked/Math/GelfandTurningRatio.lean`, `Checked/Trust/NecessityBS.lean`, `Checked/Trust/SecondReadingGelfandTurnRatio.lean`, `Work/Math/GelfandTurningRatio.lean`, `Work/Math/GelfandTurningRatioBlindClosed.lean`; the proof: `runs/2026-11-25T0428Z/README.md`.

## Hypotheses of one statement of the B1 family; content descriptions in the records (run 2026-11-21T0828Z)
- `Checked/Trust/NecessityBL.lean`, `scripts/trust/check_stale_necessity.py` (S-N6), `runs/2026-11-21T0828Z/t5/`, `_archive/STATE_steps_2026-11-18_to_2026-11-20.md`; the proof: `runs/2026-11-21T0828Z/README.md`.

## Hypotheses of five statements of the B1 family on the third-order polynomial (run 2026-11-21T0628Z)
- `Checked/Trust/NecessityBK.lean`, `Checked/Trust/NecessityBKCerts.lean`; the proof: `runs/2026-11-21T0628Z/README.md`.

## Hypotheses of four statements of the B1 family; the start of a run (run 2026-11-21T0028Z)
- `Checked/Trust/NecessityBI.lean`, `scripts/start_run.sh`; the proof: `runs/2026-11-21T0028Z/README.md`.

## Fifth extremum of the radial Gelfand branch parameter (run 2026-11-21T0428Z)
- `Checked/Math/GContract.lean`, `Checked/Math/GSeg.lean`, `Checked/Math/GSegData.lean`, `Checked/Math/GelfandLam4.lean`, `Checked/Math/GelfandTurningValuesFive.lean`, `Checked/Trust/NecessityBJ.lean`, `Checked/Trust/SecondReadingGelfandFifthTurn.lean`, `Work/Math/GelfandTurningFiveBlindClosed.lean`, `runs/2026-11-21T0428Z/scripts/`.

## Hypothesis lines of the records, default inverted (run 2026-11-21T0228Z)
- `scripts/trust/check_stale_necessity.py` (rules S-N3, S-N4, S-N5), `runs/2026-11-21T0228Z/t5/` (held-out writers SN2, SN3; scorers).

## The Gelfand bound without the C² and without the symmetry hypothesis (run 2026-11-20T1828Z)
- `Checked/Trust/NecessityBF.lean`, `Checked/Trust/NecessityBG.lean`, `Checked/Math/GMaxPrinciple.lean`, `Checked/Math/GRadialPoisson.lean`, `Checked/Math/GSymFree.lean`; Work originals `Work/Math/GMaxPrinciple.lean`, `GRadialPoisson.lean`, `GSymFree.lean`.

## nanoda with assumed theorems of other shards; reader test WP (run 2026-11-20T1428Z)
- `scripts/nanoda/ShardMain.lean`, `scripts/nanoda_shard.sh`, `scripts/nanoda/assume_test/`, `runs/2026-11-20T1428Z/ndprof/`; part 3: `runs/2026-11-20T1428Z/t5/`.

## The judge's lake cache, parallel leanchecker, nanoda profile; Gelfand existence for every non-positive parameter (run 2026-11-20T1228Z)
- `.github/workflows/lean.yml`, `scripts/leanchecker_shard.py`, `.github/workflows/nanoda-profile.yml`, `scripts/nanoda/profile/`; part 1: `Checked/Math/GNegLeft.lean`, `Checked/Math/GNegRight.lean`, `Checked/Math/GNegProfile.lean`, `Checked/Math/GNegExists.lean`, `Checked/Trust/NecessityBE.lean`, `Work/Math/GelfandNegExists.lean`.

## Fourth extremum of the radial Gelfand branch parameter (run 2026-11-20T1028Z)
- `Checked/Math/GLam3Data.lean`, `Checked/Math/GLam3Chain.lean`, `Checked/Math/GelfandLam3.lean`, `Checked/Math/GelfandTurningValues.lean`, `Checked/Trust/NecessityBD.lean`, `Work/Math/GelfandTurningBlindClosed.lean`, `runs/2026-11-20T1028Z/scripts/`.

## Rule M11, reader tests ND and DN, red team M10h (run 2026-11-20T0828Z)
- `scripts/trust/check_headline_mentions.py` (M11), `runs/2026-11-20T0828Z/t5/`.

## Rule M10, reader test EP2 and red team M9h (run 2026-11-20T0228Z)
- `scripts/trust/check_headline_mentions.py` (M10), `runs/2026-11-20T0228Z/t5/`.

## First equation of a boundary-layer monotone statement, hypothesis witness (run 2026-11-20T0628Z)
- `Checked/Trust/NecessityBC.lean`; scratch `runs/2026-11-20T0628Z/lean/FreeF.lean`; scan `runs/2026-11-20T0628Z/scripts/scan/`.

## Condition at infinity of the boundary-layer statements, hypothesis witnesses (run 2026-11-20T0028Z)
- `Checked/Trust/NecessityBB.lean`; helper module `Checked/Trust/ExpFlow.lean`; script `runs/2026-11-20T0028Z/scripts/emit_ncbb.py`.

## Wall conditions of the stagnation-point shooting statements, hypothesis witnesses (run 2026-11-19T1828Z)
- `Checked/Trust/NecessityBA.lean`; helper modules `Checked/Trust/HzWall*.lean`, `HmWall*.lean`, `HzG*.lean`, `HmG*.lean`; scripts `runs/2026-11-19T1828Z/scripts/`.

## Polytrope of index nine halves; validated cells in a weighted norm (run 2026-11-20T0428Z)
- Modules, scripts and audit files: run README `runs/2026-11-20T0428Z/README.md`, section Start and What we did.

## Polytrope of index seven halves (run 2026-11-19T2228Z)
- Modules, scripts and audit files: run README `runs/2026-11-19T2228Z/README.md`, section Start and What we did.

## Polytrope of index five halves (run 2026-11-19T1628Z)
- Modules, scripts and audit files: run README `runs/2026-11-19T1628Z/README.md`, section Start and What we did.

## Polytrope of index three halves (run 2026-11-19T1028Z)
- Modules, scripts and audit files: run README `runs/2026-11-19T1028Z/README.md`, section Start and What we did.

## Polytrope of index four (run 2026-11-19T0428Z)
- Modules, scripts and audit files: run README `runs/2026-11-19T0428Z/README.md`, section Start and What we did.

## Shards of the kernel jobs (run 2026-11-19T0628Z)
- `scripts/leanchecker_exact.lean`, `scripts/leanchecker_shard.py`, `runs/2026-11-19T0628Z/scripts/times_from_logs2.py`.

## F(R) ratios, hypothesis witnesses (run 2026-11-19T0628Z)
- `Checked/Trust/NecessityAX.lean`: `eta_ratios_h1`.

## Hypothesis of one statement of the B1 family (run 2026-11-25T0628Z)
- `Checked/Trust/NecessityBT.lean`, `runs/2026-11-25T0628Z/scripts/scan_h2.py`, `runs/2026-11-25T0628Z/scripts/scan_curved.py`, `scripts/trust/check_claims_fresh.py`.

## Fourth blind round on the claims page: objection entries, rule O3 (run 2026-11-25T1428Z)
- `runs/2026-11-25T1428Z/t5/` (brief, red team output, judge, readers, results), `scripts/trust/check_claims.py` (O3).

## Hypotheses of two statements of the B1 family (run 2026-11-25T1228Z)
- `Checked/Trust/NecessityBVTools.lean`, `Checked/Trust/NecessityBVCerts0.lean`, `Checked/Trust/NecessityBVCerts1.lean`, `Checked/Trust/NecessityBVCerts.lean`, `Checked/Trust/NecessityBV.lean`, `runs/2026-11-25T1228Z/scripts/gen_open.py`, `runs/2026-11-25T1228Z/scripts/emit_open.py`.

## The rate of the Bonnor–Ebert mass extrema, consecutive radii and values (run 2026-11-25T1628Z)
- `Checked/Math/BERatioCore.lean`, `Checked/Math/BonnorEbertTurningRatio.lean`, `Checked/Trust/NecessityBW.lean`, `Checked/Trust/SecondReadingBETurnRatio.lean`, `Work/Math/BonnorEbertTurningRatio.lean`, `Work/Math/BonnorEbertTurningRatioBlindClosed.lean`; the proof: `runs/2026-11-25T1628Z/README.md`.

## Hypotheses of two statements of the B1 family (run 2026-11-25T1828Z)
- `Checked/Trust/NecessityBXTools.lean`, `Checked/Trust/NecessityBXCerts.lean`, `Checked/Trust/NecessityBX.lean`, `runs/2026-11-25T1828Z/scripts/gen_bx.py`, `runs/2026-11-25T1828Z/scripts/scan_sine.py`.

## Closure of an objection by a checked equivalence (run 2026-11-25T2028Z)
- `scripts/trust/Claims.lean` (`closureFaults` and its controls), `scripts/trust/check_claims.py` (O1), `scripts/trust/check_claims_fresh.py` (F4), `scripts/trust/check_headline_mentions.py` (M3), `scripts/trust/objections.txt` (header), `runs/2026-11-25T2028Z/t5/` (brief, material, results), `runs/2026-11-25T2028Z/scripts/material_az.py`.

## The Bonnor–Ebert mass extrema, bounds on consecutive radii and values from index five on (run 2026-11-25T2228Z)
- `Checked/Math/BEXi5.lean`, `Checked/Math/BEBoundsCore.lean`, `Checked/Math/BonnorEbertTurningBounds.lean`, `Checked/Trust/NecessityBY.lean`, `Checked/Trust/SecondReadingBETurnBounds.lean`, `Work/Math/BonnorEbertTurningBounds.lean`, `Work/Math/BonnorEbertTurningBoundsBlindClosed.lean`; the proof: `runs/2026-11-25T2228Z/README.md`.

## Hypotheses of two statements (run 2026-11-26T0028Z)
- `Checked/Trust/NecessityBZ.lean`.

## Closures of fidelity objections: bench, red team, suspension (run 2026-11-26T0228Z)
- `scripts/trust/Claims.lean` (`closureFaults`, its controls, the suspension), `scripts/trust/objections.txt`; the measure: `runs/2026-11-26T0228Z/t5/RESULTS_BENCH.md`.

## One registry field and one reader (run 2026-11-26T0828Z)
- `scripts/trust/Claims.lean`, `scripts/trust/objections.txt`; the measure: `runs/2026-11-26T0828Z/t5/RESULTS_PARAM.md`; harness `runs/2026-11-26T0828Z/scripts/run_pclosure.sh`.

## The Bonnor–Ebert mass extrema, bounds on consecutive radii and values from index five on by a constant times a power of a ratio (run 2026-11-26T0428Z)
- `Checked/Math/BEDecayCore.lean`, `Checked/Math/BonnorEbertTurningDecay.lean`, `Checked/Trust/NecessityCA.lean`, `Checked/Trust/SecondReadingBETurnDecayB.lean`, `Work/Math/BonnorEbertTurningDecay.lean`, `Work/Math/BonnorEbertTurningDecayBlindClosed.lean`; the proof: `runs/2026-11-26T0428Z/README.md`.

## Hypotheses of one statement (run 2026-11-26T0628Z)
- `Checked/Trust/NecessityCB.lean`, `Checked/FSRev/RZero.lean`, `Checked/FSRev/RAssembleZ.lean`, `Checked/FSRev/RNinetyFiveOver.lean`, `Checked/FSRev/RNinetyFiveSlow.lean`, `Checked/FSRev/RNinetyFiveTube.lean`, `Checked/FSRev/RNinetyFiveZero.lean`, `Checked/FSAtt/RNinetyFiveLo.lean`, `Checked/FSAtt/RNinetyFiveHi.lean`; the scripts: `runs/2026-11-26T0628Z/scripts/`.

## The radial Gelfand branch parameter extrema, bounds on consecutive radii and values from index six on by a constant times a power of a ratio (run 2026-11-26T1028Z)
- `Checked/Math/GelfandDecayCore.lean`, `Checked/Math/GelfandTurningDecay.lean`, `Checked/Trust/NecessityCC.lean`, `Checked/Trust/SecondReadingGelfandTurnDecay.lean`, `Work/Math/GelfandTurningDecay.lean`, `Work/Math/GelfandTurningDecayBlindClosed.lean`; the proof: `runs/2026-11-26T1028Z/README.md`.

## One registry field and one header (run 2026-11-26T1428Z)
- `scripts/trust/Claims.lean`, `scripts/trust/objections.txt`; the measure: `runs/2026-11-26T1428Z/t5/RESULTS_COPY.md`; harness `runs/2026-11-26T1428Z/t5/copy_body.lean` (with `runs/2026-11-26T0828Z/scripts/run_pclosure.sh`).

## Hypotheses of five statements (run 2026-11-26T1228Z)
- `Checked/Trust/NecessityCD.lean`, `Checked/Trust/NecessityCE.lean`, `Checked/FSAtt/Suction.lean`, `Checked/FSAtt/SuctionSlow.lean`, `Checked/FSSep/SuctionSep.lean`, `Checked/FSSep/SuctionSepOver.lean`, `Checked/FSSep/SuctionSepSlow.lean`, `Checked/FSSep/WallSep.lean`, `Checked/FSSep/WallSepOver.lean`, `Checked/FSSep/WallSepSlow.lean`, `Checked/FSSep/SSlowFiveThree.lean`, `Checked/FSSep/BlowSep.lean`, `Checked/FSSep/BlowSepOver.lean`, `Checked/FSSep/BlowSepSlow.lean`; scripts: `runs/2026-11-26T1228Z/scripts/`.

## The hydrogen molecular ion at R = 2 bohr: freeze, blind closure, route (run 2026-11-26T1628Z)
- `runs/2026-11-26T1628Z/lean/H2PlusSigmaG.lean` (freeze), `Work/Quantum/H2PlusBlindClosed.lean`, `Work/Quantum/H2Tail.lean`, `Work/Quantum/PSeries.lean`, `Work/Quantum/FluxSeries.lean`, `Work/Quantum/GeomBound.lean`, `Work/Quantum/Wronskian.lean`; the route and the emulation: `runs/2026-11-26T1628Z/README.md`, `runs/2026-11-26T1628Z/scripts/`.

## External test, target 0: the sum over angular harmonics (run 2026-11-26T1828Z)
- `runs/2026-11-26T1828Z/T0/angular_sum.lean` (standalone, Mathlib only; definitions copied from run 1529Z's blind reading): `card_harmonics`, `radial_sum`, `Li2_ne_zero` (Li₂(e^{−2i/s}) ≠ 0 for s > 0, via Mathlib's Bernoulli Fourier series), `harmonic_sum_diverges`, `pair_state_norm_diverges`, `weighted_sum_iff`. Record: `validation/EXTERNAL_T0.md` (last paragraph). Part 1 plan for the receding-wall witness: run README, section Part 1.

## Part 3: the fidelity record in two parts (run 2026-11-26T2028Z)
- `scripts/trust/Claims.lean` (two-part Status line, split totals in both headers), `scripts/trust/StatementDeps.lean` (`.lake/necessity_shape.tsv`); reader test `runs/2026-11-26T2028Z/t5/` (brief, pages, results), page builder `runs/2026-11-26T2028Z/scripts/make_pages.py`.

## The hydrogen molecular ion at R = 2 bohr: route steps 1–3, the conditional freeze (run 2026-11-26T2228Z)
- Angular root: `Work/Quantum/AngularAssembly.lean` (`ab`, `ab_geom`, `g_continuousOn`, `g_root_unique`, `unique_root_continuous`, `angular_root`). Radial solution: `Work/Quantum/FrobParam.lean` → `RadialStart.lean` (`radial_ode`, `start_continuousOn`) → `RadialFlow.lean` (`exists_flow`, `flow_solves`) → `RadialAssemble.lean` (`radial_flow`) → `RadialGlobal.lean` (`glue_family`, `radial_global`). Shooting: `Work/Quantum/H2Events.lean` (`Setup`, `over_open`, `no_double_zero`, `shoot`). Assembly: `Work/Quantum/H2PlusConditional.lean` (`angular_eta`, `freeze_of_certificate`) → `Work/Quantum/RegularUnique.lean` (`regular_eq`, `UnderIVP`, `OverIVP`, `freeze_of_IVP_certificate`). Route and certificate plan: `runs/2026-11-26T1628Z/README.md` section Route; `runs/2026-11-26T2228Z/README.md` section Next.

## Hypothesis 5 of the bound below the printed separation value (run 2026-11-27T0028Z)
- `Checked/FSSep/RecedeSep.lean` (`early`, `late`, `unclampS`, `unclampS_neither`, `core_sepR`), `Checked/FSSep/RecedeSepOver.lean`, `Checked/FSSep/RecedeSepSlow.lean`, `Checked/Trust/NecessityCF.lean` (`recede_sep`); scripts and cells: `runs/2026-11-27T0028Z/scripts/`, `runs/2026-11-27T0028Z/cells/`.

## Part 3: independent readers' specifications of twenty definitions (run 2026-11-27T0228Z)
- `Checked/Trust/SecondReadingSpecA.lean`, `Checked/Trust/SecondReadingSpecB.lean`, `Checked/Trust/SecondReadingSpecC.lean`, `Checked/Trust/SecondReadingSpecD.lean`, `Checked/Trust/SecondReadingSpecE.lean`, `Checked/Trust/SecondReadingSpecF.lean` (from `runs/2026-11-27T0228Z/specA/` to `specF/`), `Checked/Trust/SpecAgreement.lean`, `Checked/Trust/SpecAgreementCD.lean`, `Checked/Trust/SpecAgreementEF.lean`, `scripts/trust/Claims.lean`.

## H₂⁺ route step 4 (i), (ii) and the Frobenius part of (iii) (run 2026-11-27T0828Z)
- `Work/Quantum/AngularCert.lean` (`Iv`, `mem_mul`, `mem_rnd`, `run`, `run_sound`, `tail_le`, `tailM_le`, `exists_piece`, `M_pos`, `g_lo`, `g_hi`, `freeze_of_radial_events`), `Work/Quantum/FrobCert.lean` (`runF`, `runF_sound`, `tail_series_le`, `RL_pos_k₂`, `freeze_of_radial_flows`); emulations and the bracket's corner check: `runs/2026-11-27T0828Z/scripts/` (`g_interval.py`, `g_pieces.py`, `m_interval.py`, `rl_interval.py`, `shoot_A_sens.py`, `bracket_choice.py`, `amplification.py`).

## Part 3: sourced readings G and H in Checked (run 2026-11-27T0828Z; readings by run 2026-11-27T0428Z)
- `Checked/Trust/SecondReadingSpecG.lean`, `Checked/Trust/SecondReadingSpecH.lean` (from `runs/2026-11-27T0428Z/specG/`, `specH/`), `Checked/Trust/SpecAgreementGH.lean`, `scripts/trust/Claims.lean` (`blindSpecNote`: readers A–H, sourced or from memory, `pins_neg_`), `scripts/trust/source_excerpt.py`.

## Part 3: readers' specifications of three definitions (run 2026-11-27T1028Z)
- `Checked/Trust/SecondReadingSpecI.lean`, `Checked/Trust/SecondReadingSpecJ.lean`, `Checked/Trust/SecondReadingSpecK.lean`, `Checked/Trust/SpecAgreementIJK.lean`, `Checked/Trust/JunkImmaterial.lean`, `scripts/trust/Claims.lean`.

## Hypotheses of two statements (run 2026-11-27T1228Z)
- `Checked/Trust/NecessityCG.lean`, `Checked/Trust/NecessityCH.lean`; scripts: `runs/2026-11-27T1228Z/scripts/`.

## H₂⁺ route step 4 (iii) complete: the freeze proved in Work (run 2026-12-02T0228Z)
- `Work/Quantum/RadialCompare.lean` (`W_deriv`, `under_mono`, `over_mono`, `exists_sol`, `underAll_mono`, `overAll_mono`, `no_double_zero`, `pos_of_ends`, `overAll_of_end`), `Work/Quantum/RadialSteps.lean` (`prm`, `ec`, `ec_rec`, `ec_lin`, `trun_sound`, `rec_abs`, `geom_shift`, `tail0`, `tail1`, `geom_all`, `col_sound`, `unique_from`, `step_real`, `boxStep_sound`, `stepCheck_sound`, `runD_sound`, `frobBox_sound`), `Work/Quantum/RadialCert.lean` (stated boxes `U1`–`U10`, `O1`–`O10`, checks `u1`–`u10`, `o1`–`o10`, `chain_U`, `chain_O`, `underAll_a`, `overAll_b`, the freeze theorem); emulation and generator: `runs/2026-12-02T0228Z/scripts/` (`profile.py`, `emul.py`, `emul2.py`, `emul3.py`, `emul4.py`, `gen_cert.py`).

## H₂⁺ promoted to Checked (run 2026-12-02T1028Z)
- Files: run README, section What we did; LEDGER.
- `Checked/Quantum/H2Plus.lean`, `Checked/Quantum/` (twenty modules), `Checked/Trust/SecondReadingH2Plus.lean`, `Work/Quantum/H2PlusBlindBClosed.lean`.

## H₂⁺ reader B's reading proved (run 2026-12-02T2028Z)
- `Work/Quantum/H2PlusRegular.lean` (`series_contDiffOn`, `flux_contDiffOn`, `radial_C2`, `angular_C2`, `freezeRegular_of_certificate`, `freezeRegular`, `blindB`).

## Readers' disagreements checked per statement (run 2026-12-02T1428Z)
- `Checked/Trust/Reading.lean` (documentation), `Checked/Trust/NonVacuity.lean` (`replaceConst`, `occursConst`, `projectConst`, `indirectUses`, `readingObligation`, `specNonemptyObligation`, `reading%`, `spec_nonempty%`, `reading_iff%`), `Checked/Trust/ReadingEF.lean` (`crit_iff_E/F`, `coex_iff_E/F`, `crit_E/F`, 55 readings with their `…_iff` lemmas, seven `Nonempty` theorems, controls), `scripts/trust/Claims.lean` (`blindSpecNote`).

## Hypotheses of three boundary-layer statements by open-set witnesses (run 2026-12-02T1828Z)
- `Checked/FSRev/RWallBase.lean` (`local_solY`, `exists_solY`, `PhiW`, `sideW_spec`), `Checked/FSRev/RWallStartF.lean`, `Checked/FSRev/RWallStartP.lean` (`chainW`), `Checked/FSRev/RWallAssemble.lean` (`wall_sol`), `Checked/Trust/NecessityCI.lean` (`alpha_ball`, `unscale`, `printed_start_f`, `printed_start_p`).
- `Checked/FSRev/RUpBase.lean` (`endUS`, `endUS_q0`), `Checked/FSRev/RUpInv.lean` (`up_inv`, `falls`, `pos_limit`), `Checked/FSRev/RUpTen.lean` (`chainU`), `Checked/Trust/NecessityCJ.lean` (`up_scaled`, `up_ten`); scripts and cells: `runs/2026-12-02T1828Z/scripts/`, `runs/2026-12-02T1828Z/cells/`.

## A3 readers A and B: reader alphabets in front of reader C's closures (run 2026-12-10T2028Z)
- `runs/2026-12-10T2028Z/A/eth/closure/`: `StackMachineG.lean` (`Spec`, `tm`, `outputs`, `idTM`), `ETHABBits.lean` (`bitsFixed_eq`), `ETHStrip.lean` (`stripTM_outputs`), `ETHAFront.lean` (`tmA_outputs`), `ETHBFront.lean` (`tmB_outputs`), `ETHABInst.lean`, `ETHC1Strong.lean` (`C_thm1_strong`), `ETHABCompose.lean` (`pre`, `pre_outputs`), `ETHAAssemble.lean` (`closure_A_eth`, `closure_A_thm2`, `closure_A_thm1`), `ETHBAssemble.lean` (`closure_B_*`); plan `runs/2026-12-10T2028Z/A/eth/PLAN.md`.

## O93 triangle removal: reader edge sets ↔ frozen graphs (run 2026-12-12T0028Z)
- `runs/2026-12-12T0028Z/O/triremoval/`: `TriCore.lean` (`gr`, `gr_sdiff`, `mem_triangles_gr`, `card_gr`, `step_map_gr`, `evolve_succ'`, `sum_map_toReal`, `expect_eq_of_map`), `ClosureA.lean` (`lastLawA_succ`, `expect_A`), `ClosureB.lean` (`B_integral`: Bochner integral against a PMF on ℕ pushed from a finite type), `ClosureC.lean` (`tsum_list_split`, `ex_*`, `key`, `C_expect_eq`); closures `A_/B_/C_{L2,prob,expect}`.

## O90 principal values, O152 information degradation, O123 det X ∣ p (run 2026-12-12T0228Z)
- `runs/2026-12-12T0228Z/O/trihilbert/`: `ClosurePVDense.lean` (`pv_one_var`, `pv_core`, odd-kernel cancellation, `pv_dense`, `btrunc_uniform_bound`), `ClosurePVLimit.lean` (`ae_tendsto`: Banach principle, `T_lin`, `cheb`), `ClosurePVJoint.lean` (`Bpv`, `pv_tendsto`, `pv_Lp`, `closure_A/B/C_pv`), `ClosurePVScalar.lean` (`lam_eq`, `spv`, `closure_A/C_spv`).
- `runs/2026-12-12T0228Z/O/threestate/`: `LimitCore.lean` (`Ext` leaf-extension kernel, `ext_mass`, `lik_ext`, `Gn_succ_le`, `advE_antitone`, `limitExists_general`), `ClosureLimit.lean` (six limit closures, readers A, B, C).
- `runs/2026-12-12T0228Z/O/hypercone/ClosureDetX.lean` (`detX_divides`, `pPoly_isHomogeneous`, `closure_B_cor12_exists_homogeneous`).

## A5 paper 3 Theorem C, reader G (run 2026-12-12T0428Z)
- `runs/2026-12-12T0428Z/A/lat3/G3/`: `Defs.lean` (`rowsG`, `samplesG`, `zQ`, `encSecretZ`), `Inv.lean` (`inversion_congr`, `fracVec_samplesG`, `den_dvd_two_pow_length`), `Parse.lean` (`fp_readerG`), `Prob.lean` (`failProb_eq`: reader G's failure probability as `Bridge3.failA`), `Sivp.lean` (`sivp_G`), `Assembly.lean` (`thmC_G`), `ClosureThmCG.lean` (`A5Lat3GThmC.closure_G_thm_C`); build `g3_build.py` (`COMMITTED=1`), `qcheck.sh`.


## O172 p-adic Schanuel (run 2026-12-16T0627Z)
- `runs/2026-12-16T0627Z/O/padicschanuel/closure/Closure.lean`: `exp_eq_tsum` (Mathlib's `NormedSpace.exp` on ℂ_p is the tsum of z^j/j! at every point), `exp_eq_A/B/C`, `memD_A/B/C`, `field_A/B/C`, `omega_A/B/C`; `algIndep_of_trdeg` (in a field Ω of characteristic 0: K = ℚ(S ∪ range e), S algebraic over ℚ, n ≤ trdeg_ℚ K ⇒ e : Fin n → Ω algebraically independent; via `IntermediateField.lift_injective`, `isAlgebraic_adjoin`, `isAlgebraic_adjoin_iff_top`, `isTranscendenceBasis_of_lift_le_trdeg_of_finite`), reusable for any 'algebraic inputs drop out of a trdeg bound' closure; closures `trdeg_closes/of_*`, `rank_closes/of_*`, `lindemann_closes_*`.

## O173 complex differential independence (run 2026-12-16T0627Z)
- `runs/2026-12-16T0627Z/O/schanueldiff/closure/Closure.lean`: `rank_reindex` (a statement over every finite index type from its `Fin n` case, by `Finite.exists_equiv_fin` and `Surjective.range_comp`), `derOfFun` (an additive Leibniz function `ℂ → ℂ` as a `Derivation ℚ ℂ ℂ`, via `map_rat_smul`), closures `rank_closes/of_*`, `realization_closes/of_*`.

## O46 sieve, O59 heights, O171 Gross–Kuz'min, O174 Hecke/Artin (run 2026-12-16T0827Z)
- `runs/2026-12-16T0827Z/O/cov7/closure/Sieve.lean`: `assoc_or_assoc_star` (irreducible Gaussian integers of the same prime norm are associated up to conjugation), `avoid_iff`, `dist_eq_sqrt` (`dist` in ℂ of Gaussian integers = √N), `mkSieve` (a `SplitSieve` from any finite set of primes ≡ 1 mod 4). `Height.lean`: constructor-by-constructor translations of generalized regular expressions.
- `runs/2026-12-16T0827Z/O/gk/`: `GKConverse.lean` (p-units of `adjoin (𝓞 F) {p⁻¹}` ↔ valuation p-units; `frozen_sum_eq`), `GKForward.lean` (`localNormLog_rat`: ∑ over embeddings inducing v of log σ(u) ∈ ℚ_p, via `PPlace.extensionEquiv`; `log_prod`; `ofHom_eq_iff_induces`), `GKAC.lean` (`placeEquiv`: embedding classes under equal norms ≃ primes above p; universe change by isomorphism invariance).
- `runs/2026-12-16T0827Z/O/heckeartin/closure/`: `ArtinUniv.lean` (`frozen_univ`: small models of number fields and representations in `Type`, transport of primes, norms, Frobenius, inertia, determinants, Euler products), `Artin.lean` (`det_proj`: det(1 − tρ(σ)P) on V = det on V^I), `Hecke.lean` (identity theorem for meromorphic functions to equate orders; Mathlib's `IdeleGroup.ofAdicCompletion` = the frozen `ideleSingle` by `rfl`).

## O174 Hecke at every universe (run 2026-12-16T1027Z)
- `runs/2026-12-16T1027Z/O/heckeuniv/HeckeUniv.lean`: `valuation_hsMap` (valuations along a ring isomorphism of number fields), `loc`/`loc_val`/`loc_symm_loc` (completions at finite places along it), `uc_of_val` (a surjective valuation-preserving ring hom is uniformly continuous), `infMap`, `finMap`, `adeleMap` (continuous adèle ring map, `adeleMap_algebraMap`, `adeleMap_ofAdic`), `smallChar`, `smallModel_of_equiv`, `smallModel_all`. Reusable for any idelic statement whose universe must be lowered.
- `runs/2026-12-16T1027Z/O/heckeuniv/RayClass.lean`: `chiTilde` (a ray class character on divisors coprime to the modulus), `chiTilde_idealDiv`, `exists_denominator`, `mem_modulus_of_val`, `ideleDiv`, `rayS`/`rayU` (`rayU_open`), `exists_simul_approx` (one place at a time, then glued), `exists_sign_approx`, `ray_approx` (weak approximation at finitely many finite and real places), `psi`, `rayClassBridge`, `rayClassBridgeU`.

## O175 curve periods (run 2026-12-16T1227Z)
- `runs/2026-12-16T1227Z/O/curveperiods/closure/ApproxA.lean`: `iterRev_eq` (reader A's reversed-word recursion = the frozen `iteratedIntegral` of singleton letters), `F_le` (reader A's F ≤ frozen `curvePeriodField`), `key` (for irrational x and every μ: infinitely many reduced rationals with |x − r| < den^(−μ) ⇔ frequently in n some m with x ≠ m/n, |x − m/n| < n^(−μ)), `finite_den_lt`, `irr_closes_A`, `poly_closes_A`, `sim_closes_A`.
- `.../closure/SubspaceA.lean`: `iterRev_eq`, `F_le` (copy: the two challenges declare the same names), `norm_eq_intSupNorm`, `subint_closes_A`.
- `.../closure/Chart.lean`: `minor`, `chartIdeal`, `Chart`, `jacobiMatrix_eq`, `jacobiMatrix_det` (minor²), `chartPresentation` (a `SubmersivePresentation`), `chart_smooth`, `chart_rank` (rankAtStalk Ω = 1).
- `.../closure/SingleChartB.lean`: `exists_lift`/`liftP` (ℂ-polynomials with algebraic coefficients come from ℚ̄), `differentiableAt_of_notMem`, `sorted_pieces`, `homAt`/`c` (the chart point (γ s, 1/minor) clamped to [0,1]), `c_contDiffOn`, `c_alg`, `integrand_eq`, `iterInt_eq`, `period_mem_of_chart`.
- `.../closure/Chen.lean`: `J` (the frozen recursion with base point a), `J_cont`, `J_cont_ii`, `J_concat`, `J_concat_ii` (Chen), `reparam`, `J_affine_gen`, `J_affine`, `J_reflect`, `J_reflect_zero` (detours cancel).
- `runs/2026-12-16T1427Z/O/curveperiods/closure/AlgPoint.lean`: `derivation_aeval` (chain rule for a derivation through `aeval`), `isAlgebraic_of_jacobian_ne_zero` (nonsingular solutions of a square system over K are algebraic over K).
- `.../closure/Local.lean`: `minorAt`, `continuous_minorAt`, `isAlgebraic_of_minor`, the local graph (inverse function theorem, `…_local_graph`) and its parametrization (identity theorem, `…_local_param`), `exists_alg_path` (C¹ path inside reader B's curve to a nearby algebraic point).
- `.../closure/Cover.lean`: `exists_minor` (rank N−1 ⇒ nonzero (N−1)-minor leaving out one column), `exists_partition` (Lebesgue partition of [0,1]).
- `.../closure/Words.lean`: `conv` (product of word series), `conv_assoc`, `telescope`, `telescope_one`, `S`, `S_chen`, `S_cuts`, `S_reflect`.
- `.../closure/PathsBase.lean`, `PathsConc.lean`: `ell` (letters truncated to [0,1]), `ell_ii`, `iterInt_eq_S`, `restr`, `S_restr`, `const`, `S_const`, `rev`, `conc3`, `S_conc3`, `S_rev_cancel`.
- `.../closure/AssemblyB.lean`: `period_mem`, `F_le` (reader B's F ≤ frozen F); `AssemblyBSub.lean`, `SingleChartBSub.lean`: copies against `CurvePeriodSubspace`.
- `.../closure/ApproxB.lean`: `irr_closes_B`, `poly_closes_B`, `sim_closes_B`; `SubspaceB.lean`: `subint_closes_B` (conditional on `abv_eq_norm_embedding`).
- `runs/2026-12-16T1627Z/O/curveperiods/closure/GenB.lean`: the `_g` copies of the local parametrization and of `exists_alg_path`, `period_mem_of_chart_g`, `period_mem_g` (the B route with algebraic coefficients, rank N−1 on the zero set and `AccPt` only along the path); `GenBSub.lean`: copy against `CurvePeriodSubspace`.
- `.../Dichotomy.lean`: a copy of the local parametrization keeping the graph's uniqueness (`…_param_u`), `eventually_accPt` (near an accumulation point the zero set has only accumulation points), `eventually_eq_of_not_accPt`, `path_dichotomy` (a path is constant or runs through accumulation points only).
- `.../CBridge.lean`: `toB` (a sum of f dg rewritten as a sum of coefficient times dx), `toB_alg`, `pull_eq`, `iterAux_eq` (reader C's iterated integrals = reader B's, off the finite break set), `continuousOn_of_pieces`, `isPiecewiseC1`, `iteratedIntegral_const`, `fieldF_le` (reader C's F ≤ frozen F); `CBridgeSub.lean`: copy against `CurvePeriodSubspace`.
- `.../ApproxC.lean`: `goodApprox_eq` (coprime pairs = reduced rationals), `irr_closes_C`, `poly_closes_C`, `sim_closes_C`; `SubspaceC.lean`: `subint_closes_C`.
- `.../AbvEmbed.lean`: `abv_unique`, `abv_eq_norm_embedding` (every absolute value on ℚ̄ extending |·|_p is ‖ι(·)‖ for an embedding ι : ℚ̄ → `PadicAlgCl p`; completion at v, spectral norm uniqueness); `SubspaceB2.lean`: `subint_closes_B` unconditional.
- Closed since: both F inclusions (runs 1427Z, 1627Z) and claim 5 (run 1827Z, below).
- `runs/2026-12-16T1827Z/O/curveperiods/closure/ProjBUniv.lean`: `ReadingSigma` (reader B's projective statement with free embeddings at the infinite places), `reading_of_sigma`, `infEquiv`/`finEquiv` (places along `K ≃+* K'`), `finrank_eq_of_equiv`, `comapE`, `relHeight_e`, `absHeight_e`, `sigma_of_equiv`, `sigma_univ`; `ProjB.lean` (this run's copy): `proj_closes_B0` now gives `ReadingSigma` for `K : Type`.
- `.../LocalA.lean`: `ofHom_val_eq` (OpenAI's `PPlace.ofHom` of an inducing embedding is the place), `induces_prime`, `induces_norm`, `induces_deg` (local degree e·f through `PPlace.finrank`); `.../HeightA.lean`: `inner_eq_mulHeight`, `height_eq_rpow`, `logHeight_eq`, `height_eq_exp`, `one_le_height`, `height_one_finite` (Northcott for height-one points); `.../ProjA.lean`: `transport` (cast along an equality of primes), `proj_closes_A`.
- `.../RefuteC5.lean`: `exists_deg_ge_two` (a ramified place of a quadratic field), `exists_two_embeddings` (`card_fiber`), `localDeg_eq`, `finAbs_eq_adicAbv`, `finAbs_eq_norm_pow`, `inf_prod`, `fin_factor`, `fin_sup`, `height_xk`, `key_ineq`, `refute_of_quadratic`, `reading_C5_false` (reader C's claim 5 is false).

## O167, family 383: Lang's geometric conjecture (run 2026-12-16T2027Z)
- `runs/2026-12-16T2027Z/O/lang/{A,B,C}/reading.lean`: blind readings (`IsProj`, `GenType` brief-fixed parameters).
- `.../closure/Pinned.lean`: `pinned_A/B/C` (each reader's theorem at the library's `Projective` and `GeneralType · ∅`, by `type_of%`).
- `.../closure/Closure.lean`: `lang_of_setup` (`E π ∅ = exceptionalUnion π ∅` over an algebraically closed field by `PairFacts.geometric` on the identity square; closed and proper), `generalType_genuine` (the log canonical bundle behind `GeneralType` is genuine, `LogFacts.canonical`), `locus_iff`, `one_le_iff_pos'`, `closure_A/B/C`.
- `.../closure/Final.lean`: `final_A/B/C`, `generalType_genuine_final` from `geometric_and_arithmetic_setup` (CI).

## O36, family 156: Borsuk counterexamples in every dimension d ≥ 9 (run 2026-12-16T2227Z)
- `runs/2026-12-16T2227Z/O/borsukhigh/{A,B,C}/reading.lean`: blind readings of Corollary cor:higher-dimensions.
- `closure/Higher.lean`: `quarter`, `phi_quarter`, `dist_quarter_sq` (Y centred at 0, radius² 3/4); `emb`, `w` (new points (0, e_j + c·𝟙), s c² + 2c = 1/4); `Z_compact`, `Z_ediam`, `Z_no_cover` (from `Y_no_cover`); `higher`; `closure_HA/HB/HC`. On line O-borsuk; CI 49923833480 PASSED, coverage 11/11.

## O123, family 095: det X divides p, a second proof (run 2026-12-16T2227Z; the first is `runs/2026-12-12T0228Z/O/hypercone/ClosureDetX.lean`)
- `runs/2026-12-16T2227Z/O/hypercone/DetXDiv.lean`: `det_PhiQ`, `jacobi`, `detX_dvd`. `ClosureB12.lean`: `closure_B_cor12_exists_homogeneous`. On line O-hypercone (49930430055).

## O123, family 095: `SameCone`, Corollary 1.2 and the abstract (run 2026-12-17T0027Z)
- `runs/2026-12-17T0027Z/O/hypercone/SameCone.lean` (module `Closure.HyperconeSameCone`, line O-hypercone):
  `qMatrix_psd` (principal minors; `cyclic_cubic_nonneg`, `quadratic_*_nonneg` copied from OpenAI's `FormPositive.lean`),
  `exists_qMatrix_eq` (Q(y) = RᵀR), `phiQ`, `Gm`, `phi_eq_sum` (Φ_y(M) = Σ Gᵢ M Gᵢᵀ); `Bm`, `Hm`, `BtDB`, `Hm_isHermitian`,
  `sub_Hm`, `det_sub_Hm` (Schur); `eval_restrictLine`, `linePt`, `Xof_linePt`, `Zof_linePt`, `yof_linePt`, `phi_neg`,
  `phi_smul`, `eval_q`, `restrictLine_q_eq_charpoly` (q(te − x) = charpoly H(x)); `testVec_quad`, `psd_of_mem_hypCone`;
  `sameCone`; `closure_A_cor_1_2`, `closure_B_cor12_same_cone`, `closure_B_cor12_not_spectrahedral`; transports
  `restrictLine_rename`, `isHyperbolicA_rename`, `notSpecA_rename`, `rootPoly_rename`, `isHyperbolicB_rename`,
  `notSpecB_rename`, `closure_A_abstract`, `closure_B_abstract`; reader C: `wA`, `qA`, `qC`, `qC_*`, `mem_HypCone_iff'`,
  `HypCone_qC`, `closure_C_cor1_2`, `closure_C_abstract`. CI 49947600235 PASSED, coverage 28/28.

## O52, family 252: Malcev's theorem, non-linearity and reader C (run 2026-12-17T0227Z)
- `runs/2026-12-17T0227Z/O/hyperbolic/Malcev.lean` (module `Closure.HyperbolicMalcev`, line O-hyperbolic): `int_isJacobsonRing`
  (Mathlib has no instance), `finite_of_moduleFinite_int` (a field finite over ℤ is finite), `exists_maximal_finite`
  (Jacobson + Zariski's lemma), `residuallyFinite_of_injective` (Malcev: f.g. subgroup of `GL_n(K)` is residually finite).
- `ClosureLinear.lean` (module `Closure.HyperbolicLinear`): `fg_of_hyp`, `not_linear`, `A_notLinear`, `B_nonlinear_false`;
  reader C: `word_of_walk`, `dW_le_length`, `dW_le_dist`, `adj_of_dW_one`, `geo_of_C`, `C_hyp`, `C_thm`. CI 49962433407 PASSED,
  leanchecker 4/4, Lean gate 3/5 (the other two are B's refuted readings).

## O127, family 023: power cancellation and the rational-prime asymptotic (run 2026-12-17T0227Z)
- Every module imports OpenAI's library (`CubicGram`, `CubicMoment.Estimates.PrimaryPrimePNTProof*`), so each is checked in
  its own coverage environment without the challenge; the frozen theorems resolve to the solution's (`CubicThetaMains`).
- `runs/2026-12-17T0227Z/O/gausssum/Power.lean` (`Closure.GaussSumPower`): the reader-A bridges of
  `runs/2026-12-03T0028Z/O/gausssum/closure/Closure.lean` repeated; `unitOf`, `gauss_cube` (library `gaussAtPrime_cube`),
  `gauss_zpow_one`, `gauss_zpow_two`, `cutoff_mul`, `cutoff_star_mul`, `power_cancellation`, `A_power_of`,
  `closure_A_reading_power_cancellation`.
- `KummerCube.lean` (`Closure.GaussSumKummer`, Mathlib only): `card_cube_eq` (#{x³ = y} = 1 + χ(y) + χ(y)² by a counting
  squeeze), `sum_cube` (Σ ψ(x³) = g(χ, ψ) + g(χ², ψ)).
- `RationalPair.lean` (`Closure.GaussSumRationalPair`): `star_gaussSum` (conj g(χ) = g(χ²)), `pair_sum`
  (√N(π) (G(π) + G(π̄)) = Σ_v ψ(v³)).
- `RationalKummer.lean` (`Closure.GaussSumRationalKummer`): `dvd_int_iff`, `exists_trace`, `phase_int`, `not_dvd_conj`,
  `symbol_conj_eq_one` (χ_π(π̄) = 1 from `cubic_reciprocity_conjugate`, `cubicSymbolAtPrime_conjugate`),
  `residue_sum_eq_kummer` (Σ_v ψ(v³) = S_p at prime norm p).
- `RationalSum.lean` (`Closure.GaussSumRationalSum`): `ratPrimes`, `pair_kummer`, `fiber_sum`, `split`, `rest_bound`.
- `RationalClosure.lean` (`Closure.GaussSumRationalA`): `sqrt_isLittleO`, `cStar_pos`, `rational_main`, `rational_equiv`,
  `A_rational_of`, `B_rational_of`, `C_rational_of` and the three `closure_*` theorems.

## O62, family 288: readers B's and C's Corollary 1.3 for every admissible constant (run 2026-12-17T0427Z)
- `runs/2026-12-17T0427Z/O/kadison/ClosureBC.lean` (module `Closure.KadisonBCCor`, line O-kadison; imports the solution
  module `OAI.Analysis.KadisonSimilarity.UnconditionalSimilarity`, so the library names resolve): `mo_apply`,
  `amp_apply`, `comm_le_scalar`, `scalar_nonneg`, `commutator_zero_dim`; reader B: `B_gP_le_scalar`, `B_amplify_eq`,
  `B_diagAmp_eq`, `B_estimate` (admissibility ⇒ library `CommutatorEstimate Q C` for every `Q`), `B_alphaM_eq`,
  `closure_B_cor_1_3`; reader C: `toVNA`, `C_isUnitalVN`, `C_gP_le_scalar`, `C_l2norm_eq`, `C_opNormH_eq`,
  `C_matAct_eq`, `C_comm_eq`, `C_estimate`, `C_alphaM_eq`, `closure_C_cor_1_3` (at `.{u, u}` only: reader C's
  reading has two universe parameters). Library theorems used: `hyperreflexivity_of_spectralSteps_and_arveson`,
  `spectralStepApproximation`, `arvesonDistanceFormula`. `C ≥ 0`: `Closure.KadisonBCNonneg` (run 0227Z).
- `runs/2026-12-17T0427Z/O/sepquot/ChUniv.lean`: `ch_univ` (CH at universe u ↔ CH at universe 0), for O31 reader C.
- Gate: `scripts/external/fun_keys.lean` `univSplit`, report `UNIVSPLIT`; control `scripts/external/fun_keys_control.lean`.

## External-test infrastructure: lines the Lean kernel cannot check on the runner (run 2026-12-17T0627Z)
- `validation/kernel_heavy.txt`: five lines (O-fourexp, O-cfourexp, O-padicschanuel, O-schdiff, O-schanuel) whose closure holds OpenAI modules the official kernel cannot check in 16 GB + 24 GB swap (more than 34 GB for single declarations, first `Period.openView`); evidence and method in `runs/2026-12-17T0627Z/kernel/README.md` (`kprobe.sh`). `dispatch.sh` refuses them (KERNEL_HEAVY_OK=1 overrides); `stale_verdicts.py` lists them apart.
- `scripts/external/kernel_skip_control.sh`: planted control for a build with the Lean kernel skipped (Lean kernel rejects, skipped build accepts, nanoda must reject), for the labeled one-kernel route (STATE next step).
- O127 DONE (statement level): O-gausssum 49967088059, leanchecker 20/20, COVERAGE 17/17.

## O94 and O50 closures; leanchecker shard re-runs (run 2026-12-17T1227Z)
- `runs/2026-12-17T1227Z/O/heilbronn/Max.lean` (`Closure.HeilbronnMax`, line O-heilbronn): `idxTriples`, `g`, `g_continuous`, `DeltaP_image`, `value_eq_g`, `exists_value`, `exists_greatest`, `max_exists_A`, `isLeast_B`, `set_B_eq`, `isDeltaNum_Delta`, `delta_exists_B`, `A_of_B`, `almost_false_B`, `almost_fails_at_half_B`.
- `runs/2026-12-17T1227Z/O/propeller/Sharp.lean` (`Closure.PropellerSharp`, line O-propeller): `absArg_le_iff`, `absArg_lt_iff` (|arg z| ≤ / < π/3 ↔ |im z| ≤ / < √3 re z), `cell0_iff`, `cell1_iff`, `cell2_iff`, `lineSet_null`, `ae_off`, `frozen_mem`, `A_mem`, `A_ae`, `A_partition`, `sharp_A`, `idxB`, `B_real`, `B_mem`, `tau`, `tau_val`, `perm_iff`, `B_ae`, `B_partition`, `sharp_B`. `RefuteC.lean` (`Closure.PropellerRefuteC`): `sectorCell_indep`, `ball_sub_S`, `S_pos`, `refute_C_sharp`.
- `scripts/external/replay.sh` `lc_run` (process group), `lc_watchdog` (live count); `scripts/external/lc_run_test.sh`; `external.yml` inputs `lc_from_run`, `lc_only_shards`, `run-name`; `scripts/external/replay_status.py` (shard-only runs credited to their source run).


## Leanchecker second attempts: stop the first attempt's whole step (run 2026-12-17T1427Z)
- `scripts/external/stop_step_tree.sh` (kill every process of the earlier step's cgroup `replay-build`, then by name incl. `replay.sh`; exit 1 unless 5 s quiet), `scripts/external/stop_step_tree_test.sh` (orphaned fake `replay.sh`; control: old by-name kill); `external.yml` leanchecker second attempt and replay-job stop step call it; `scripts/external/lc_run_test.sh` counts its own fakes.

## O140 well-posedness closures (run 2026-12-17T1627Z)
- `runs/2026-12-17T1627Z/O/elasticity/WellPosedA.lean` (`Closure.ElasticityWellPosedA`, line O-elasticity): `colA`, `colA_apply`, `expand`, `memLp_smul_vec`, `memLp_of_coords`, `memLp_colA`, `ambA`, `derAmb`, `ambA_fst`, `derAmb_ambA`, `frob_stress_eq`, `energyPairing_congr`, `energyL_eq_pairing`, `coeffs_Linf`, `coercive`, `testJet_field`, `field_testJet`, `B_weak`, `norm_lt_of_lintegral`, `ambA_mem_closure`, `integrable_mul_test`, `isH1_add`, `isH10_congr`, `zero_mem_H1`, `coercive_zero`, `ambA_sub`, `ambA_congr`, `closure_A_exists_unique`, `closure_A_pairing_indep`.
- `runs/2026-12-17T1627Z/O/elasticity/WellPosedB.lean` (`Closure.ElasticityWellPosedB`): `trU`, `trG`, `trU_apply`, `trG_apply`, `memLp_trU`, `memLp_trG`, `ambB`, `ambE`, `derAmb_ambB`, `ambB_fst`, `ambB_sub`, `ambB_mem_closure`, `closureTest_congr`, `closureTest_of_zeroTrace`, `derB_eB`, `Bform_eq_pairing`, `energyL_congr_left`, `B_weakB`, `integrable_mul_testB`, `addB`, `closure_B_exists_unique`.
- `scripts/external/done_audit.py` flag NOTDONE-NOGATE; `scripts/external/who_closes.sh` message fix.
- `runs/2026-12-17T1627Z/O/isometric/OpensBridge.lean` (`Closure.IsometricBridge`, line O-isometric): `contMDiff_restrict`, `mfderiv_restrict`, `ext`, `ext_of_mem`, `ext_smooth`, `frozen_fderiv`; `Closure.lean` (`Closure.Isometric`): `transport`, `posForm`, `symm_of_posDef`, `eP`, `eP_square`, `eP_symm_sum`, `closure_B_readingTheoremA`, `eA`, `eA_square`, `eA_symm_sum`, `eA_symm_sumC`, `closure_A_reading_theoremA`, `eT`, `inner_eT`, `C_to_frozen`, `closure_C_reading_theorem_A`.

## O125 Corollary 1.2, reader A (run 2026-12-17T1827Z)
- `runs/2026-12-17T1827Z/O/conductivity/GlueA.lean` (`Closure.ConductivityGlueA`, line O-conductivity): `test_zero_outside`, `fderiv_zero_outside`, `gradient_zero_outside`, `inner_gradient`, `test_mono`, `continuous_fderiv_apply`, `continuous_gradient`, `hasCompactSupport_gradient`, `ibp_test`, `memLp_test`, `memLp_gradient_test`, `memLp_fderiv_test`, `integrable_inner_of_memLp`, `integrable_mul_of_memLp`, `abs_integral_mul_le`, `tendsto_integral_mul`, `isH1_restrict`, `eLpNorm_indicator_restrict`, `memLp_indicator_restrict`, `isH10_indicator`.
- `GlueA2.lean` (`Closure.ConductivityGlueA2`): `test_add`, `test_neg`, `gradient_add_test`, `gradient_neg_fn`, `isWeakGrad_add`, `isWeakGrad_neg`, `isH1_add`, `isH1_neg`, `tendsto_eLpNorm_add`, `isH10_add`, `isH10_neg`, `isH10_zero`, `isH10_congr`, `integrable_energy`, `energy_sub_left`.
- `GlueA3.lean` (`Closure.ConductivityGlueA3`): `GoodOn`, `setIntegral_indicator_of_subset`, `isConductivity_mono`, `sameDtoN_of_glue`.
- `BallA.lean` (`Closure.ConductivityBallA`): `meas_eq`, `gradient_add'`, `gradient_smul'`, `smoothJet_add`, `smoothJet_smul`, `span_subset`, `zeroTrace_seq`, `jet_of_Lp`, `eLpNorm_fst_le`, `eLpNorm_snd_le`, `memLp_fst`, `memLp_wgJ`; `BallA2.lean` (`Closure.ConductivityBallA2`): `isWeakGrad_of_tendsto`, `wg_coord`, `goodOn_ball`.
- `Scale.lean` (`Closure.ConductivityScale`): `aff`, `affH`, `affH_apply`, `aff_inv`, `inv_aff`, `me`, `jac`, `jac_ne_zero`, `jac_ne_top`, `map_vol`, `map_restrict`, `integral_comp`, `eLpNorm_comp`, `memLp_comp`, `tendsto_comp`, `contDiff_aff`, `hasFDerivAt_aff`, `fderiv_comp_aff`, `gradient_comp_aff`, `test_comp`; `Scale2.lean` (`Closure.ConductivityScale2`): `preimage_inv`, `meas_pre`, `isH1_comp`, `isH10_comp`, `energy_comp`, `goodOn_comp`.
- `CorA.lean` (`Closure.ConductivityCorA`): `goodOn_congr`, `P`, `pre_ball`; `CorA2.lean` (`Closure.ConductivityCorA2`): `c_le_one_le_C`, `closure_A_reading_cor_1_2`.

## O125 Corollary 1.2, reader C (run 2026-12-17T2027Z)
- `runs/2026-12-17T2027Z/O/conductivity/CorC.lean` (`Closure.ConductivityCorC`, line O-conductivity): `localized_open`.
- `CorC2.lean` (`Closure.ConductivityCorC2`): `T`, `T_apply`, `T_sub`, `memLp_T`, `memLp_coord`, `clm_eq_sum`, `inner_T_left`, `testC_of_A`, `testA_of_C`, `isWeakGrad_of_C`, `isH1_of_C`, `hasWeakGrad_sub`, `coord_ae_eq`, `tendsto_eLpNorm_of_integral_sq'`, `tendsto_of_le_integral`, `isH10_A_of_C`, `isWeakSolution_A_of_C`, `sameDN_of_sameDtoN`, `closure_C_reading_cor1_2`.

## O51 Theorem 1.1, reader C (run 2026-12-17T2027Z)
- `runs/2026-12-17T2027Z/O/superstring/GlueC.lean` (`Closure.SuperstringGlueC`, line O-superstring): `symOf`, `valOf`, `valOf_symOf`, `encI`, `decW`, `decW_map_symOf`, `TransIn`, `TransOut`, `superstring_transfer`, `opt_le`, `closure_C_of_trans`.
- `TransInC.lean` (`Closure.SuperstringTransInC`): `QI`, the step function and `finI`, `PE`, `encodeList_eq`, `encodeSymbol_eq`, `run_hdr`, `run_bits`, `run_sym`, `run_tail`, `run_word`, `run_inst`, the output-length bounds, `finI_len`, `transIn`.
- `TransOutC.lean` (`Closure.SuperstringTransOutC`): `bits_eq_nil`, `bits_valOf`, `rep_cons`, `PE_length`, `QO`, `soSpec`, `so_bits`, `stripEnd`, `so_strip`, `so_xfer`, `so_out`, `so_flush`, `so_sym`, `so_word`, `computableEnc`, `upd5_0`, `upd5_4`, `encodeWord_eq`, `transOut`.
- `CloseC.lean` (`Closure.SuperstringCloseC`): `closure_C_reading_superstring`.

## General tool: letter transducers over finite alphabets (run 2026-12-17T2227Z)
- `runs/2026-12-17T2227Z/tm2/AlphaTransducer.lean` (`Closure.AlphaTransducer`, line O-superstring): `StackMachineD.Spec`, `Cfg`, `popS`, `step`, `Runs`, `Runs.trans`, `Runs.single`, `pushList`, `pushAll`, `stepAux_pushList`, `stepAux_pushAll`, `body`, `chain`, `stepAux_chain_some`, `stepAux_chain_none`, `prog`, `emb`, `stepAux_body`, `tm2_step`, `iter_none`, `tm2_iter`, `tm`, `init_eq`, `halt_eq`, `computable`; `TM2Reencode.reencode`; `LetterTransducer.runT`, `runT_length_le`, `Stk`, the stack alphabet family, `stks`, `onBuf`, `onOut`, `spec`, `upd_inp`, `upd_buf`, `step_read`, `step_end`, `step_flush`, `step_stop`, `read_runs`, `flush_runs`, `init_stks`, `halt_stks`, `machine`.

## O51 Theorem 1.1, readers A and B (run 2026-12-17T2227Z)
- `runs/2026-12-17T2227Z/O/superstring/CloseAB.lean` (`Closure.SuperstringAB`, line O-superstring): `encodeList_eq`, `encodeSymbol_eq`, `encodeWord_eq`, `encodeInstance_cons`, `canonAux`, `canonAux_encodePosNum`, `canonAux_false_encodeNat`, `encode_decode_canon`, `decodeNat_of_ne_nil`, `encodeNat_numPos`, `encodeNat_decodeNat_canon`, `encodeNat_decodeNat_canon_false`, `superstring_transfer`, `opt_le_of`; `A.Q`, `A.δ` (with its two step helpers for the symbol and word states), `A.fin`, `A.run_sym`, `A.run_word_sym`, `A.run_word_str`, `A.run_s0_cons`, `A.encI`, `A.run_input`, `A.P`, `A.γ`, `A.gfin`, `A.out_sym`, `A.dec`, `A.dec_encodeNat`, `A.encodeSymbol_dec`, `A.out_word`, `A.machIn`, `A.machOut`, `A.closure_A_reading`; `B.Q`, `B.δ`, `B.fin`, `B.symB`, `B.symB_ne_nil`, `B.run_bits`, `B.run_ws`, `B.run_tail`, `B.flatten_intersperse`, `B.run_str`, `B.encI`, `B.run_input`, `B.P`, `B.γ`, `B.gfin`, `B.out_sym`, `B.dec`, `B.canonAux_true_ne_nil`, `B.dec_symB`, `B.dec_succ`, `B.encodeSymbol_dec`, `B.out_tail`, `B.out_word`, `B.machIn`, `B.machOut`, `B.closure_B_reading`.
- `SorryWalkAB.lean` (check file): sorry sources with a planted control.

## O27 reader B, compact Banach reading (run 2026-12-17T2227Z)
- `runs/2026-12-17T2227Z/O/doubling/ClosureB.lean` (`Closure.DoublingB`, line O-doubling): `closed_of_open`, `B_banach`, `B_thm_sq`.

## General tool: closure of an open-ball doubling set (run 2026-12-18T0027Z)
- `runs/2026-12-18T0027Z/O/doubling/ClosureB2.lean` (`Closure.DoublingB2`, line O-doubling): `OpenDoubling`, `cover_iter`, `totallyBounded_ball`, `isCompact_closure_ball`, `approx_cover`, `closure_closedDoubling` (complete metric space; closure of an open-ball Λ-doubling set is closed-ball Λ-doubling), `B_thm` (O27 reader B's Hilbert reading from the frozen `DoublingHilbert.main`).

## O83 flat-jet corollary (run 2026-12-18T0027Z)
- Readings `runs/2026-12-18T0027Z/O/flatjet/{A,B,C}/reading.lean`; `referee/CTrivial.lean` (`C_abstract_trivial`); closure plan `PLAN.md` (jet lemma for the warped factor; OpenAI's `assembledPatchTensor_all_jets_zero_at_origin`, `initialCurvature_all_jets_zero`).

## General tools: smooth calculus for flat jets (run 2026-12-18T0227Z)
- `runs/2026-12-18T0227Z/O/flatjet/closure/SymmIter.lean`: `iteratedFDeriv_apply_eval`, `iteratedFDeriv_comp_perm_of_contDiffOn` (symmetry of the n-th derivative of a map C^∞ on an open set over ℝ; Mathlib has analytic or n = 2 only).
- `JetFlat.lean`: `iteratedFDeriv_succ_succ_eq`, `jet_flat_of_line`, `jet_flat_warped`. `SliceFlat.lean`: `flat_dir`, `flat_comp_equiv`, `sliceX_eq`, `sliceY_eq`, `sliceX_congr`, `sliceY_congr`, `iterate_good`, `slice_jets_zero`.
- All at OpenAI's pin and ours (SymmIter), standard axioms; line O-isometric-flatjet.

## O83 flat-jet corollary, closures (run 2026-12-18T0227Z)
- `MetricFlat.lean`: `f_sub_one_flat`, `patch_entry_flat`, `counterexampleMetric_entry_flat` (OpenAI's library: `prescribedFactor_initial`, `prescribedFactor_secondPartial`, `prescribedFactor_contDiffOn`, `initialCurvature_all_jets_zero`, `assembledPatchTensor_all_jets_zero_at_origin`).
- `ReaderJets.lean`: `A_jet`, `B_jet`, `C_jet`. `Closure.lean`: `closure_A_flatJet`, `closure_B_flatJet`, `closure_B_theoremA`, `closure_C_cor_flat_jet`, `closure_C_theoremA`, `closure_C_abstract`. Replay 50213529733: PASSED, COVERAGE 6/6.

## O157 dynamics claims from OpenAI's library (run 2026-12-18T0427Z)
- `runs/2026-12-18T0427Z/O/heisenberg/DynLib.lean` (`Closure.HL.DynLib`): `eventually_subset_of_exhaust` (general tool), `dynConv_lib` (frozen `DynamicsConverges d ℓ` for every d, ℓ from `OAI.Heisenberg.dynamics_tendsto_exhausting`), `A_dyn_of_lib`, `A_reading_dynamics_lib`, `B_dyn_of_lib`, `B_reading_dynamics_lib`, `C_dyn_of_lib`, `C_reading_dynamics_lib` (with `dynamics_continuous` for A's continuity).
- Bridges re-targeted at the library: `runs/2026-12-18T0227Z/O/heisenberg/lib/` (A, B stack), `runs/2026-12-18T0427Z/O/heisenberg/libC/` (C stack: `HCompareC`, `HDynC`, `HDynAutC`, `HModelC`, `ClosureC`). At the pin, standard axioms, local COVERAGE 8/8; line O-heisenberg-lib.

## General tools: weak Dirichlet existence on bounded sets (run 2026-12-18T0627Z)
- `runs/2026-12-18T0627Z/O/conductivityB/ExistB.lean` (`Closure.ConductivityExistB`): `poincare_scalar`, `poincare_test`, `toReal_eLpNorm_sq`, `poincare_eLpNorm`, `laxMilgram_subspace`, `gradSub`, `gradK`, `en`, `en_bound`.
- `ExistB2.lean`: `enCLM`, `en_coercive`, `mem_gradK`, the existence theorem of `ExistB2.lean`, **`goodOn_of_sameDtoN`**, `goodOn_self`, `sameDtoN_symm`. In reader A's notions of O125 (`ReaderA.IsH1`, `IsH10`, `energy`), any bounded `Ω ⊆ ℝ³`.

## O125 reader B's Corollary 1.2 (run 2026-12-18T0627Z)
- `CorB.lean`: `tendsto_eLpNorm_iff`, `isH10_iff`, `isWeakSolution_iff`, `sameDN_iff` (reader B ↔ A), `sameDtoN_congr_ae`, `c_le_one_le_C`. `CorB2.lean`: `closure_B_reading_cor12`. Line O-conductivity; replay 50243553714 PASSED, COVERAGE 12/12.

## O24 Corollary (run 2026-12-18T0627Z)
- `runs/2026-12-18T0627Z/O/singlefold/CorCore.lean` (general tool, `SingleFoldCor`): `K`, `K_re`, `K_not_computable`, `no_total`, `no_partial`, `F`, `eval_F_eq_zero`, `totalDegree_F_le`, `zeros_F`, `Lst`, `dec_Lst`, `prim_Lst`. `CorReaders.lean`: `corA`, `corB`, `corC`. `Cor.lean`: `TargetO.SingleFold.{A,B,C}_cor`. Line O-singlefold; replay 50245155677 PASSED, COVERAGE 6/6, leanchecker 4/4.

## O152 gap region (run 2026-12-18T0827Z)
- `runs/2026-12-18T0827Z/O/threestate/Gap.lean` (`Closure.ThreeStateGap`, imports OpenAI's `OAI.Probability.ThreeState.Main`): `SubcritReg`, `SubcritPoi` (verbatim copies of `ThreeStateClosure`'s), `InGapReg`, `InGapPoi`, `GapReg`, `GapPoi`, **`subcritReg_iff_gap`**, **`subcritPoi_iff_gap`**, `three_coloring_in_gapReg`, `three_coloring_in_gapPoi`, `gapReg_empty_two`, `gapPoi_empty_le_two`, `gapReg_nonempty`, `gapPoi_nonempty`.
- `GapClosure.lean` (`Closure.ThreeStateGapClosure`): the 16 open O152 readings from `GapReg`/`GapPoi` (`gap_A_*` 4, `gap_B_*` 6, `gap_C_*` 6), `C_reg_eq`, `C_poi_eq`, `C_poisson_weight`. Bridge copies retargeted at the library: `SupL`, `OrderedL`, `OrderedPoiL`, `LTDefsL`, `EncL`, `LiftL`, `AssembleL`. Line O-threestate-lib. At the pin, standard axioms.

## Derivations of unstated claims (run 2026-12-18T1027Z)
- `runs/2026-12-18T1027Z/O/cancellation/ClosureCor.lean` (`Closure.CancellationCor`, general tool): `quotX0`, `quotOfCoord`, **`quot_of_isCoordinate`**; `A_not_coord`, `B_not_coord`, `C_not_coord_complex`. Line O-cancellation.
- `runs/2026-12-18T1027Z/O/noncoord/ClosureLib.lean` (`Closure.NoncoordLib`, imports OpenAI's `AbhyankarSathaye.Counterexample`): `F_A/B/C`, `point_eq`, `{A,B,C}_quotient`, `{A,B,C}_gradient`. Line O-noncoord-lib.
- `runs/2026-12-18T1027Z/O/kaplansky2/ClosureGott.lean` (`Closure.Kaplansky2Gott`, general tool): `lca`, `lca_mul`, `lca_one`, `ind`, `lca_indicator`, `lca_injective_rep`, **`lca_inj_not_surj`**, `lca_eq_local`; `A_gottschalk`, `A_conjecture_false`, `B_gottschalk`, `C_gottschalk`. Line O-kaplansky2.
- `runs/2026-12-18T1027Z/O/ramsey/CircleAC.lean` (`Closure.RamseyCircleAC`, general tool): `Body`, **`body_transfer`**, `injOn_of_dist`, `norm_sq_pair`, `A_of_B`, `C_of_B`; `CircleACFrozen.lean`: `A_circle`, `C_circle`. Line O-ramsey-circle.
- `ClassAB.lean` (`Crit`, `crit_congr`, `field_eq`, `A_of_B`), `ClassC.lean` (general tool **`gcrit_map`**, `mem_iff`, `fieldEquiv`, `C_to_B`, `B_to_C`, `C_of_B`), `ClassFrozen.lean` (`A_classification`, `C_classification`). Line O-ramsey-class.
- `Trans.lean` (`Closure.RamseyTrans`): `sub_core`, `A_sub`, `B_sub`, `C_sub`. Line O-ramsey-trans.

## O21 quadratic-independence condition (run 2026-12-18T1227Z)
- `runs/2026-12-18T1227Z/O/ramseyquad/Alg.lean` (`Closure.QuadAlg`, general tool): `sng`, **`classify`** (a monomial of degree ≤ 2 is `sng α + sng β`), `Y`, `Y_eq`, `yc`, `aeval_Y`, `prod_vanish`, **`vanish_quad`** (a relation among products of fixed affine combinations kills every degree ≤ 2 polynomial).
- `runs/2026-12-18T1227Z/O/ramseyquad/Closure.lean` (`Closure.RamseyQuad`): `Body`, `ev`, `body_of_ramsey`, `W`, `ob`, `u`, `bpt`, `dist_b`, `span_u`, `span_b`, `sphere_b`, `coords`, `indep_b`, `core`, `A_quad`, `B_quad`, `C_quad`. Line O-ramsey-quad (50297893503 PASSED, COVERAGE 3/3, leanchecker 4/4).

## O104 Dutta corollary (runs 2026-12-18T1227Z, 1427Z)
- `runs/2026-12-18T1227Z/O/lech/Cx.lean` (`Closure.LechCx`): `chainOf`, `cochainOf`, `isZero_cochainOf_pos`, `isZero_cochainOf_low`, `free_finite`; `HS.lean` (`Closure.LechHS`): `dimension_eq`, `multiplicity_eq_A/B/C`.
- `runs/2026-12-18T1427Z/O/lech/Base.lean` (`Closure.LechBase`, general tool): `gHom`, `E`, `tm`, `tm_smul`, `alpha`, `alpha_one_tmul`, `betaLin`, `beta`, `beta_single`, `alpha_tm`, `alpha_beta`, `beta_alpha`, **`baseIso`**, **`baseIso_naturality`**.
- `Hom.lean` (`Closure.LechHom`, general tool): `mapXIso`, `mapXIso_hom_d`, **`mapExtendIso`**, `hD_map`, `mapChainOfIso`, **`mapCochainOfIso`**, `shortHomologyEquiv`, `quotCongr`, `cyc`, `bnd`, `chainHomologyEquiv`, **`homologyEquiv`**, `isZero_homology_pos`.
- `Lech.lean` (`Closure.Lech`): `Q`, `length_quot_eq`, `Dn`, `length_homology`, `length_frob_homology`, `isShort`, `core`, `homA/B/C`, `frobC`, `closure_A/B/C`, `A_dutta`, `B_dutta`, `C_dutta`. Line O-lech (50319821273 replay PASSED, COVERAGE 3/11).

## O19 Corollary 1.2 (run 2026-12-18T1627Z)
- `runs/2026-12-18T1627Z/O/finfty/closure/REWords.lean` (`Closure.REWords`, general tool): **`re_enum`**, `redStep`, `reduce_eq_foldr`, **`primrec_reduce`**, `primrec_invRev`, `block`, `prodWord`, `primrec_prodWord`, `mk_block`, `prodSet_inv`, `prodSet_conj`, `prodSub`, `mem_normalClosure_iff`, **`re_mem_normalClosure`**.
- `FInftyRP.lean` (`Closure.FInftyRP`, general tool): `subst`, `primrec_subst`, `mk_subst`, **`rp_of_embeds_fp`**, `rp_iso_of_embeds_fp`, `fg_surj`.
- `FInftyCor.lean` (`Closure.FInftyCor`): **`strong_main`**, `normalClosure_insert_one`, **`embeds_of_rp`**, `fp_finset`, `A_iff`, `B_iff`, **`A_bundled`**, **`B_cor`**, `A_cor_if`, `A_cor_of_fp`, `C_cor_if`, `C_cor_of_fp`. Line O-finfty (50343336068 replay PASSED, COVERAGE 5/7, leanchecker 4/4).

## O150 reader C, every bridge (run 2026-12-18T1827Z)
- `runs/2026-12-18T1827Z/O/ionization/FormBridge.lean` (`Closure.IonFormBridge`, general tools): **`prod_count_eq`**, `slice_emb`, **`integrable_prod_count_iff`**, **`integral_prod_count`**, **`ae_prod_count_iff`**, `aesm_prod_count_iff`, **`memLp2_prod_count_iff`**, `cfg_def`, `ofC`, `formValue_eq`, `fderiv_ofReal`, `fderiv_re`, `fderiv_im`, `integrable_mul_test`, **`weak_complex`**, `C_to_frozen`, `frozen_to_C`, **`c_formBridge`**, **`frozenFormBounded`**, **`energy_genuine`**, `tf_nonneg_of_nonpos`, **`tfBounded`**. Line O-ionization-main.
- `IonCLib.lean` (`Closure.IonCLib`): copies of `ClosureIon.lean`'s generic and reader-C parts and `TFSetC.lean` against the library; **`closure_C_ionization_main_outright`**.
- `RadiiGround.lean` (`Closure.IonRadiiGround`): slice tools copied; `energy_eq`, `C_to_FD`, `FD_to_C`, **`c_groundToFrozen`**, **`cons_integrable`** (general tool), `density_ae`, `density_int`, `key`, `ext_tendsto`, **`c_radiusBridge`**, **`radius_genuine`**. `RadiiCLib.lean` (`Closure.IonRadiiCLib`): **`closure_C_radii_main_outright`**. Line O-ionization-radii.
- `runs/2026-12-18T1827Z/O/slelower/HFormulaPos.lean` (junk scan O117): `hFormula_pos`, **`hFormula_eventually_pos`** (compiled at the pin against the O-slelower build, not on a manifest line).

## O143 backward bridges, O150 non-vacuity (run 2026-12-18T2227Z)
- `runs/2026-12-18T2227Z/O/conjpoints/BridgeB.lean` (`Closure.CPBridgeB`, against OpenAI's library): transport copied from 2026-12-03 (`Lin`, `Lh`, `euclCharts`, `euclCharts_isManifold`); **`mfderiv_chart_symm`** (derivative of a chart inverse = derivative of a transition map, any manifold modelled on its own normed space), **`mfderiv_eucl_symm`**, **`bounded_of_pos`**, `isInvertible_mfderiv_chart_symm`, `mfderiv_chart_symm_comp`, `ginner`, `Qc`, `Qm`, `Qc_apply`, `Qc_contDiffOn`, `exists_bump`, `qext` (bump extension), **`gMetric`** (frozen `SmoothMetric` from intrinsic positive forms with `C^∞` chart matrices).
- `BridgeB2.lean` (`Closure.CPBridgeB2`): `Qm_eq_comp`, `hsm_of_reader`, `gOf`, `chartBilin_expand`, `nonpos_of_nonposAt`, `coordPartial_of_eventually`, `dg_symm`, `Gam_symm`, `dGam_symm`, `metricMatrix_eq`, `christoffel_eq`, `coeff_eq`, `nonposAt`, **`bridgeB_nonpos`**.
- `BridgeA.lean` (`Closure.CPBridgeA`): `bilCLM`, `bil_pos`, `hgA`, **`comp_hgA`** (reader A's tensor law ⇒ components), **`rOfA`**, `Gam_eq`, `riemann_eq`, `nonposB_of_A`, **`bridgeA_nonpos`**.
- `ClosureLib.lean` (`Closure.ConjPointsLib`): `BridgeA_nonpos_proved`, `BridgeB_nonpos_proved`; `closure_A_reading_thm_main`, `closure_A_reading_abstract_conjpoints`, `closure_B_reading_thm_main`, `closure_B_reading_abstract` (hypothesis: the forward bridge only).
- `runs/2026-12-18T2227Z/O/ionization/NonVacuity.lean` (`Closure.IonNonVacuity`): `StrictNeutralBinding`, `groundState_of_attained`, `exists_groundState_of_binding`, **`radii_hypothesis_satisfiable`**.
- `runs/2026-12-18T2227Z/O/conjpoints/Mixed.lean` (`Closure.CPMixed`, general tool): **`MixedODE.mixed_ode`** (the `s`-derivative of a family of solutions of `x' = Φ x` solves the linearized equation).
- `Forward.lean` (`Closure.CPForward`): `fform`, `comp_fform`, **`hOf`**, `contMDiff_id_EF`, `chartEE_coe`, `Gam_hOf`, `frozen_geodesic_at`, `chart_comp_contDiffAt`, `deriv_differentiableAt`, `velocity_eventually`, **`frozen_isGeodesicOn`**, `mfderiv_curve`, `jacobi_eq_Lin`, `fieldCoord_curve`, `F_contDiffAt`, `src_eventually`, `deriv_slice`, `deriv_slice_s`, `Z_eventually`, `Z_contDiffAt`, `fst_fderiv_Z`, `curve_mdiff`, **`frozen_jacobi`**, **`bridgeB_noConj`**.
- `ClosureB.lean` (`Closure.ConjPointsB`): **`closure_B_reading_thm_main_outright`**, **`closure_B_reading_abstract_outright`**, `BridgeB_noConj_proved`.
- `runs/2026-12-19T0027Z/O/conjpoints/ForwardA.lean` (`Closure.CPForwardA`): `pd_eq`, `fderiv_conj`, `fderiv_Lin_symm`, `mem_trans_Lh_target`, `trans_Lh_source`, `trans_Lh_symm_coe`, **`GOf`**, `GOf_atlas`, `metricMatrix_symm`, `metricMatrix_posDef`, `bil_eq_chartBilin`, **`isSmoothMetric_GOf`**, `christoffel_GOf`, `deriv_Lin_comp`, `deriv2_Lin_comp`, `hasDerivAt_of_C2`, `geoA_eq`, `geoA_phase`, `geoA_local`, **`geoA_frozen`**, `JOf`, `fc_chartAt`, `fcA`, `jacA_eq`, **`jacA_frozen`**, **`bridgeA_noConj`**, **`closure_A_reading_thm_main_outright`**, **`closure_A_reading_abstract_outright`**.
- `ForwardA2.lean` (`Closure.CPForwardA2`): `Agrees`, `agrees_GOf`, `christoffel_agree`, `fderiv_chr_agree`, `geo2_frozen`, `jac2_frozen`, **`noConj_of_agrees`** (forward transfer for any reader-A metric agreeing with a frozen one).
- `ClosureA2.lean` (`Closure.ConjPointsA2`): **`agrees_rOfA`**, `fCharts`, `trans_Lh_cancel`, **`euclCharts_fCharts`** (equality of charted-space instances), `fCharts_isManifold` (general: frozen charts of a manifold modelled on `EuclideanSpace ℝ (Fin 3)`), **`closure_A_reading_nonpos_implies_noConj`**.
- `NoFocal.lean` (`Closure.CPNoFocal`): `deriv_affine`, `deriv2_affine`, `geodesic_affine`, `jacobi_affine`, `velAt_affine`, `bil_gAt`, `velAt_eq`, `speed_const`, `zero_speed_case`, **`noConj_of_noFocal`**, **`closure_A_reading_noFocal_implies_noConj`**.
- `runs/2026-12-19T0227Z/O/conjpoints/Cat0Axis.lean` (`Closure.CPCat0Axis`): `Geodesic`, **`cnOf`** (reader B's CAT(0) → library `CNMidpoint`), `Btw`, **`btw_unique`**, `btw_extend_left`, `btw_extend_right`, **`exists_axis`** (general tool: axis of an isometry in a CN space from geodesic segments), **`shear_obstruction_cat0`**.
- `Cat0Closure.lean` (`Closure.CPCat0Closure`): `actOf`, **`no_fixed_of_infinite`**, **`no_proper_cocompact`**, `FiberInfiniteOrder`, `properCocompact_comp`, **`closure_B_reading_no_cat0_action`** (given `FiberInfiniteOrder`).
- `FiberOrder.lean` (`Closure.CPFiberOrder`): `connection_smul`, **`geodesic_scale`**, **`velocity_scale`**, `coe_add_six_mul`, `cpath`, **`liftHomotopy`**, `cpath_succ`, **`circle_pow`**, **`pair_pow`**, **`fiber_pow_ne_one`**, **`fiberInfiniteOrder`**, **`closure_B_reading_no_cat0_action_outright`**.
- `Cat0Local.lean` (`Closure.CPCat0Local`): `MetricCartanHadamardB` (named classical input), **`closure_B_reading_no_local_cat0`** (modulo it).
- `Cat0LocalA.lean` (`Closure.CPCat0LocalA`): **`cat0_of_cat0On`** (reader A's CAT(0) ⇒ reader B's), `isoHom`, **`no_hasAction_A`**, `MetricCartanHadamardA`, **`closure_A_reading_strong_obstruction`** (modulo it).
- `runs/2026-12-19T0427Z/O/cannon/ClosureA2.lean` (`Closure.CannonA2`; O130 at OpenAI's pin, library import): copied from the 2026-12-03 closure (toolkit, `hArg`, `symmGens`, `mkCD`, `homA`, `conclA`, `readerA_cayley_eq`, `readerA_thin_to_frozen`); new: `conn`, `wdist_eq`, `ray_of_A`, `A_of_ray`, `toA`, `asym_equiv`, `psi`, `psi_inj`, **`psi_surj`** (OpenAI's `exists_rebased_ray`), `based_norm`, `product_async`, **`visual_eq`** (reader A's visual neighbourhoods vs balls of OpenAI's `visualMetricSpace`), `bdryEquiv`, **`topo_eq`** (`mkOfNhds` topology = transported frozen topology), **`bridgeA_boundary`**, **`closure_A_reading_main`** (outright).
- `TorsionFreeA.lean` (`Closure.CannonTFA`): `frozen_free_of_torsionFree` (copied), `conclA_spec`, **`quotient_package`** (general: free proper cocompact action by homeomorphisms on the upper half-space ⇒ compact quotient, covering map with orbit fibres, π₁ ≅ G), **`closure_A_reading_cor_torsion_free`**.
- `TorsionFreeB.lean` (`Closure.CannonTFB`): reader B's bridges copied from the 2026-12-03 closure (`Φ`, `homB`, `conclB`, the reader-B graph lemmas through `bdryB_homeo`); new: `conclB_spec`, `convex_H3B`, **`quotient_package_B`** (general: the orbit quotient of a free proper cocompact action on reader B's `H³` is a closed topological 3-manifold with π₁ ≅ G; charts from covering sheets and `univBall`), **`closure_B_readingCorollaryTorsionFree`**.
- `runs/2026-12-19T0627Z/O/zerodiv/ClosureA.lean` (`Closure.ZeroDivA`; O45 at OpenAI's pin, challenge import): `cubeSet`, `cubeHomeo`, **`cube_contractible`**, **`cube_locPathConnected`** (`I^N`, `N` finite), `stretch`, `bump`, `prof`, `clampI`, **`genLoop_homotopic_const`** (contractible ⇒ every generalized loop is null rel boundary, any finite `N`), `lift_const_along`, **`homotopyGroup_subsingleton`** (covering with contractible total space ⇒ π_n trivial, n ≥ 2), `cs_A`, **`A_moreover`**, **`A_full`**.
- `runs/2026-12-19T0627Z/O/ppt/KeyZero.lean` (`Closure.PPTKey`; O113 at OpenAI's pin, library import `OAI.Analysis.Quantum.DimensionTen.Channel`): `tensorMap_smul`, `outer_smul_real`, `t`, `trace_eq`, `t_pos`, `ρ`, `ρ_density`, `ρ_inClass`, `ρ_not_separable`, `ρ_productfree`, **`tenState_mainClaim`**, `ρ_eq`.
- `runs/2026-12-19T0827Z/O/qrh/HeckeCore.lean` (`Closure.QRHHeckeCore`; O1 at OpenAI's pin, library import `OAI.NumberTheory.DirichletL.Hecke.Nonvanishing`): `IdealChar`, `isUnit_mk_iff`, `exists_lift`, `lift`, `eta_lift`, `residueOf`, `residueOf_apply`, `residueOf_unit`, `toCharacter`, **`idealCoeff_toCharacter`**, **`residue_eq_one_iff`**, `hasSum_LFunction`, `isPreconnected_compl_zero_one`, **`eqOn_LFunction`**, `eq_at_one`, **`reading_of_frozen`**, `sum_coefficients_ne_zero`, `regularized_one_ne_zero`, **`not_continuousAt_principal`**.
- `runs/2026-12-19T0827Z/O/qrh/ClosureHecke.lean` (`Closure.QRHHecke`): `idealChar_C`, `principal_C`, **`hecke_C`**, `idealChar_B`, **`hecke_B`**, `mem_coprimeIdeals_iff`, `extZero_of_mem`, `rayClass_mul`, `span_mem`, **`rayClass_eq`**, `idealChar_A`, `eq_one_A`, **`hecke_A`**, `sep30_X`/`oct5_X` (X = A, B, C; conditional on the reader's Dirichlet and ζ readings).
- `runs/2026-12-19T0827Z/O/qrh/ClosureFamily.lean` (`Closure.QRHFamily`; also imports the Dirichlet and ζ challenges): **`sep30_A`**, **`oct5_A`**, **`sep30_B`**, **`oct5_B`**, **`sep30_C`**, **`oct5_C`** (from the three frozen statements).
- `runs/2026-12-19T1027Z/O/hadwiger/ClosureCor.lean` (`Closure.HadwigerCor`; O41 at OpenAI's pin): `two_mul_sum_ge`, `card_le_two`, `cls`, `mem_cls`, `cls_indep`, `classes`, `classes_card`, `mem_classes`, `indep_of_mem_classes`, `ind`, `ind_nonneg`, `ind_le_one`, `ind_cls`, `ind_eq_zero`, `sum_ind_le`, `single_le_sum`, `frozen_data`, `coloring_toNat`, `A_mem_indepSets`, `A_feasible`, `A_lower`, **`A_cor`**, `C_feasible`, `C_lower`, **`C_cor`**, `BI`, `B_feasible`, `B_lower`, `B_exists_min`, **`B_cor`**.
- `runs/2026-12-19T0827Z/O/steinitz/Chobanyan.lean` (`Closure.Chobanyan`; Mathlib only): `pre`, `key`, `key_injective`, **`lower_cases`**, `sum_case1`, `sum_case2`, `half_bound`, **`step`**, **`transfer`**.
- `runs/2026-12-19T0827Z/O/steinitz/ClosureTransfer.lean` (`Closure.SteinitzTransfer`): **`A_same`**, **`C_same`**, `B_transfer_only`, **`B_transfers`**.
- `runs/2026-12-19T1227Z/O/smoothmodel/ZeroEntropy.lean` (`Closure.SmoothZero`; O128 at OpenAI's pin, library import `OAI.Dynamics.SmoothObstruction.Main`): `entropy_le_log_card_of_mem`, `error_entropy_le`, `error_bound_tendsto`, `rate_le_add_error`, `rate_succ_le`, `rate_le_pow`, **`rate_tendsto_zero`**, `Lv_dvd`, `phase_val_mod`, `phase_eq`, `B`, `M`, `start`, `key`, `key_mem`, `sym_eq`, `coords`, `cyl`, `name_eq`, `entropy_name_le`, `cyl_rate_le_level`, `level_rate_eq`, **`cyl_rate_le_zero`**, **`zero_rates`**, **`zeroEntropyStrengthening`**, **`zeroEntropyStrengtheningStd`**, **`closure_A_reading_main`**, **`closure_A_reading_main_value`**, **`closure_B_readingMain`**, `closure_C_reading_thm_1_1` (modulo `ModelBridgeC`).
- `runs/2026-12-19T1227Z/O/smoothmodel/ClosureLib.lean` (`Closure.SmoothModelLib`): `runs/2026-12-03T0028Z/O/smoothmodel/closure/Closure.lean` verbatim against the library instead of the challenge.

## O128 and O45, reader C (run 2026-12-19T1427Z)

- `runs/2026-12-19T1427Z/O/smoothmodel/ModelBridgeCT2.lean` (`Closure.SmoothModelCT2`; O128 reader C at OpenAI's pin): `densityC_bridge` (chartwise Bochner densities give the `Measure.map` density form, for any `ModelWithCorners`), `modelC_T2_to_oai`, `ReaderCT2.reading_thm_1_1`, `closure_CT2_reading_thm_1_1`.
- `runs/2026-12-19T1427Z/O/zerodiv/ClosureCPin.lean` (`Closure.ZeroDivCPin`; O45 reader C at OpenAI's pin): `ReaderCPin.TorsionFreeC`, `tf_iff_C`, `C_thm`, `C_false`.

## Pin-drift gate (run 2026-12-19T1627Z)

- No Lean module this run. Tools: `scripts/external/drift_audit.py` (reports of `pin_drift.sh` + classifications → per line-reading status, DONE rows with open drift), `scripts/external/drift_audit_test.sh` (planted control); `runs/2026-12-19T1627Z/drift/` (237 reports, classification).
- `runs/2026-12-19T1627Z/O/seymour/TriangleIn.lean` (`Closure.SeymourTriangleIn`; O44 readers A and B with the in-degree hypothesis restored): `triangle_of_good` (counting core for any loopless asymmetric relation), `closure_A_triangle_in'`, `closure_B_triangle_in'`.

## Excerpt audit (run 2026-12-19T1827Z)

- No Lean module this run. Tools: `scripts/external/excerpt_audit.py` (DONE rows whose readers' excerpt `excerpt_gap.py` never compared with the whole introduction), `scripts/external/excerpt_audit_test.sh` (planted control); O62 referee `runs/2026-12-19T1827Z/O/kadison/referee/`; `runs/2026-12-19T1827Z/O/mub/PrintBounds.lean.txt` (print one module's declarations of an outside build: a few minutes where `lib_names.sh` times out).

## Reader C refuted and corrected (run 2026-12-19T2027Z)

- `runs/2026-12-19T2027Z/O/elasticityC/Mollify2.lean` (`Closure.ElasticityMollify2`, `DensityCore2`): mollify-and-dilate `L²` convergence for dilation factors in [1/2, 2], multipliers |c| ≤ 2.
- `runs/2026-12-19T2027Z/O/elasticityC/RefuteC.lean` (`Closure.ElasticityRefuteC`): `smoothBdd_ball`, `density`, `vanish`, `dnrel_iff`, `refute_C_main`, `refute_C_abstract`.
- `runs/2026-12-19T2027Z/O/finitistic/referee/ReaderCprime.lean` (`Closure.FinCPrime`): reader C' of O58 (projective resolutions), as `Prop` definitions.
- `runs/2026-12-19T2027Z/O/finitistic/PdBridge.lean` (`Closure.FinPdBridge`): `res_iff`, `pdProj_le_iff`, `pdProj_lt_top_iff`.
- `runs/2026-12-19T2027Z/O/finitistic/FreeRes.lean` (`Closure.FinFreeRes`): `split_of_projective`, `finsuppProdSplit`, `free_res_one`, `free_of_pd`, `pdProj_le_pdFree`, `pdFree_lt_top_iff`.
- `runs/2026-12-19T2027Z/O/finitistic/CPrimeCor.lean` (`Closure.FinCPrimeCor`): `closure_CPrime_cor`; `CThm.lean` (`Closure.FinCThm`): `closure_C_thm`.

## Zero-trace density and reader C's uniqueness (run 2026-12-19T2227Z)

- `runs/2026-12-19T2227Z/O/elasticityC/H10Density.lean` (`Closure.ElasticityH10Density`): `WG`, `wg_of_indicator`, `grad_conv`, `T`, `contDiff_T`, `fderiv_T`, `T_eq_zero`, `tendsto_translate`, `tendsto_T`, `wg_mul`.
- `runs/2026-12-19T2227Z/O/elasticityC/H10Local.lean` (`Closure.ElasticityH10Local`): `local_inward`, `bumpR`, `support_T_subset`, `piece_approx`.
- `runs/2026-12-19T2227Z/O/elasticityC/H10Assemble.lean` (`Closure.ElasticityH10Assemble`): `LocalDefining`, `memLp_mul_of_cont`, `density_smooth`.
- `runs/2026-12-19T2227Z/O/elasticityC/CUnique.lean` (`Closure.ElasticityCUnique`): `densityC`, `weakSol_zero`, `trace_zero`, `coerc_core`, `coerc`, `korn_pair`, `bil_self_zero`, `strain_zero`, `weakSol_eq_zero`, `closure_C_unique`.

## Non-vacuity of OpenAI's distillable secret key (run 2026-12-20T0027Z)

- `runs/2026-12-20T0027Z/O/ppt/KeyPos.lean` (`Closure.PPTKeyPos`): `Mat`, `matMemory`, `scalarMemory`, `unitRecord`, `silent`, `stateFun`, `idInstrument`, `idRun`, `silentExecA`, `silentExecB`, `incomingA`, `incomingB`, `proj`, `basisInstrument`, `basisRun`, `readoutA`, `readoutB`, `keepReference_probe`, `keyProtocol`, `psi`, `phiPlus`, `copyDim_eq`, `positiveCopies_phiPlus`, `prob_eq_dirac`, `signed_rnDeriv_eq`, `complex_rnDeriv_eq`, `cm_sum_apply`, `pur`, `key_sum`, `impl`, `entries_univ`, `output_eq`, `keyDensity`, `eveDensity`, `trial`, `trial_error`, `phiPlus_density`, `scheme`, `scheme_secure`, `scheme_lowerRate`, `one_le_distillableSecretKey_phiPlus`, `distillableSecretKey_phiPlus_pos`.

## BSD blind readings and replay tooling (run 2026-12-20T0227Z)

- `runs/2026-12-20T0227Z/O/bsd/{A,B,C}/reading.lean` (`ReaderBSDA/B/C`; not yet on a manifest line): `reading_bsd_rank`, `reading_bsd_weak` (A also `reading_bsd_minimal_model`); A's `shortCurve_Δ`, `taylorLeading_iff` proved. Closures against `WeierstrassCurve.Affine.Rat.weakBSD` pending the build artifact (row O176).
- `scripts/external/challenge_config.py` (`@json` manifest fields), `scripts/external/replay_header_test.sh` (header-only imports, dotted lakefile.lean options).

## Outside lakefile options per library (run 2026-12-20T0427Z)

- `scripts/external/lakefile_conf.py`: Lake's rule (package options plus the module's last library) for any outside project; called by `replay.sh` step 0b; controls in `replay_header_test.sh`. Frozen texts of ShaAV, FunctionFieldBSD, TateDivisorsSurface: `runs/2026-12-20T0427Z/O/bsd/frozen_*` (row O176).

## O176 definitions printed; O-shaav replay (run 2026-12-20T0627Z)

- `runs/2026-12-20T0627Z/O/bsd/FROZEN_AUDIT_3.md`: the definitions behind `ComparatorChallenges.FunctionFieldBSD`, `ComparatorChallenges.TateDivisorsSurface` and `ComparatorChallenges.ShaAV`, printed at the pin from the challenge .oleans (probe files in `probe/`), read; Opus referees in `referee/`.
- O-shaav (`SAV.AbVar.finite_tateShafarevich`): replay 50584079620 PASSED match, axioms, nanoda; leanchecker 50594124960.
- `scripts/external/compile_closure.sh` options from `lakefile_conf.py --dflags`.

## O176 second kernel per module; O-ffbsd and O-bsd replays (run 2026-12-20T1027Z)

- O-ffbsd (`OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer`): replay 50584079620 PASSED match (244/0), axioms, nanoda. O-bsd (`WeierstrassCurve.Affine.Rat.weakBSD`): match (5/0) and axioms passed in 50586816780, nanoda pending (50618942174).
- Leanchecker modules that did not finish on the runner: `runs/2026-12-20T1027Z/lc/heavy_modules.txt`; re-runs 50615711147, 50615743040, 50615818917.
- `scripts/external/rerun_lost.sh` (source-run artifacts), `scripts/external/scan_escapes.py` + `replay.sh` (inline kernel skips printed), `validation/TOOLS_EXTRA.txt` (ShaH1).
- Reviews compared: `runs/2026-12-20T1027Z/O/bsd/REVIEWS.md`.

## O176 BSD statement fidelity from OpenAI's library (run 2026-12-20T1227Z)
- `OAI.NumberTheory.BSD.RADCOM.main : MainStatement` (entire L, order at 1 = cardinal rank): `runs/2026-12-20T1227Z/O/bsd/LIBRARY.md`.
- Closures (readers A, B CLOSED; C rank and weak claims CONDITIONAL): `runs/2026-12-20T1227Z/O/bsd/closure/` (`BSDMain.lean`, `ClosureA.lean`, `ClosureAShort.lean`, `ClosureB.lean`, `ClosureC.lean`, `ClosureWeak.lean`).
- Tools: `PointCount.lean`, `Analytic.lean`, `LocalFactor.lean`, `Count.lean`, `Factors.lean`, `runs/2026-12-20T1227Z/O/bsd/ReadOlean.lean`.

## O176 BSD weak claims and the Mordell–Weil reduction (run 2026-12-20T1427Z)
- Weak claims of readers A, B, C CLOSED: `runs/2026-12-20T1427Z/O/bsd/torsion/WeakMain.lean` (Mathlib `finite_torsion` + `RADCOM.main`).
- Reader C rank: CONDITIONAL on weak Mordell–Weil only: `runs/2026-12-20T1427Z/O/bsd/mw/WeakMW.lean`.
- Independent proof of E(ℚ)_tors finite: `runs/2026-12-20T1427Z/O/bsd/torsion/TorsionFinite.lean`.

## O176 BSD: weak Mordell–Weil and reader C's rank claim (run 2026-12-20T1627Z)
- Finiteness of K⟮S, n⟯ (Dedekind domain with finite class group and finite Rˣ/(Rˣ)ⁿ; number fields): `runs/2026-12-20T1627Z/O/bsd/selmer/SelmerFinite.lean` (`Closure.BSDSelmerFinite`).
- Weak Mordell–Weil over ℚ for y² = x³ + ax + b: `runs/2026-12-20T1627Z/O/bsd/mw/Kummer.lean` (`Closure.BSDKummer`: `exists_half`, `collinear_product`, `val_sub_root_sq`, `mem_selmer`, `sq_mod_of_factors`, `half_of_kappa_eq_one`, `kappa_sub_eq_one`, `weak_mordell_weil`).
- `WeakMWC`, `MordellWeilQuot` proved: `runs/2026-12-20T1627Z/O/bsd/mw/WeakMWProof.lean`; reader C rank closed: `runs/2026-12-20T1627Z/O/bsd/mw/RankMain.lean`.

## O176 ShaFiniteness: blind readings and the local condition (run 2026-12-23T0027Z)
- Readings: `runs/2026-12-23T0027Z/O/sha/{A,B,C}/reading.lean` (`Readings.ShaA/B/C`).
- Frozen-shape local condition inside each reading, equal under `LocalInj`: `runs/2026-12-23T0027Z/O/sha/closure/ShaDecA.lean`, `ShaDecB.lean`, `ShaDecC.lean` (`DecTriv`, `ShaDec`, `LocalInj`, `sha_finite_of_shaDec`, `shaDec_finite_of_sha`).
- Change of embedding: `runs/2026-12-23T0027Z/O/sha/closure/ConjTriv.lean` (`ConjTriv.principal_conj`).
- Open: transport from `InfinitePlace.Completion ℚ`/`adicCompletion ℚ v` (T2, T3) and `LocalInj` (T4).

## O176 ShaFiniteness: transport and the library's own statement (run 2026-12-23T0227Z)
- Decomposition groups of isomorphic fields under any embeddings are conjugate: `runs/2026-12-23T0227Z/O/sha/closure/DecConj.lean` (`DecConj.exists_conj`, `locTriv_iff`, `locTriv_map_iff`).
- Frozen Sha (crossed form) onto each reader's `ShaDec`; each reading from OpenAI's theorem conditional on `LocalInj`: `ShaTransA.lean`, `ShaTransB.lean`, `ShaTransC.lean` (`readerX_of_localInj`, `readerX_of_frozen`).
- `LocalInj` ⟸ `OrbitTors` (PROVED, every field) + `DivMod` + `DivAlg` (OPEN): `LocalInjRed.lean`.
- Reader A closed from `OAI.NumberTheory.ShaFiniteness.main`, no bridge: `ShaMainA.lean` (`ShaMainA.readerA_of_main`). Open: readers B, C by the same route.

## O176 ShaFiniteness closed for all readers; ShaAV readings (run 2026-12-23T0427Z)
- Reader B from `main`: `runs/2026-12-23T0427Z/O/sha/closure/ShaMainB.lean` (`ShaMainB.readerB_claim`).
- Embedding independence of OpenAI's local condition: `ShaMainC.res_zero_of`; reader C from `main` for every real embedding: `ShaMainC.readerC_claim`.
- ShaAV: blind readings `runs/2026-12-23T0427Z/O/shaav/{A,B,C}/reading.lean`; library statement `LIBRARY.md`. Open: closures from `SAV.main` (STATE step 1).

## O176 ShaAV readings closed from `SAV.main`; Tate readings (run 2026-12-23T0627Z)
- Reader B: `runs/2026-12-23T0627Z/O/shaav/closure/ShaAVMainB.lean` (`ShaAVMainB.readerB_claim`), no bridge.
- Reader A at universe 0: `ShaAVMainA.lean` (`readerA_claim0`). Open: every universe (EXTERNAL_BLOCKERS).
- Reader C: right action (`ShaAVReaderC.lean`); referee `O/shaav/referee/REFEREE.md`; C' `O/shaav/Cprime/reading.lean`, closed by `ShaAVMainCp.lean`.
- TateDivisorsSurface: blind readings `runs/2026-12-23T0627Z/O/tate/{A,B,C}/reading.lean`. Open: OpenAI's library statement, closures (STATE step 2).

## O176 FunctionFieldBSD readings; Tate referee; target M (run 2026-12-23T0827Z)
- FunctionFieldBSD: brief `runs/2026-12-23T0827Z/O/ffbsd/BRIEF.md`; blind readings `O/ffbsd/{A,B,C}/reading.lean`; referee `O/ffbsd/referee/REFEREE.md`; OpenAI's `TheoremA` and its definitions `O/ffbsd/library/LIBRARY.md`. Open: closures from `TheoremA` (STATE step 1).
- TateDivisorsSurface referee: `runs/2026-12-23T0827Z/O/tate/referee/REFEREE.md`; reader C refuted: `CRefute.lean`. Open: OpenAI's library statement (`Assembly.TateSurface`, `StatementComparison.TateForDivisors`), closures of A and B.

## O176 TateDivisorsSurface library map and the first closure piece; O70 on CI (run 2026-12-23T1227Z)
- OpenAI's internal statement and the comparison layer: `runs/2026-12-23T1227Z/O/tate/library/LIBRARY.md` (`Mu.SurfaceDivisor`; `EtID.toH`). Pieces of reader B's closure, hardest first: Pic, μ and boundary, towers, Galois action, site (done: `transport/ExtTransport.lean`), surface.
- O70: `COVERAGE 11/11` (CI 51332719250). Open: excerpt check (STATE open question 1).
- Target M: `validation/EXTERNAL_M.md` (source unreleased).

## O176 TateDivisorsSurface reader B: single-scheme pieces (run 2026-12-23T1427Z)
- `runs/2026-12-23T1427Z/O/tate/closure/TateBMu.lean` (Mathlib only): reader B's Kummer complex carried to Mathlib's small étale site.
- `TateBKummer.lean`: `gmIso` (every OpenAI `Gm Y` is reader B's 𝔾_m), `muIso`, `kummerHom`, `boundary` (Kummer boundaries agree).
- `TateBTower.lean`: `tlEquiv` (OpenAI's `HZ` is reader B's ℓ-adic tower), `picEquiv`, `c1_eq` (cycle class at one scheme). Open: pullbacks, Galois action, `HQ`, surface hypotheses (STATE step 1).

## O176 TateDivisorsSurface reader B: piece (c), maps between schemes (run 2026-12-23T1627Z)
- `runs/2026-12-23T1627Z/O/tate/closure/TateBPull.lean`: `starIso` (every OpenAI `InverseImage g` is reader B's pullback carried to Mathlib's site), `homEquiv_starIso`, `homEquiv_star`.
- `TateBGal.lean`: `galMap_eq` (OpenAI's `galMap` is reader B's `conj`). `TateBGmPull.lean`: `congrU` unit/counit on sections, `transpose_sections` (reader B's 𝔾_m pullback on sections).
- `TateBCoeff.lean`: `coeff_eq` (OpenAI's `Kummer.coeff` is reader B's `muMap`). `TateBPullH.lean`: `pull_eq`, `pullZ_proj_eq` (OpenAI's `pull`/`pullZ` through reader B's pullback, up to `kappa`). Open: `kappa` against `constMap`, `pullZ` against `pullH`, `cycleZ` against `clZ`, Galois invariants, `HQ`, piece (d) (STATE step 1).
- `ConstGen.lean` (Mathlib only, general): maps out of a constant sheaf are determined by generators; `constantSheafAdj` on generators. `TateBConst.lean`: `rB_canonical`, `constMap_rB`, `inv_constMap` (reader B's constant comparison normalized as OpenAI's `InverseImage.canonical`).

## O176 TateDivisorsSurface reader B: piece (c), steps (i)-(iii) (run 2026-12-23T1827Z)
- `runs/2026-12-23T1827Z/O/tate/closure/TateBKappa.lean`: `cI_generator`, `X_eq`, `kappa_eq` (OpenAI's `kappa` is reader B's `constMap` carried), `pullZ_proj_eqB`.
- `ExtSandwich.lean` (general): `sw`, `sw_sw`, `sw_mapExactFunctor`, `mapExactFunctor_unit`, `tr_pullExt`, `pullExt_extClass`. `TateBPullZ.lean`: `pullZ_muH`, `pullTl`, `pullZ_tl`. `TateBDeltaPull.lean`: `kummerMap`, `delta_pull`. Open: `cycleZ` against `clZ`, Galois invariants, `HQ`, piece (d) (STATE step 1).

## O176 TateDivisorsSurface reader B: piece (c) (iii)-(v), functoriality, composing module (run 2026-12-23T2027Z)
- `runs/2026-12-23T2027Z/O/tate/closure/TateBCycle.lean`: `c1_back`, `cycle_level`, `cycle_tl`, `picZ`, `cycleZ_eq`, `range_cycleZ`, `pullZ_galMap`, `integral_supset`. `TateBCycleQ.lean`: `tlQ`, `picQ`, `cycleQ_eq`, `range_cycleQ`, `pullQ_galMap`, `rational_supset`.
- `ExtComp.lean` (general, Mathlib only): `mapExactFunctor_iso`, `pullExt_comp`. `TateBFunctor.lean`: `eps`, `pushIso`, `adjC`, `theta`, `transpose_theta`, `transpose_adjC`, `units_comp`, `gm_compat`. `TateBInv.lean`: `chain`, `rB_compat`, `const_compat`, `pullH_comp`, `picBar_conj`, `gal_cl`, `gal_clZ`, `gal_clQ`.
- `TateBClose.lean`: `integral_of`, `rational_of`, `closure_integral`, `closure_rational`, `SurfaceBridge` (OPEN), `closure_B_integral`, `closure_B_rational`. Open: `SurfaceBridge` (piece (d)), universe (STATE step 1).

## O176 TateDivisorsSurface reader B: piece (d), `SurfaceBridge` proved (run 2026-12-23T2227Z)
- `runs/2026-12-23T2227Z/O/tate/closure/TateBProj.lean` (general tool, any ring `R`): `adjoin_X`, `iSup_basicOpen`, `φ`, `X_mem_irrelevant`, `irrelevant_le_span`, `irrelevant_map`, `g`, `str`, `h`, `sn`, `U`, `iSup_U`, `preimage_U`, `a`, `b`, `ψ`, `a_fst`, `a_snd`, `appLE_bijective`, `appLE_congr`, `range_a`, `range_b`, `top_le`, `generated`, `appLE_top`, `top_le_b`, `surj_j`, `surj_app`, `surj_of_eq`, `isClosedImmersion_h`, `projective_comp`, `projective_of`.
- `TateBDim.lean`: `krullDim_le`. `TateBSurface.lean`: `surfaceBridge`, `closure_B_integral`, `closure_B_rational` (universe 0, no bridge). Open: universe (reader B states every universe).

## O176 FunctionFieldBSD: the Ш link, pieces P1, P2, P2', P5 (run 2026-12-24T0027Z)
- `runs/2026-12-24T0027Z/O/ffbsd/sha/GalRealize.lean` (general tool, any field, OpenAI's site): `fixes_of_sep`, `krull_chart_sep`, `exists_tuple_sep`, `sheets`, `sheets_additive`, `realizeSh`, `realizeSh_act`, `realize_sep`.
- `runs/2026-12-24T0027Z/O/ffbsd/sha/GalExt.lean` (general tool, any abelian sheaf on `EtSite (Sp k)`): `rho`, `IsCocycles`, `cocycle_one`, `actE0`, `actE`, `actE_lc`, `E`, `C`, `app_path`, `inj_all`, `surj_all`, `exact_all`, `inl_equivariant`, `snd_equivariant`, `iE`, `iE_app`, `pE`, `pE_app`, `shortExact`, `C_fixed`, `secN`, `secN_app`, `cls`, `cls_eq_zero_iff`, `secN_add`, `cls_add`, `comp_cocycles`, `comp_lc`, `bStalk`, `b_equivariant`, `c_equivariant`, `bE`, `bE_app`, `cE`, `cE_app`, `cls_comp`, `cls_sub`, `cls_congr`, `Cocycle`, `phi2`, `phi2_cocycles`, `phi2_lc`, `cls1`, `phi2_inl`, `phi2_inr`, `cls1_eq_left`, `cls1_eq_right`, `cls1_eq_iff`, `cls1_eq_zero_iff`.
- `runs/2026-12-24T0027Z/O/ffbsd/sha/GalSha.lean` (reader B's reading imported unchanged): `Bridge` (named bridge P3, data), `IsCocycle'`, `Bridge.e_symm_act`, `Bridge.cocycle`, `Bridge.cls`, `Bridge.cls_eq_iff`, `finite_quot_of_bridge`, `readerB_sha_finite_of_bridge` (hypothesis `hland`: named bridge P4).
- Next pieces (P3, P4): `runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`.

## O176 FunctionFieldBSD: the Ш link, P3 built and P4's general part (run 2026-12-24T0227Z)
- `runs/2026-12-24T0227Z/O/ffbsd/sha/LocSep.lean` (general tool, any geometric point of `Sp K`): `phi`, `spMap_phi`, `stageMap_phi`, `etale_phi`, `stageAlg`, `stage_etale`, `stage_reduced`, `stage_finite`, `i0`, `algO`, `algebraMap_O`, `stageHom`, `reduced_O`, `isIntegral_O`, `isField_O`, `fieldO`, `isSeparable_O`, `residueEquiv`, `isSepClosed_O`, `isSepClosure_O`, `val_algebraMap`.
- `GalRes.lean` (general tool, Mathlib + `fixes_of_sep`): `continuous_of_spec`, `mem_sep`, `ιS`, `ιS_surjective`, `eS`, `res`, `res_spec`, `res_continuous`, `res_injective`, `res_surjective`, `resEquiv`, `resEquiv_spec`, `resEquiv_continuous`. `GalPt.lean`: `valK`, `toKsep`, `ιB`, `rB`, `rB_continuous`, `rB_spec`, `rO`, `rO_spec`, `rB_toKsep`.
- `GalStalk.lean` (general tool): `locMap_eq`, `tau`, `span_gen`, `Stalk`, `rho_val`, `symm_left`, `symm_add`, `comp_eqToHom_mul`, `phiO`, `psiO`, `phi_psi`, `psi_phi`, `stalkEquiv`, `stalkEquiv_act`, `bridge` (named bridge P3 BUILT).
- `GalGen.lean` (general tool): `jOf`, `liftLoc_gen`, `gen_surj`, `gen_injective`. `GalDec.lean` (general tool, Mathlib only): `R`, `eR`, `toK`, `dec`, `dec_spec`, `dec_continuous`. `GalArrow.lean` (general tool): `pi`, `push_gen_comp`, `act_pull`, `piEquiv`, `hY`, `hY_equivariant`, `arrow`, `arrow_app`.
- `GalLoc.lean` (general tool): `arrow_ext_y`, `alphaA`, `alphaA_equivariant`, `resC`, `alphaE`, `bArr`, `idC`, `cArr`, `hf`, `hg`, `H1_cls1`, `H1_cls1_eq_zero`.
- Open (P4-i curve link, P4-ii local stalk bridge, P4-iii local coboundary): `runs/2026-12-24T0227Z/O/ffbsd/ROUTE.md`.

## O176 FunctionFieldBSD: reader B's Ш closed at universe 0 (run 2026-12-24T0427Z)
- `runs/2026-12-24T0427Z/O/ffbsd/curve/CurveBase.lean` (general tool): `isProjective_of_isProper_of_isQuasiProjective`, `geometricallyConnected_of_geometricallyIntegral`, `str_isProjective`, `base`, `base_K`, `places`, `base_O`.
- `runs/2026-12-24T0427Z/O/ffbsd/curve/Compl.lean` (general tool, Mathlib only): `ofR`, `exists_approx`, `approx_unique`, `apx`, `lev`, `lev_compat`, `theta`, `theta_ofR`, `theta_injective`.
- `runs/2026-12-24T0427Z/O/ffbsd/curve/CurveLocal.lean`: `vOf`, `thetaA`, `castO`, `thetaB`, `thetaB_injective`, `psi`, `psi_algebraMap`.
- `runs/2026-12-24T0427Z/O/ffbsd/curve/Landing.lean` (general tool): `FFBSDLand.lift`, `exists_conj`, `specMap_comp`, `ptMap_comp`, `ptMap_congr`, `coboundary_of_locallyTrivial`.
- `runs/2026-12-24T0427Z/O/ffbsd/curve/LocStalk.lean`, `LocBridge.lean` (general tools): `FFBSDLStalk.act_val`, `jO`, `val_jO`, `uPull`, `ofHom_uPull`, `alphaA_val`, `gen_onO`, `algKO`, `jOk`, `J`, `val_J`, `sY`, `phiY`, `psiY`, `EY`, `EY_alpha`, `EY_rho`, `land`.
- `runs/2026-12-24T0427Z/O/ffbsd/curve/ShaB.lean`: `FFBSDShaB.place_zero`, **`reading_ffbsd_sha_B`** (reader B's `reading_ffbsd_sha` at universe 0 from `TheoremA.functionBSD`).
- Open: universe; readers A and C; rank and leading term (`runs/2026-12-24T0427Z/O/ffbsd/ROUTE.md`).

## O176 FunctionFieldBSD: analytic link and Kummer comparison (run 2026-12-24T0627Z)
- `runs/2026-12-24T0627Z/O/ffbsd/analytic/Half.lean` (general tool, Mathlib only): `FFBSDHalf.eventuallyEq_of_eqOn_open`, `order_eq_of_leading`, `halfPlane_open`, `halfPlane_nonempty`, `transfer`, `meromorphicOn_ratExp`.
- `runs/2026-12-24T0627Z/O/ffbsd/analytic/LRank.lean`: `FFBSDLRank.euler`, `lValue_meromorphic`, `lValue_eq_euler`, `order_and_leading`, `exists_continuation`.
- `runs/2026-12-24T0627Z/O/ffbsd/analytic/RankSplit.lean`: `FFBSDRankSplit.rank_iff`.
- `runs/2026-12-24T0627Z/O/ffbsd/analytic/Kappa.lean`: `FFBSDKappa.G`, `geom_eq`, `nonzero`, `kappa`, `root_eq`, `finrank_eq`, `kappa_bijective`.

## O176 FunctionFieldBSD: Galois-equivariant Kummer isomorphism and the local factor (run 2026-12-24T0827Z)
- `runs/2026-12-24T0827Z/O/ffbsd/equiv/KummerSemi.lean` (general tool): `FFBSDKummerSemi.surj`, `red`, `char`, `char_eval`, `ok`, `raw`, `integral`, `integral_inj`, `integral_semi`, `bc`, `equiv`, `equiv_tmul`, `rational`, `rational_inj`, `rational_tmul`, `rational_semi`.
- `runs/2026-12-24T0827Z/O/ffbsd/equiv/Equiv.lean`: `FFBSDEquiv.u`, `sg`, `sg_u`, `tw`, `tw_alg`, `comm_natCast`, `hp`, `conj`, `liftRat_conj`, `hf`, `kap`, `kappa_semi`, `kap_bijective`, `kappaEquiv`, `kappaEquiv_act`, `bar_stable`, `cart_conj`, `contra`, `dualInv`, `mem_invSpace_iff`, `map_dualInv`, `invEquiv`, `invEquiv_val`, `isLocalPoly_iff`.
- `runs/2026-12-24T0827Z/O/ffbsd/equiv/LocalRev.lean` (general tool for the first two): `FFBSDLocalRev.eval_reverse_charpoly`, `eval_det_iff`, `isLocalPoly_iff_rev`.
- Open: reader B's `TateData` against OpenAI's points and Galois group; Euler product (`runs/2026-12-24T0827Z/O/ffbsd/ROUTE.md`).

## O176 FunctionFieldBSD: reader B's local Galois data against OpenAI's (run 2026-12-24T1027Z)
- `runs/2026-12-24T1027Z/O/ffbsd/compl/ComplSurj.lean` (general tool, Mathlib only): `FFBSDComplSurj.exists_exp_lt`, `cauchySeq_of_le`, `exists_val_eq`, `le_of_tendsto`, `theta_surjective`, `theta_bijective`, `thetaEquiv`, `thetaEquiv_apply`.
- `runs/2026-12-24T1027Z/O/ffbsd/compl/CurveIso.lean`: `FFBSDCurve.thetaB_surjective`, `thetaB_bijective`, `psi_integers`, `psi_surjective`, `psi_bijective`, `psiEquiv`, `psiEquiv_apply`, `psiEquiv_algebraMap`, `psiEquiv_integers`.
- `runs/2026-12-24T1027Z/O/ffbsd/residue/Residue.lean` (general tools in section General): `FFBSDResidue.root_coprime`, `Root.pow'`, `Root.inv`, `root_isIntegralElem`, `root_mem_range`, `root_or_zero`, `qv_eq`, `inB_root`, `inB_sub`, `inB_pow`, `inB_gal`, `root_of_residue`, `oai_of_reader`, `reader_of_residueAction`, `isInertia_iff`, `isGeomFrob_iff`.
- `runs/2026-12-24T1027Z/O/ffbsd/residue/GalLink.lean` (general part: `gal_up`, `gal_down`, `toK'`): `FFBSDGalLink.algK`, `algK_surjective`, the algebraic and normal instances on the algebraic closure, `iota`, `algL`, `towerL`, `iota_integral`, `iota_injective`, `up`, `down`, `exists_geomFrob_iff`.
- `runs/2026-12-24T1027Z/O/ffbsd/tate/TateUnique.lean` (general tool): `FFBSDTateUnique.Lattice`, `lattice_of`, `nsmul_eq`, `ell_ne`, `compat`, `exists_pow_mul`, `pow_add_rel`, `exists_pow`, `extFun`, `extFun_spec`, `extFun_apply`, `extFun_zsmul`, `ext`, `ext_apply`, `tateEquiv`, `tateEquiv_apply`; `FFBSDTateData.equiv`, `equiv_incl`, `equiv_rho`, `rho_symm`, `rhoInv_symm`, `dualEquiv`, `dualEquiv_apply`, `dualEquiv_contra`, `fixed_iff`, `mem_inv_iff`, `charpoly_eq_of_intertwine`, `localPoly_eq`.
- `runs/2026-12-24T1027Z/O/ffbsd/tate/PtEquiv.lean`: `FFBSDPtEquiv.sL`, `symm_left'`, `symm_add'`, `ptEquiv`, `ptEquiv_left`, `ptEquiv_map`, `sL_map`, `tmEquiv`, `tgEquiv`, `tateEquiv`, `tateEquiv_ev`, `tateEquiv_act`.
- `runs/2026-12-24T1027Z/O/ffbsd/tate/TateExists.lean`: `FFBSDTateExists.P`, `incl`, `incl_apply`, `incl_injective`, `range_incl`, `incl_spans`, `module_eq`, `incl_lattice`, `map_congr`, `rhoEnd`, `rho`, `rho_apply`, `incl_equivariant`, `tateData`, `tateData_rho`, `localPoly_eq_tateData`.
- `runs/2026-12-24T1027Z/O/ffbsd/tate/TateChange.lean`: `FFBSDTateChange.gm`, `gm_comp`, `gm_congr`, `tate_bijective`, `tate_intertwine`, `changeEquiv`, `changeEquiv_apply`, `changeEquiv_rho`.
- `runs/2026-12-24T1027Z/O/ffbsd/tate/TateClosure.lean`: `FFBSDTateClosure.j`, `onV`, `onV_apply`, `closureEquiv`, `closureEquiv_apply`, `j_onBar`, `map_onBar`, `closureEquiv_conj`.
- `runs/2026-12-24T1027Z/O/ffbsd/assembly/LocalB.lean`: `FFBSDLocalB.locAlg`, the scalar-tower instance on the algebraic closure, `iotaK`, `Psi`, `gm_injective`, `Psi_rho`, `T`, `E`, `E_apply`, `E_contra`, `fixed_iff_contra`, `mem_inv_iff`, `localPoly_eq_rev`, `reader_localPoly`, `comp_inv`, `mul_cpow`, `euler_factor`.
- Open: Euler product (`runs/2026-12-24T1027Z/O/ffbsd/ROUTE.md`).

## O176 FunctionFieldBSD: the Euler product and the first pieces of the curve model (run 2026-12-24T1227Z)
- `runs/2026-12-24T1227Z/O/ffbsd/euler/EulerB.lean`: `FFBSDEulerB.cast_ne_zero`, `lfun_eq_euler`, `ratEquiv`, `rank_eq`, `rank_order_B`, `reading_ffbsd_rank_B_of_conv`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/SepFinite.lean` (general tool, Mathlib only): `FFCurveFin.finite_of_sep`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/NormFin.lean` (general tool, Mathlib only): `FFCurveFin.isFinite_fromNormalization`, `finite_integralClosure`, `finite_integralClosure_of_subsingleton`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/NormGen.lean` (general tool, Mathlib only): `FFCurveFin.genMap`, `gen_mem`, `preimage_eq_top`, `secIso`, `app_secIso`, `finite_ic`, `isFinite_genMap`, `affine_ic`, `isFinite_genMap_of_stalks`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/SmoothIC.lean` (general tool): `FFCurveFin.affine_ic_of_smooth`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/NormBase.lean` (general tool): `FFCurveFin.isFinite_base`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/NormSmooth.lean` (general tool): `FFCurveFin.norm_dim_le` (with the structure map `FFCurveFin` abbreviation for `fromNormalization ≫ B.π`), `normSmooth`, `normProper`, `genMap_apply`, `from_surjective`, `norm_dim`, `normDim1`, `normProjective`.
- `runs/2026-12-24T1227Z/O/ffbsd/curve/BaseP1.lean` (general tool): `FFCurveFin.p1_dim_one`, `p1_geom`, `baseP1`.
- Open: curve model, the separating-`t` map as a `genMap`, pieces (iv)-(vi) (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`); reader B's convergence on `Re s > 3/2` (background) and universe.

## O176 FunctionFieldBSD: the curve model as an OpenAI `Base` (run 2026-12-24T1427Z)
- `runs/2026-12-24T1427Z/O/ffbsd/curve/SepT.lean` (general tool, Mathlib only): `FFCurveFin.essFiniteType_ff`, `isTranscendenceBasis_X`, `exists_sepT`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/P1FF.lean` (general tool): `FFCurveFin.base_isIntegral`, `iA`, `U0`, `U0_affine`, `U0_nonempty`, `gammaEquiv`, `ffEquiv`, `ffT`, `phiT`, `phiT_finite_sep`, `exists_phi`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/P1Const.lean` (general tool): `FFCurveFin.appLE_of_eq`, `gammaIso`, `gammaIso_const`, `gammaEquiv_apply`, `gammaEquiv_const`, `germ_top_eq`, `phiT_const`, `top_nonempty`, `secIso_top_hom`, `genMap_phiT_π`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/ConstAlg.lean` (general tool, Mathlib only): `FFCurveFin.coeff_mem_of_const`, `irreducible_map_of_const`, `minpoly_eq_map`, `adjoin_linearDisjoint`, `exists_prim`, `algebraic_linearDisjoint`, `isDomain_tensor`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/GeomConn.lean` (general tool): `FFCurveFin.irreducible_of_pb`, `geomConn`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/NormFF.lean` (general tool, Mathlib only): `FFCurveFin.algU`, `secAlgEquiv`, `secNorm`, `isFractionRing_ic`, `normFFEquiv`, `normFFEquiv_algebraMap`, `secNorm_val`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/Model.lean` (general tool): `FFCurveFin.model_of_sepT`, `exists_model`, `modelBase`, `modelBase_X`, `exists_modelBase`, `modelK`.
- `runs/2026-12-24T1427Z/O/ffbsd/curve/ModelConst.lean` (general tool): `FFCurveFin.germ_top_eq_alg`, `secIso_appLE`, `normFF_const`, `modelK_const`.
- Open: places of `modelBase` against readers A and C (rest of piece (v)), transport (piece (vi)); reader B's background convergence and universe.

## O176 FunctionFieldBSD: places of the curve model, reader A's curve, first transport (run 2026-12-24T1627Z)
- `runs/2026-12-24T1627Z/O/ffbsd/places/ValEq.lean` (general tool, Mathlib only): `FFCurveFin.ne_zero_of_val_ne_zero`, `lt_one_of_le`, `eq_one_of_le`, `val_eq_of_le`.
- `runs/2026-12-24T1627Z/O/ffbsd/places/Places.lean` (general tool): `FFCurveFin.fromSpecStalk_cancel`, `spec_cancel`, `vval`, `vval_surj`, `vval_le_one_iff`, `val_const_le_one`, `constR`, `eta_pi`, `sq`, `eta_eq`, `spec_alg_fromSpecStalk`, `eV`, `lmap`, `lmap_closed`, `lmap_fac`, `liftOf`, `liftOf_closed`, `vval_injective`, `existence`, `vval_surjective`, `placeEquiv`, `placeEquiv_apply`, `placesTransport`, `placesTransport_apply`.
- `runs/2026-12-24T1627Z/O/ffbsd/places/ModelPlaces.lean` (general tool): `FFCurveFin.modelKB`, `modelPlaces`, `modelPlaces_vval`, `modelPlaces_le_one_iff`.
- `runs/2026-12-24T1627Z/O/ffbsd/places/CurveA.lean`: `FFBSDCurveA.curveOf`, `nonempty_smoothCurve`, `placesA`.
- `runs/2026-12-24T1627Z/O/ffbsd/places/CurveDataA.lean`: `FFBSDCurveA.curveData`, `curveData_K`, `placesB`, `vval_eq`, `placeA`, `placeAEquiv`, `placeAEquiv_apply`, `complA`, `complA_toKv`.
- `runs/2026-12-24T1627Z/O/ffbsd/trans/TransA.lean` (general tool): `FFBSDTransA.sf`, `Fn`, `hF`, `avB`, `precompEquiv`, `hobj`, `ptsEquiv`, `ptsEquiv_apply`, `eqToHom_ptsMap`, `push_toMul`, `ptMap_avB_toMul`, `ptsEquiv_push`, `algKs`, `isSepClosure_Ks`, `ksEquiv`, `ksEquiv_alg`, `galL`, `galEquiv`, `galEquiv_apply`, `ptsMap_comp`, `push_comp`, `push_id`, `pushEquiv`, `phiS`, `phiS_comp`, `globalEquiv`, `globalEquiv_apply`, `push_congr`, `galPts_eq`, `galAct_eq`, `globalEquiv_gal`.
- `runs/2026-12-24T1627Z/O/ffbsd/trans/ValMap.lean` (general tool, Mathlib only): `FFCurveFin.uniformContinuous_map`, `completionEquiv`, `completionEquiv_coe`.
- `runs/2026-12-24T1627Z/O/ffbsd/trans/LocalA.lean`: `FFBSDLocalA.placeOfX`, `placeEquivK`, `placeEquivK_apply`, `placeOfX_val`, `complK`, `complK_toKv`, `kvsEquiv`, `galvEquiv`, `galvEquiv_apply`, `eD`, `phiL`, `kvsEquiv_alg`, `phiL_comp`, `localEquiv`, `localEquiv_apply`, `galLoc_eq`, `galActL_eq`, `localEquiv_gal`, `sigmaOf`, `sigmaOf_ks`, `locPush_eq`.
- Open: `localEquiv_locPush` (t3), t4, t5 of reader A's Ш transport (`runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`); readers A's and C's rank; reader B's background convergence and universe.

## O176 FunctionFieldBSD: (t3) of reader A's Ш transport over any reader-B curve (run 2026-12-24T1827Z)
- `runs/2026-12-24T1827Z/O/ffbsd/sha/ShaGen.lean` (general tool): `FFBSDShaGen.continuous_galEquiv_symm`, `nonempty_localEmb`, `relB_equivalence`, `ptsEquiv_push_push`, `kvsE`, `galvE`, `galvE_apply`, `kvsE_alg`, `phiG`, `phiG_comp`, `localE`, `localE_apply`, `galLoc_eq`, `galAct_eq`, `localE_gal`, `sigmaG`, `sigmaG_ks`, `sigmaG_comp`, `locPush_eq`, `localE_locPush`.
- Drafts, not in the manifest: `sha/drafts/ShaGenT4.lean` ((t4): `cocB`, `isCocycle_cocB`, `locTriv_cocB`, `shaMap`, `shaMap_injective`, `finite_sha_of`; kernel out of memory), `sha/drafts/LocPushA_kernelOOM.lean` ((t3) over the concrete model), `sha/drafts/ShaA_concrete.lean` ((t5) statement).
- Open: (t4) and (t5) of reader A's Ш (retype `ksEquiv`/`galEquiv`/`globalEquiv` at `Ksep D`, STATE next step 2); readers A's and C's rank; reader B's background convergence and universe.

## O176 FunctionFieldBSD: (t4) and (t5) of reader A's Ш transport (run 2026-12-24T2027Z)
- `runs/2026-12-24T2027Z/O/ffbsd/sha/ShaT4.lean` (general tool): `FFBSDShaT4.appR`, `appR_eq`, `subR`, `subR_eq`, `cocG`, `cocG_apply`, `isCocycle_cocG`, `cob_cocG`, `cob_of_cocG`, `sigE`, `sigE_apply`, `cocB`, `cocB_apply`, `isCocycle_cocB`, `locTriv_cocB`, `shaMap`, `eqvGen_rel`, `shaMap_injective`, `finite_sha_of`.
- `runs/2026-12-24T2027Z/O/ffbsd/sha/ShaA.lean`: `FFBSDShaA.reading_ffbsd_sha_A` (reader A's Ш claim, universe 0; UNIVERSE-SPECIALIZED).
- Open: universe of readers A and B; readers A's and C's rank; reader A's leading; reader B's background convergence.

## O176 FunctionFieldBSD: reader A's rank route, pieces (a1)-(a6) and the place-by-place half of (a7) (run 2026-12-24T2227Z)
- `runs/2026-12-24T2227Z/O/ffbsd/rankA/RANK_A_ROUTE.md`: the route (written before Lean, sized from the build's declarations).
- `RankSplitA.lean` (general tool, Mathlib only): `FFBSDRankSplitA.meromorphicOn_ratFn`, `rank_iff_A`, `card_ne_zero`.
- `TateQZ.lean` (general tool): `FFBSDTateQZ.π`, `gen`, `gen_spans`, `zsmul_gen_dvd`, `smul_gen`, `exists_decomp`, `toTate`, `ofTate`, `equiv`, `equiv_smul`, `readerA_smul`, `tateEquivA`.
- `ResidueA.lean` (general tool): `FFBSDResidueA.aeval_map`, `int_iff`, `max_iff`, `inertia_iff`, `frob_iff`; `ResidueModelA.lean`: `FFBSDResidueModelA.completionEquiv_le_one_iff`, `complK_le_one_iff`, `vsEquiv`, `card_eq`, `inertia_iff_model`, `frob_iff_model`.
- `H1A.lean` (general tool): `FFBSDH1A.tmLin`, `dualEquiv`, `dualEquiv_toRat`, `ptsG`, `globTate`, `h1Glob`, `h1Loc`, `finiteDimensional_h1`; `GalA.lean`: `FFBSDGalA.ptEquiv_symm_galAct`, `ptsG_gal`, `globTate_gal`, `h1Glob_gal`, `sigmaG_rel`, `over_inv`, `h1Loc_gal`.
- `RestrictA.lean` (general tool, Mathlib only): `FFBSDRestrictA.exists_over`; `InvA.lean`: `FFBSDInvA.fixed_iff`, `mem_inertiaInv_iff`, `mem_inv_iff`, `inertiaInv_iff`; `LocalPolyA.lean`: `FFBSDLocalPolyA.localPolyQl_eq`.
- Open: (a7) global half (STATE next step 2); reader A's convergence part (background) and universe; readers A's leading, C's rank.

## O176 FunctionFieldBSD: reader A's rank route, (a7) global half (run 2026-12-25T0027Z)
- `runs/2026-12-25T0027Z/O/ffbsd/rankA/RankA.lean`: `FFBSDRankA.localPolyZ_map`, `int_iff` (general); `localPolyQl_rat`, `hint_iff`, `factor_eq`, `lfun_eq_euler`, `rank_order_of_curve` (over ANY reader-B curve, general tool); `rank_eq`, `cast_ne_zero`; `rank_order_A`, `reading_ffbsd_rank_A_of_conv` (reader A's rank claim at universe 0 given `hint` and `hconv`).
- `runs/2026-12-25T0027Z/O/ffbsd/referee/`: material and referee report on the integrality hypothesis (BACKGROUND; `localPolyZ` FAITHFUL).
- `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`: the universe link for readers A and B (and the Tate, ShaAV readers), sized from the library; not started.
- Open: universe (all FunctionFieldBSD closures at `Type`); the background facts (convergence, integrality) unproved; readers A's leading, C's rank and Ш.
- `runs/2026-12-25T0027Z/O/ffbsd/universe/`: `RingULift.lean` (`CommRingCat.uliftFunctor`, `preservesLimitsOfShape_uliftFunctor`, `preservesColimitsOfShape_uliftFunctor`, `isSheaf_comp_uliftFunctor`), `SpaceULift.lean` (`FFUniv.opensEquiv`, `liftPresheaf`, `isSheaf_liftPresheaf`, `nhdsFunctor`, `stalkIso`, `isLocalRing_stalk`, `liftLRS`), `FieldLower.lean` (`FFUniv.countable_functionField`, `Lowered`, `lower`, `Lowered.hconst`): universe route (v1) and (v2) through locally ringed spaces.

## O176 FunctionFieldBSD: universe route piece (v2), the lift of schemes and its essential image (run 2026-12-25T0227Z)
- `runs/2026-12-25T0227Z/O/ffbsd/universe/MapULift.lean`: `FFUniv.liftHom`, `stalkMap_liftPHom`, `liftFunctor`, `fullyFaithfulLiftFunctor`.
- `SpecULift.lean`: `specComp`, `specComp_base_apply`, `isLocalization_ulift`, `isIso_stalkMap_specComp`, `specIso`.
- `SchemeULift.lean`: `isOpenImmersion_liftHom`, `liftScheme`, `schemeLift`, `fullyFaithfulSchemeLift`, `schemeSpecIso`.
- `HomeoSheaf.lean`: `homeoOpens`, `isSheaf_homeo`, `homeoStalkIso` (along a homeomorphism across universes).
- `LowerULift.lean`: `shrinkPresheaf`, `isSheaf_shrinkPresheaf`, `lowerLRS`, `liftLowerIso`.
- `LowerScheme.lean`: `isOpenImmersion_of_liftHom`, `lowerScheme`, `liftLowerSchemeIso`, `mem_essImage_schemeLift`.
- `SmallScheme.lean`: `small_of_affineCover`, `small_sections_of_affineCover`, `mem_essImage_of_affineCover`, `mem_essImage_of_finiteType`.
- `BaseULift.lean`: `specLiftIso`, `mem_essImage_of_isProper`, `lowerOver` (first step of (v3)).
- Open: (v3) group structure, properness, geometric integrality along the lowering; (v4) points and Ш; then the readers' claims at every universe.

## O176 FunctionFieldBSD: universe route piece (v3), and (v4) points and Galois action (run 2026-12-25T0427Z)
- `runs/2026-12-25T0427Z/O/ffbsd/universe/PullbackULift.lean`: `FFUniv.mem_essImage_iff_small`, `mem_essImage_of_openCover`, `small_top_pullback`, `mem_essImage_pullback`, `isAffine_schemeLift`, `preservesLimit_cospan`.
- `GrpULift.lean`: `overLift`, `overLiftFF`, `lowerRepr`, `grpLower`, `ptsMulEquiv`.
- `PropULift.lean`: `homeoLift`, `lift_base_eq`, `isClosedMap_of_lift`, `universallyClosed_of_lift`, `isIntegral_of_lift`, `geometricallyIntegral_of_lift`.
- `FiniteTypeULift.lean`: `isOpenImmersion_schemeLift_map`, `locallyOfFiniteType_of_lift`.
- `SeparatedULift.lean`: `isClosedImmersion_of_lift`, `isSeparated_of_lift`, `isProper_of_lift`.
- `AVLower.lean`: `baseIso`, `exists_lower`, `lowX`, `lowF`, `lowE`, `overIso`, `lowerAV`, `ptsLower`.
- `SpecNat.lean`: `specComp_naturality`, `schemeSpecIso_naturality`, `specLiftIso_naturality`, `ptsObjIso`, `precompMulEquiv`, `overIsoAV`, `ptsEquivLower`, `ptsObjIso_ptsMap`, `ptsEquivLower_ptsMap`.
- `GalLower.lean`: `ksEquivU`, `galEquivU`, `ptsKs`, `ptsKs_galPts`. `PlaceLower.lean`: `placeEquivU`, `continuous_galEquivU_symm`.
- `ComplLower.lean`: `continuous_of_valued_eq`, `withValEquivU`, `kvEquivU`, `kvEquivU_toKv`, `kvsEquivU`, `galvEquivU`, `localEmbU`, `localEmbU_over` ((v4b)).
- `ShaLower.lean`: `mksEquiv`, `locEquiv`, `galPts_mksEquiv`, `locPush_locEquiv`, `galLoc_locEquiv`, `cocLower`, `locTriv_cocLower`, `shaLower`, `shaLower_injective`, `finite_sha_of_lower` ((v4c)).
- `ShaAUniv.lean`: **`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`** (reader A's Ш claim at every universe).
- Open: reader B's Ш at every universe; the rank claims at every universe; the Tate and ShaAV readers.

## O176 FunctionFieldBSD: reader B's half of the universe route (run 2026-12-25T0627Z)
- `runs/2026-12-25T0627Z/O/ffbsd/universe/SmoothULift.lean`: `FFUniv.locally_ssrd_of_equiv`, `smoothOfRelativeDimension_of_lift` (general).
- `CurveLower.lean`: `kLow`, `ekLow`, `exists_lowerC`, `lowC`, `lowStr`, `lowEC`, `ptC`, `ptHomeo`, `isClosed_ptC`, `stalkEquiv`, `lowerCurve`.
- `CurveFFLower.lean`: `stalkIsoL_specializes` (general), `stalkEquiv_specializes`, `ptC_generic_inseparable`, `ffEquiv`, `ffEquiv_algebraMap`.
- `CurveComplLower.lean`: `hos_eq_maximalIdeal`, `valuation_transport` (general), `hv_transport`, `placeEquivB`, `hv_val`, `withValB`, `kvB`, `kvB_alg`.
- `ShaLowerB.lean`: `toA`, `toB`, `lowerAVB`, `mksB`, `galAct_mksB`, `lxB`, `lxB_alg`, `locB`, `gxB`, `galAct_locB`.
- `ShaBLower.lean`: `sigmaLow`, `ptMap_locB`, `mksB_galAct`, `cocB`, `isCocycle_cocB`, `sigmaLow_over`, `locTriv_cocB`, `shaLowerB`, `shaLowerB_injective`, `finite_sha_of_lowerB`.
- `ShaBUniv.lean`: **`FFBSDShaBUniv.reading_ffbsd_sha_B_univ`** (reader B's Ш claim at every universe).
- Open: the rank claims at every universe (readers A and B); the leading claims; the Tate and ShaAV readers.

## O176 FunctionFieldBSD: both rank claims at every universe (run 2026-12-25T0827Z)
- `runs/2026-12-25T0827Z/O/ffbsd/universe/RankLowerA.lean`: `FFUniv.localPoly_congr` (general), `continuous_kvEquivU`, `kvEquivU_le_one`, `kvsEquivU_alg`, `aeval_kvsEquivU`, `int_iffU`, `max_iffU`, `vsEquivU`, `card_placeEquivU`, `inertia_iffU`, `frob_iffU`, `localEmbD`, `localEmbD_emb`, `localEmbD_over`, `lowerChoice`, `mem_inertia_lower`, `lowerFamily`, `lowerFamily_apply`, `ringChar_eq`, `tateHom`, `ptsKsAdd`, `ptsKsAdd_galPts`, `tateEquiv`, `tateEquiv_galTate`, `h1Equiv`, `h1Equiv_galH1`, `mem_inertiaInv_lower`, `localPolyQl_lower`, `localPolyZ_lower`, `lfun_lower`, `hint_lower`, `rankAK_lower`.
- `RankAUniv.lean`: `FFBSDRankAUniv.rank_order_A_univ`, **`reading_ffbsd_rank_A_univ_of_conv`**.
- `RankLowerB.lean`: `FFUniv.mapRingEquiv_le_one`, `isIntegralElem_congr`, `localPoly_congrB` (general); `qv_congr`, `intIsoV`, `intHom_intIsoV`, `inB_congr`, `inMax_congr`, `inertia_congr`, `frob_congr` (variable curves); `eV`, `rhoLow`, `rhoLow_apply`, `inclLow`, `inclLow_apply`, `range_inclLow`, `spans_low`, `lattice_low`, `inclLow_equivariant`, `lowerTateG`, `h1B`, `dual_lower`, `contra_lower`, `mem_inv_lower`, `localPoly_lowerTateG` (variable objects); `kvB_le_one`, `qv_lower`, `inertia_lower`, `frob_lower`, `tgB`, `tgB_act`, `lowerTate`, `localPoly_lowerTate`, `lfun_lowerB`, `rank_lowerB`.
- `RankBUniv.lean`: **`FFBSDRankBUniv.reading_ffbsd_rank_B_univ_of_conv`**.
- Open: the background facts (reader A's integrality, the convergence parts), the leading claims, the Tate and ShaAV readers at every universe.
- ShaAV reader A at every universe (`runs/2026-12-25T0827Z/O/shaav/universe/`): `SAVLowerGen.lean` (`SAVUniv.toF`, `toS`, `lowerS`, `acE`, `acE_alg`, `galAut`, `galAutInv`, `galE`, `galE_apply`, `galE_symm_apply`, `continuous_galE_symm`, `acE_comp`, `ptsE`, `ptsE_map`, `ptsE_act`, `ptsE_symm_act`, `cocLow`, `h1Low`, `h1Low_mk`, `h1Low_zero`, `h1Low_injective`, `jLow`, `acE_jLow`, `galRes_jLow`, `h1Low_res`); `SAVInf.lean` (`small_numberField`, `instNumberFieldShrink`, `infEquiv`, `wabsE`, `norm_wabsE`, `continuous_wabsE`, `continuous_wabsE_symm`, `cE`, `cE_alg`). Open: (s6) finite places, (s7) assembly.
- ShaAV, end of run 0827Z: `SAVFin.lean` (`SAVUniv.idealE`, `intValuation_transport`, `valuation_transport_dd` (general), `withValF`, `valued_withValF`, `fE`, `fE_alg`); `SAVAssembly.lean` (`finEquiv`, `hK`, `fEk`, `fEk_alg`, `jinfLow`, `jfinLow`, `jinfLow_apply`, `jfinLow_apply`, `hk`, `mem_sha_lower`, `sha_finite_of_lower`, **`reading_univ_of_claim0`**); `SAVUnivA.lean` (**`SAVUnivA.readerA_claim_univ`**).

## O176 TateDivisorsSurface reader B: universe route, pieces (u1)-(u2) (run 2026-12-25T1027Z)
- Route: `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md` (u1)-(u5).
- `runs/2026-12-25T1027Z/O/tate/universe/ExtInj.lean`: `UnivExtInj.SubobjectsFrom`, `subobjectsFrom_id`, **`preservesInjectiveObjects_of_separator`**, `mapExt_bijective_of_separator`, `extEquivOfSeparator`, `extEquivOfSeparator_apply`.
- `SheafComposeExact.lean`: `UnivSheafCompose.preservesColimit_comp_of`, **`preservesColimitsOfShape_sheafCompose`**, `preservesLimitsOfShape_sheafCompose`, `preservesFiniteColimits_sheafCompose`, `preservesFiniteLimits_sheafCompose`.
- `SheafUlift.lean`: `UnivSheafUlift.hasLimitsBig`, `hasColimitsBig`, `preservesLimitsForgetBig`, `preservesFilteredColimitsForgetBig`, `bigTop`, **`hasSheafifyBig`**, **`preservesSheafificationUlift`**, `ul`, `preservesFiniteLimits_ul`, `preservesFiniteColimits_ul`, `smallTop`, `isGrothendieckAbelianBig`.
- `SepUlift.lean`: `UnivSepUlift.UL`, `freeYonedaUliftIso`, `isSeparator_of_iso`, `intV`, `isSeparator_ul_int`, `sheafFreeYonedaIso`, `hasCoproductsSmall`, `hasCoproductsBig`, `sepSmall`, **`isSeparator_ul`**.
- `SubUlift.lean`: `UnivSubUlift.shrinkP`, `shrinkPIso`, `shrinkS`, **`shrinkSIso`**, **`subobjectsFrom_ul`**, `preservesInjectiveObjects_ul`, **`extEquivUl`**, `extEquivUl_apply`.
- `SiteLift.lean`: `UnivSiteLift.sheafLiftEquiv`, `isGrothendieckAbelianLift`, `liftAll`, **`extEquivLiftAll`**.
- Open: (u3b) the dense subsite of lifted étale schemes, (u4) reader B's objects, (u5) lowering and assembly.

## O176 TateDivisorsSurface reader B: universe route, piece (u3) (run 2026-12-25T1227Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` (revised (u3): through the small affine étale sites).
- `runs/2026-12-25T1227Z/O/tate/universe/EtaleULift.lean`: `UnivEtale.etale_comp`, `etale_ulift_iff`, `liftOpen`, `mem_liftOpen`, `appLE_lift`, `lift_base_apply`, `liftOpen_le`, `isOpenImmersion_lift`, `isAffineOpen_liftOpen`, `etale_hQ`, **`etale_lift_iff`**, `etale_lift`.
- `AffineEtaleULift.lean`: `UnivAffineEtale.specComp_nat`, `specIsoNat`, `specIsoNat'`, `liftObj`, `liftObj_hom`, `liftAE`, `faithful_liftAE`, `full_liftAE`, **`mem_essImage_of_lft`**, `small_left`, `essSurj_liftAE`, `isEquivalence_liftAE`, **`equivAE`**.
- `AffineEtaleSite.lean`: `UnivAffineEtale.mem_smallEtale'`, **`mem_topology_iff`**, `dn`, `dn_comap`, **`liftAE_isDenseSubsite`**, `equivAE_inverse_isDenseSubsite`, **`sheafEquivAE`**.
- `EtaleSheafULift.lean`: `UnivEtaleSheaf.isEquivalence_affine`, `affineEquiv`, `hasLimits0`, `hasLimits1`, `hasSheafify0w`, `grothendieckJU`, `congrJU`, `chain`, `liftSh`, **`extEquivLift`**.
- `ConstULift.lean` ((u4), first object): `UnivConstLift.pushConst`, `invConst`, `ZZ`, `ZZw`, `ulZZ`, `hasSheafifySmall`, `chainZZ`, **`liftZZ`**.
- Open: (u4) reader B's `Gm`, `mu`, Kummer sequence and the rest along `liftSh`, (u5) lowering and assembly.

## O176 TateDivisorsSurface reader B: universe route, piece (u4), objects and Kummer boundary (run 2026-12-25T1427Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-25T1427Z".
- `runs/2026-12-25T1427Z/O/tate/universe/GmULift.lean`: `UnivGmLift.pushSh`, `invSh`, `shY`, `shL`, **`chainSh`**, `unitsF`, `unitsUliftEquiv`, `unitsUlift`, `uliftUlift`, `ringsAE`, `gammaAE`, `ringsLift`, `unitsPresheaf`, `Gm`, `ulGm`, `unitsAE`, `chainGm`, **`liftGm`**, `mu`, `additive_liftSh`, `preservesFiniteLimits_liftSh`, `preservesFiniteColimits_liftSh`, **`liftMu`**.
- `KummerULift.lean`: `UnivKummerLift.kummer`, `liftMu_hom_ι`, **`liftKummer`**, **`extEquivLift_comp_extClass`**, **`liftDelta`**, `trans`, `liftMu_trans`, `extEquivLift_comp_mk₀`.
- `TestGm.lean`: reader B's `unitsPresheaf`, `Gm`, `mu`, `kummer` by `rfl`; `gmB`, `muB`, `deltaB` at reader B's universe 0.
- Open: (u4) the pullback (`pull`, `pullH`, `gmMap`, `muMap`, `constMap`), `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`; (u5).

## O176 TateDivisorsSurface reader B: universe route, piece (u4), the pullback (run 2026-12-25T1627Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-25T1627Z".
- `runs/2026-12-25T1627Z/O/tate/universe/EtLift.lean`: `UnivEtLift.liftEtObj`, **`liftEt`**, `specLift`, `liftEt_isCoverDense`, **`liftEt_isDenseSubsite`**, `midEquiv`, `resLift`, `resAE`, **`midInv`**.
- `BaseLift.lean`: `UnivBaseLift.mem_essImage_of_isOpenImmersion`, `mem_essImage_of_cover`, `mem_essImage_pullback'`, **`preservesLimit_cospan'`**, `bcLift_nat`, **`bcLift`**, `liftEtU`, `siteMapU`, **`siteLift`**.
- `PushLift.lean`: `UnivPushLift.cont_liftEtU`, **`chainInvU`**, `isIso_iterated`, `resSquare`, `invSquare`, `pushSq`, `pullSq`, **`isIso_pullSq`**, `pushSqUl`.
- `UlPull.lean` (Mathlib only): `UnivUlPull.isIso_mate_change₁`, `isIso_mate_change₂`, `isIso_mate_sqSh`, `isIso_mate_sqLan`, `isIso_vComp`, `vComp_app`, `sqU`, **`isIso_mate_sqU`**.
- `PullLift.lean`: `UnivPullLift.isIso_hComp`, `sqUl`, `pushSqLift`, `pullBig`, `adjBig`, `pullSqLift`, `pullSqLift_eq`, **`isIso_pullSqLift`**, **`pullLiftIso`**.
- `TestPull.lean`: reader B's `J`, `siteMap`, `push` by `rfl`; `pullLiftB`, `pullLiftB0`.
- `PullHLift.lean`: `UnivPullHLift.pullExt_lift`, `extEquivLift_apply`, `pullLiftB`, `hL`, `kappaL`, **`pullH_lift`**.
- Open: `kappaL g = constMap (L.map g)`; `gmMap`, `muMap` along the lift; `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`; (u5).

## O176 TateDivisorsSurface reader B: universe route, piece (u4), `constMap` and `pullH` (run 2026-12-25T1827Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-25T1827Z".
- `runs/2026-12-25T1827Z/O/tate/universe/KappaGen.lean` (Mathlib only): `UnivKappa.cmap`, `homEquiv_cmap`, **`cmap_lift`**, `secSq`, **`mate_constantCommuteCompose_inv`**, `isIso_mate_secSq`, `mateEquiv_symm_vcomp`, `isIso_hComp'`, `mate_id_app`, **`sections_pushSq`**.
- `KappaLift.lean`: `UnivKappaLift.isTerminalOfIsIso`, `isTerminal_liftTop`, `topMap`, **`alphaInv`**, `sigC`, `sigU`, **`sig`**, `uZ`, `mateSig`, **`ell`**, **`homEquiv_ell_inv`**, `tauG`, `constMap_eq`, `isTerminal_liftSiteTop`, `sections_invSquare`, `sections_pushSqB`, `kappaE`, **`kappaE_eq`**, `kappaE'_eq`, `cancel_map`, `hE`, `pullH_eq`, `pullH_liftK`, `hE_map`, **`pullH_lift`**.
- Open: `liftDelta` with `ell`; `gmMap`, `muMap` along the lift; `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`; (u5).

## O176 TateDivisorsSurface reader B: universe route, piece (u5), the surface hypotheses and `K` (run 2026-12-25T2027Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-25T2027Z".
- `runs/2026-12-25T2027Z/O/tate/universe/ProjULift.lean` (Mathlib only): `UnivProjLift.irr_le`, `comap_comap`, `homeo`, `map_eq_of_id`, `localRingHom_comp_eq`, `comapStructureSheaf_comp_apply`, `comapStructureSheaf_comp_eq`, `secEquiv`, `topIso`, `secIsoApp`, `secIso`, `lrsIso`, **`projLiftIso`**.
- `ProjProd.lean` (Mathlib only): `UnivProjProd.φ`, `g`, `str`, `h`, **`isClosedImmersion_h`** (any `Algebra Z R`, `R Z : Type u`).
- `ProjectiveLower.lean` (Mathlib only): `UnivProjectiveLower.gmap`, `projZ`, `liftSpecZTerminal`, `liftProdIsLimit`, **`liftProd`**, **`projective_lower`**.
- `SurfaceLower.lean` (Mathlib only): `UnivSurfaceLower.finiteType_zero`, **`lower_surface`**.
- `TestSurface.lean` (`Closure.UnivReaderLower`, OpenAI's library and reader B's file): **`reader_lower`**.
- `AlgClosureLower.lean` (Mathlib only): `UnivAlgClosureLower.acK`, `acK_alg`, `autLow`, `autUp`, **`autE`**.
- `KummerEll.lean` ((u4)(a)): `UnivKummerEll.liftDelta_gen`, **`liftDelta_ell`**.
- Open: `gmMap`, `muMap` along the lift; `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`; the assembly.

## O176 TateDivisorsSurface reader B: universe route, piece (u4), `gmMap` and `muMap` (run 2026-12-25T2227Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-25T2227Z".
- `runs/2026-12-25T2227Z/O/tate/universe/SheafifyLift.lean` (Mathlib only): `UnivSheafifyLift.iota`, `iota_comp`, `ext_iota`, `MP`, `wr`, `nU`, `nU_fac`, `comp_hom_assoc`, `ext_compose`, `NQ`, `cQ`, `ext_lift`, `tMap`, `tMap_fac`, `eHom`, `iota_eHom`, `eHom_fac`, `ext_sheafify_dense`, `betaP`, `eInv`, `eInv_fac`, `eHom_eInv`, `eInv_eHom`, **`eIso`**, **`eIso_fac`**.
- `GmEll.lean`: `UnivGmEll.isCoverDense_liftEtU`, `isLocallyFull_liftEtU`, `theta`, **`eGm`**, **`eGm_fac`**, `muOf`, `muOf_hom_ι`, `kummerOf`, `liftDelta_of`, `muOf_trans`.
- `GmMapLift.lean`: `UnivGmMapLift.homEquiv_mate`, `iota_natural`, `kernel_square`, `toSheafify_homEquiv_symm`, `transpose_gmMap`, `exch`, `tail_cancel`, `invSquare_sections`, `iota_pushSq`, `units_square`, `iota_pushSq_hom`, `transpose_lift`, **`gmMap_lift`**, **`muMap_lift`**.
- `PicLift.lean`: `UnivPicLift.hGm`, `hMu`, **`pullH_gmMap_lift`**, **`pullH_muMap_lift`**, **`extClass_lift`**.
- `TlLift.lean`: `UnivTlLift.precompIso`, `postcompIso`, `hMuEquiv`, `hMuEquiv_apply`, **`hMu_trans`**, **`h2Equiv`**, `h2Equiv_apply`, `piEquiv`, **`mem_tl_iff`**; `TlEquiv_draft.lean` (NOT compiled): `tlEquiv`, `tlEquiv_apply`.
- Open: `Xbar`, the `Tl` equivalence, `cl`, `clZ`, `clQ`, `gal` along the lift (and reader B's `pullH` along an isomorphism of schemes); the assembly.

## O176 TateDivisorsSurface reader B: universe route, `cl`/`gal` levels, claims transport (run 2026-12-26T0027Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-26T0027Z".
- `runs/2026-12-26T0027Z/O/tate/universe/TlEquiv_draft.lean` (NOT compiled: kernel memory; bisection variants in `bisect/`): `UnivTlLift.mem_tl_symm`, `mem_lift`, `tlEquiv`, `tlEquiv_val`, `tlEquiv_apply`.
- `ClaimTransport.lean` (`Closure.TateClaimTransport`, Mathlib only): `TateClaimTransport.clZ`, `clQ`, `clZ_comm`, `clQ_comm`, `gal_comm_bc`, `image_fixed`, **`integral_iff`**, **`rational_iff`**.
- `ClLift.lean` (`Closure.UnivClLift`): `UnivClLift.clFam`, `clFam_eq_cl`, **`clFam_lift`**, `galFam`, `galFam_eq_galPi`, **`galFam_lift`**.
- Open: `tlEquiv`; reader B's `pullH` functorial at every universe (along an isomorphism of schemes); `Xbar` along the lift; the assembly through `integral_iff`, `rational_iff`.

## O176 TateDivisorsSurface reader B: universe route, `Tl`, pullback laws, `X_K̄` (run 2026-12-26T0227Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-26T0227Z".
- `runs/2026-12-26T0227Z/O/tate/universe/TlEquiv.lean` (`Closure.UnivTlEquiv`): `UnivTlLift.subEquiv` (general), `subEquiv_apply`, `subEquiv_symm_apply`, `mem_lift`, `mem_tl_symm`, **`tlEquiv`**, `tlEquiv_val`, `tlEquiv_apply`, `tlEquiv_symm_val`.
- `BConst.lean` (`Closure.UnivTateBConst`): `UnivTateBConst.M`, `mZ`, `rB`, `rB_canonical`, `constMap_rB`, `inv_constMap` (every universe).
- `BFunctor.lean` (`Closure.UnivTateBFunctor`): `toSheafify_homEquiv_symm`, `transpose_gmMap`, `transpose_app`, `eps`, `pushIso`, `adjC`, `theta`, `transpose_theta`, `transpose_adjC`, `pushIso_app`, `units_comp`, `gm_compat`.
- `BInv.lean` (`Closure.UnivTateBInv`): `pullH_eq`, `chain`, `rB_compat`, `const_compat`, `pullH_comp_of`, **`pullH_comp`**, `mu_square`, `mu_compat`, **`pullH_comp_mu`**.
- `BId.lean` (`Closure.UnivTateBId`): `pullExt_id` (general), `mu_square`, `fstIso`, `bcId`, `eSid`, `pushId`, `adjId`, `iota`, `transpose_iota`, `pushId_inv_app`, `units_id`, `gm_id`, `rB_id`, `const_id`, `mu_id`, **`pullH_id`**, **`pullH_id_mu`**.
- `BIsoH.lean` (`Closure.UnivTateBIsoH`): `subEquiv`, `subEquiv_apply`, **`pullHIso`**, `pullHIso_apply`, `pullHIsoMu`, `h2Iso`, `piIso`, `mem_iso`, `mem_iso_symm`, **`tlIso`**, `tlIso_apply`.
- `XbarLift.lean` (`Closure.UnivXbarLift`): `UnivSpecNat.specComp_naturality`, `schemeSpecIso_naturality`, `specLiftIso_naturality` (copied from run 0427Z), `ring_square`, `eq_snd`, `eq_fst`, `xbarMap`, `isIso_xbarMap`, **`xbarIso`**, `xbarIso_hom_iso`, `xbarIso_fst`, `xbarIso_snd`, `aut_square`, **`xbarIso_conj`**.
- Bisection: `bisect/B1.lean`, `B1.result` (run 0027Z's A12 kill came from `left_inv`/`right_inv`).
- Open: `hGmEquiv`; `delta_pull` at every universe; the assembly through `integral_iff`, `rational_iff`.

## O176 TateDivisorsSurface reader B: the assembly of the universe route (run 2026-12-26T0427Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`, section "Status after run 2026-12-26T0427Z".
- `runs/2026-12-26T0427Z/O/tate/universe/DeltaPull.lean` (`Closure.UnivTateBDeltaPull`): `kummerMap`, **`delta_pull`** (every universe).
- `Assembly.lean` (`Closure.UnivTateBAssembly`): `hGmEquiv`, `hGmEquiv_apply`, `clFam_pull`, `clFam_comp`, `tlLiftIso`, `tlLiftIso_apply`, `kummer_of_iso`, **`cl_square`**, **`gal_square`**, `gal_val`, **`phi`**, `phi_apply`, **`psi`**, `psi_apply`, `psi_val`, `hℓ₀`, `hℓK`, **`psi_cl`**, **`psi_gal`**.
- Drafts, NOT compiled: `Transport_draft.lean` (`integral_transport`, `rational_transport`, `psi_gal'`, `integral_lift`, `rational_lift`), `Claims_draft.lean` (`closure_B_integral_univ`, `closure_B_rational_univ`).
- Bisection: `bisect/V1.lean` (markers; `psi` killed), `T1.lean` (instance terms identical), `T2.lean` (over variables passes), `V2.lean`, `V3.lean` (markers; `integral_transport` killed), `T3.lean` (the identification of reader B's `clZ` with `TateClaimTransport.clZ`: passes with `skipKernelTC`, killed without), `T4.lean` (prints both; output `T4_out.txt`, not yet read).
- Open: the transport (STATE exact next step 2).

## O176 TateDivisorsSurface reader B: the transport of the claims (run 2026-12-26T0627Z)
- Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`; last step = transport of both claims along `(Φ, Ψ, β)` (run 0427Z's `UnivTateBAssembly.phi`, `UnivTateBAssembly.psi`, `psi_cl`, `psi_gal`).
- `runs/2026-12-26T0627Z/O/tate/universe/ClaimTransportPi.lean` (`Closure.TateClaimTransportPi`, Mathlib only): `clZ`, `clQ`, `clZ_comm`, `clQ_comm`, `gal_comm_bc`, `image_fixed`, **`integral_iff`**, **`rational_iff`** at the shape of reader B's `Tl` (submodule of `∀ n, E n`).
- `Transport.lean` (`Closure.UnivTateBTransport`): `tmul` (general, one object), `clZ_tmul` (reader B, one object), **`clZ_comm`** (two objects, by rewriting), **`integral_transport`**.
- Bisection: `bisect/A.lean` (reader-B-terms tmul: kernel kill), `B.lean` (shape-matched `clZ` = reader B's by `rfl`), `E`, `F`, `H` (instances one at a time), `G` (one object: passes), `J`, `C3`, `P`, `Q` (two objects: kernel kill), `K` (skipKernelTC: passes), `L`, `M3`, `R`, `U` (pieces at two objects: pass), `T` (rewrite then exact: elaborator timeout), `W` (one-object instantiation: passes), `X` (markers copy of `Transport.lean`), `V` (instantiated type printed), `Y` (`clQ_tmul`, end of run).
- Open: `rational_transport`; `integral_lift`, `rational_lift`; `closure_B_integral_univ`, `closure_B_rational_univ` (STATE exact next steps 2, 3).

## O176 TateDivisorsSurface reader B: both claims at every universe (run 2026-12-26T0827Z)
- `runs/2026-12-26T0827Z/O/tate/universe/Transport.lean` (`Closure.UnivTateBTransport`, replaces run 0627Z's file in the manifest): run 0627Z's integral half plus `tmulQ`, `tmulQ'` (general, one object), `clQ_tmul'` (reader B, one object), **`clQ_comm`** (`AlgebraTensorModule.ext`), `bc_comm` (general, over variables), `gal_comm_bc`, **`rational_transport`**.
- `Lift.lean` (`Closure.UnivTateBLift`): `psi_gal'`, **`integral_lift`**, **`rational_lift`** (run 0427Z's `UnivTateBAssembly.phi`, `psi`, `psi_cl`, `psi_gal` into the transports).
- `Claims.lean` (`Closure.UnivTateBClaims`): **`closure_B_integral_univ`**, **`closure_B_rational_univ`** (`UnivReaderLower.reader_lower`, OpenAI's frozen `Comparator.tate_divisors_surface_integral`/`tate_divisors_surface`, `TateBClose.integral_of`/`rational_of`, then the lift). Local `COVERAGE 2/2` (`coverage_local.txt`).
- Bisection: `bisect/A.lean` (`ext` with scalar form: timeout), `B.lean` (coercions), `C.lean` (`clQ_comm` passes; `ext` for the Galois square: timeout), `D.lean` (`bc_comm` instantiated: passes), `AsmM.lean` (markers copy of run 0427Z's `Assembly.lean`: memory kill in `hGmEquiv` without swap).
- Open for the TateDivisorsSurface verdict: CI count (51928150276), two-kernel replay, reader A, excerpt check.

## O176 TateDivisorsSurface reader A: route pieces a0-a3 (run 2026-12-26T1027Z)
- `runs/2026-12-26T1027Z/O/tate/A/slice/Shriek.lean` (`Closure.SliceShriek`, general, Mathlib only): `eFun` (presheaf extension by zero along `Over.forget U`, `∐_{φ : V ⟶ U} P(V, φ)`), `map_ι_eq`, **`eAdj`**, **`preservesFiniteLimits_eFun`** (AB4), `jShriek`, **`jAdj : jShriek ⊣ J.overPullback A U`**, exactness of both, **`extShriekEquiv`**.
- `ShriekFree.lean` (`Closure.SliceShriekFree`): `HomEquiv`, `isoOfHomEquiv`, `freeYonedaHomEquiv`, `constHomEquiv`, `shriekHomEquiv`, **`shriekConstIso`**, `extPreIso`, **`extFreeYonedaEquiv`**.
- `FreeUlift.lean` (`Closure.SliceFreeUlift`): `zObj` (`(yoneda U ⋙ uliftFunctor ⋙ free)^sh`), `zHomEquiv`, `zIso`, **`extZEquiv : Ext (zObj J U) F n ≃+ Sheaf.H (F.over U) n`**.
- `inst/TateAH.lean` (`Closure.TateAH`): **`hhEquiv`** (reader A's `HH` = `Sheaf.H` of the slice); `inst/TateASlice.lean` (`Closure.TateASlice`): **`hhBig`** (slice = big étale site of `X`, `SheafHTransport.hEquiv`); `inst/TateAHyp.lean` (`Closure.TateAHyp`, a0): `isProjectiveOver_of`, `smooth_of`, `cast_ne_zero_of`.
- `small/SmallBig.lean` (`Closure.SmallBig`, a3): `isContinuous_restrictedTopology`, `etale_isContinuous`, `etale_isCocontinuous`, `lanEvaluationIsoColim'`, `isFiltered_costructuredArrow_op`, **`lan_preservesFiniteLimits_of_flat'`**, `res`, `ext`, `adj`, `isTerminalTop`, `extHomEquiv`, **`extConstIso`**, **`hSmallBig`**; `inst/TateASmall.lean` (`Closure.TateASmall`): **`hhSmall`**; `inst/TateAB.lean` (`Closure.TateAB`): `chgUnivAdd`, **`hhB`** (reader A's `HH` of `X` = reader B's `Hn X` of `bSheaf f F`); `coeff/TateAGm.lean` (`Closure.TateAGm`): `compat`, `step1`-`step4`, `preIso`, **`gmIso`**, `bFun` (exact, additive), **`muIso`**.
- Open for reader A: a5 (naturality of `hhB`, the Kummer class) (`𝔾_m`, `μ`, Kummer class), a6 (naturality, Galois), a7 (transport to reader B's proved claims).

## O176 TateDivisorsSurface reader A: piece a5, naturality in the sheaf and the Kummer class (run 2026-12-26T1227Z)
- `runs/2026-12-26T1227Z/O/tate/A/nat/ExtNat.lean` (`Closure.ExtNat`, general, Mathlib only): `chgUniv_hom`, **`chgUniv_comp`**, **`mapExactFunctor_chgUniv`**, `chgUniv_mapExactFunctor`, **`comp_mk₀_inv_natIso`**, `mk₀_comp_comp`, `mapExactFunctor_comp_right`.
- `runs/2026-12-26T1227Z/O/tate/A/nat/TateANat.lean` (`Closure.TateANat`, general): **`extZEquiv_comp`**, `extEquiv_comp`, **`hEquiv_comp`**, `hEquivU_comp`, **`hEquivU_symm_comp`**, **`hSmallBig_comp`**.
- `runs/2026-12-26T1227Z/O/tate/A/nat/TateANatB.lean` (`Closure.TateANatB`, imports `Closure.TateAGm`): `class_eq`, `hhBig_comp`, `hhSmall_comp`, **`hhB_comp`**, `hhB_mk₀`, `hhB_extClass`, `muIso_hom_ι`, `bFun_kum`, **`kummerIso`**, **`muIso_trans`**, **`TateANatB.phi`**, **`TateANatB.psi`**, **`psi_tr`**, **`psi_kummer`**.
- Depends on: run 2026-12-26T1027Z's `TateAB.hhB`, `TateAGm.gmIso`, `muIso`, `bFun` and the general `SliceShriek`, `SmallBig`, `ExtTransport`. Used by: a6 (naturality in the scheme) and a7 (transport to reader B's proved claims), next.
- `runs/2026-12-26T1227Z/O/tate/A/gal/TateAGal.lean` (`Closure.TateAGal`, imports both readings): `xk_left`, `proj_left`, **`galAut_left`** (`(ReaderTateA.galAut f σ).left = ReaderTateB.conj f K σ`).

## O176 TateDivisorsSurface reader A: piece a6, naturality in the scheme reduced to one equation (run 2026-12-26T1427Z)
- `runs/2026-12-26T1427Z/O/tate/A/pull/PullNat.lean` (`Closure.PullNat`, general tool, Mathlib only): `unitMap`, **`eq_unit`** (a transport natural for composition on the right is composition with its unit map), **`pull_nat`** (naturality in the object from one equation of unit maps).
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAPull.lean` (`Closure.TateAPull`, imports `Closure.TateANatB`): `unitB`, **`hhB_pull`** (reader A's `pull γ` is reader B's `pullH γ.left (α.app F)` under `hhB`, given `α` and the unit equation).
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAAlpha.lean` (`Closure.TateAAlpha`, imports `Closure.TateAGm`): `Φ`, `qApp`, **`q`** (`V ×_Y Y' ⟶ V`), `isContinuous_Φ`, **`beta`**, **`alpha`**, `alpha_app`, `homEquiv_alpha`.
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAPullB.lean` (`Closure.TateAPullB`, imports both): `UnitEq`, `GmEq`, **`hhB_pull_beta`**, **`mu_compat`**, **`phi_pull`**, **`psi_pull`**.
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAGmSec.lean` (`Closure.TateAGmSec`, imports `Closure.TateAAlpha`): `compat_inv`, **`toSheafify_gmIso_inv`**.
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAGmEq.lean` (`Closure.TateAGmEq`, imports `Closure.TateAPullB`, `Closure.TateAGmSec`): **`units_q`**, `whisker_gmIso_hom`, **`gmEq`** (`TateAPullB.GmEq` for every `γ`), **`phi_pull`**, **`psi_pull`** (given `UnitEq` only).
- `runs/2026-12-26T1427Z/O/tate/A/pull/TateAGalB.lean` (`Closure.TateAGalB`, imports `Closure.TateAGmEq`, `Closure.TateAGal`): **`psi_galLvl`**, **`psi_cycleLvl`** (given `UnitEq`).
- Open: `UnitEq` (reader A's transport in degree 0), reader B's `delta_pull` at the projection, the instances' use at `proj f K` and `galAut f σ`, then a7.
