# Run 2026-12-18T0227Z (scheduled; lock holder from 02:34Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** OpenAI's flat-jet corollary of the no-local-isometric-immersion theorem (O83: the counterexample metric can be chosen to agree with the Euclidean metric to every order at the origin), which has no Lean statement in the release, is now a kernel-checked consequence of OpenAI's own library construction, in each of three blind readers' wordings (CI verdict below).

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged.

Environment: repository reachable; local Lean 4.35.0 (elan) and a pin environment (Lean 4.34.1, Mathlib d13f23b) built this run at `/home/claude/pin_oai`; CI working. **openai/math not reachable from this session:** `gh api` on it answered 403 "GitHub access to this repository is not enabled for this session" (the scheduled task's GitHub scope holds only this repository). No clone was attempted (PROMPT instruction 4: use CI). OpenAI's library was read instead from our own CI's replay artifact (`fetch_build.sh O-isometric`, 447 IsometricImmersion oleans) with the new `scripts/external/lib_probe.sh`.

## What we did

1. **O83 flat-jet corollary closed for all three readers** (`O/flatjet/closure/`, every module compiled at OpenAI's pin against the built library, standard axioms):
   - `SymmIter.lean`, general tool `iteratedFDeriv_comp_perm_of_contDiffOn`: the n-th iterated derivative of a map `C^∞` on an open set over ℝ is symmetric. Mathlib (ours and the pin's) has it only for analytic maps and for n = 2; this was the gap run 0027Z found. Proof: invariance under swaps not touching the last slot by induction through `y ↦ Df(y)(v_last)`, the last two slots by second-order symmetry, conjugation and `closure_isSwap`.
   - `JetFlat.lean`, general tools `jet_flat_of_line`, `jet_flat_warped`: `u` smooth, `u = ∂_{b₀}u = 0` on the line `t b₁`, `∂²_{b₀}u = R` flat ⇒ `u` flat; the warped-factor form `f − 1` with `∂²_X f = −K f`.
   - `SliceFlat.lean`, general tools `slice_jets_zero` (iterated one-variable slice derivatives, reader B's `pdAlpha`, of a flat function vanish), `flat_dir`, `flat_comp_equiv`; `ReaderJets.lean` turns each reader's `∂^α` into Fréchet flatness.
   - `MetricFlat.lean`, `counterexampleMetric_entry_flat`: every entry of OpenAI's `counterexampleMetric − I` is flat at 0, from the library's `initialCurvature_all_jets_zero`, `prescribedFactor_initial`, `prescribedFactor_secondPartial`, `prescribedFactor_contDiffOn`, `assembledPatchTensor_all_jets_zero_at_origin`.
   - `Closure.lean`: `closure_A_flatJet`, `closure_B_flatJet`, `closure_B_theoremA`, `closure_C_cor_flat_jet`, `closure_C_theoremA`, `closure_C_abstract` (C's defective abstract reading is true too, only trivially), from `counterexampleMetric_smoothPositive` and `counterexampleMetric_no_local_isometric_immersion` through the coordinate change `ℝ × ℝ ≃ Fin 2 → ℝ`.
   - Manifest line `O-isometric-flatjet` (own line: these readings reuse the namespaces of `Readings.isometric`); replay **50213529733** dispatched 02:58Z.
2. **Annex LIV: `scripts/external/lib_probe.sh`.** Prints `name : type` for every declaration of an outside library whose name contains given substrings, and `#print` of named definitions, from a CI build artifact and the pin environment; no source clone needed. Root cause: the run's GitHub scope excludes openai/math, and the O83 plan named library lemmas whose statements could not be read. Every lemma this run used was read this way, and the closures compiled on the first attempt against the printed statements.
3. **CI read.** O-isometric-flatjet 50213529733: replay PASSED at 03:20Z (match, standard axioms on every closure declaration (axiom lists of every module, 0 non-standard), nanoda OK, `COVERAGE 6/6`); leanchecker 4/4 PASSED at 03:33Z (114 + 115 + 115 + 114 = 458 modules): **O83 DONE (statement level)**. 50108226397 completed (coverage-only family sweep): `done_audit.py` started in the background.
4. **Kernel-heavy re-dispatch withdrawn after diagnosis.** `heavy_gate.py` turned ALLOWED at 03:24Z. Before re-dispatching, the failed shards of 50088880776 (O-schanuel, 30 of 32 failed) and 50088862016 (O-fourexp) were read: 41 module failures, each a 90-minute single-module timeout (exit 124) or a memory kill (exit 137; leanchecker at 12.7 GB RSS, 22 GB swap, on a 16 GB runner); no module was rejected (`heavy_failmods.txt`). The same shards on the same runners cannot pass, so STATE's step was replaced by naming the modules as runner-limit blockers and keeping them nanoda-only.
5. **O157: OpenAI's library proves the claims filed as "undisclosed, not closable".** O-heisenberg-ab 50215797435 (dispatched for its build artifact; replay job succeeded) gave the library, and `lib_probe.sh` found `OAI.Heisenberg.dynamics_tendsto_exhausting` (the finite-volume dynamics converge to `dynamics` along every exhausting sequence of finite sets, every d and ℓ) and `OAI.Heisenberg.dynamics_continuous` (norm continuity in t). The 2026-12-12 adjudication had filed readers A's and B's box-independence and A's continuity as undisclosed gaps needing "thousands of lines" of Lieb–Robinson theory, without searching the library. The 2026-12-09 bridge stack, re-targeted from the challenge to the library (`O/heisenberg/lib/`, imports changed only), compiles at the pin with standard axioms; the closure is the next run's first step.

6. **`done_audit.py` read** (`done_audit.txt`): NOTDONE-NOGATE 0 (13 at the last audit); NOTDONE-BUT-CI 12, two new: O113 (row said "leanchecker pending" since 2026-12-02; run 46937776740 shows 4/4 on both lines, Lean gate 17/17; row updated: NOT DONE on its disclosed K_D gap only) and O69 (replay 46783431424 PASSED, leanchecker 4/4, Lean gate 4/4; row still says NOT DONE with no open claim named: a DONE candidate, left for the next run's per-claim check because the replay log is no longer retrievable).

## Measure

Target-O DONE rows +1 (O83). O83 Lean coverage: flat-jet corollary 0/6 → 6/6 on CI, two kernels (family 9/9 with Theorem A). General tools +3 files in `validation/TOOLS.md`. One stale row corrected (O113). O157: two claims filed as not closable shown proved in OpenAI's library (closure next run).

## Next

STATE's numbered next steps.
