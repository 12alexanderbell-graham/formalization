# Run 2026-12-24T1227Z

Scheduled. Lock holder from 12:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the Euler product, the weakest unchecked step named
by run 1027Z, then the blocker common to the other two readers.

**What a scientist can now trust without checking, that they could not before:** that reader B's textbook
L-function of an abelian variety over a function field (the Euler product over the curve's closed points of
`det(1 − Fr·q_x^{-s} | Hom(V_ℓ A, ℚ_ℓ)^I)⁻¹`, for any `TateData`, any geometric Frobenius at each place and any
embedding `ℚ_ℓ → ℂ`) IS OpenAI's Euler product at every `s` (Lean theorem **`FFBSDEulerB.lfun_eq_euler`**), and that
reader B's rank claim (`ord_{s=1} L(A,s) = rank A(K)`) follows from OpenAI's frozen `TheoremA` with only one extra
input, the convergence of the product on `Re s > 3/2` (**`FFBSDEulerB.reading_ffbsd_rank_B_of_conv`**; its order part
alone, from `TheoremA` with nothing extra: **`FFBSDEulerB.rank_order_B`**). Run 0627Z's referee judged that convergence
statement background (Weil's bound), not part of the claim, so reader B's rank claim now rests on no unchecked link
of the claim itself. Second, a tool Mathlib and OpenAI's library lacked: **`FFCurveFin.isFinite_genMap_of_stalks`**:
the normalization of a normal, locally noetherian integral scheme in a finite separable extension of its function field
is finite, in any characteristic (OpenAI's `finite_fromNormalization` holds only under `[CharZero k]`), and with it
**`FFCurveFin.normProjective`**, **`normDim1`**: the normalization of any OpenAI base curve (ℙ¹ over any finite field:
`FFCurveFin.baseP1`) in a finite separable extension `K` of its function field is a projective curve, smooth of
relative dimension 1 over the constant field (`norm_dim`: of dimension 1): pieces (i)-(iii) of the smooth projective
model that readers A and C need. 31 declarations, axioms `[propext, Classical.choice,
Quot.sound]` (`O/ffbsd/axioms.txt`); compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against
the O-ffbsd-b build of 51577217203; CI coverage-only 51595337949 dispatched at 03de81ec (every module of this run).

**Weakest unchecked step behind it:** for reader B, the convergence on `Re s > 3/2` (background by referee judgment, not
by proof) and the universe (closures at universe 0; reader B states every universe). For the row: readers A and C
quantify over a function field, OpenAI over a curve; no A or C claim can move until the smooth projective model is built
(`O/ffbsd/CURVE_ROUTE.md`, pieces (i)-(iii) done; next: the map `Spec K → ℙ¹_k` of a separating `t` as a `genMap`,
then geometric connectedness over the constant field and the function field of the normalization). The row stays
**NOT DONE**.

## Environment

Repository reachable (the session clone's local `main` was 50 commits stale and divergent again; renamed to
`stale-local-main` and `main` recreated at origin/main before `start_run.sh`). `add_repo` is not a tool of this
session; the repository was already cloned with push access. Lean: elan installed by `start_run.sh`; pin environment
`/home/claude/ext/pin` (`pin_env.sh`, 10 minutes); O-ffbsd-b build fetched (`fetch_build.sh`, artifact of 51577217203,
3,622 oleans: run 1027Z's `LocalB` was not in it and was recompiled locally, two minutes); openai/math at 25d68c071 by
sparse checkout. CI working.

## CI read by run and job ID

1. Coverage-only 51577217203 (run 1027Z, ten modules, at 4a2b5ed0): build `built`, every axioms list 0 non-standard,
   `COVERAGE 0/3`, exit 1 as expected.
2. Coverage-only 51580318192 (run 1027Z, all eleven modules, at a3a43049), job 159420800125: build `built`, every axioms
   list 0 non-standard (70 lists), `COVERAGE 0/3` (350 closure theorems), exit 1 as expected.
3. Judge 51554891173 (ffbba629, run 0827Z's records): every job green, `work` included.
4. Judge 51584033961 (becb497e, run 1027Z's final commit): `checked (strict)`, nanoda and leanchecker shards green;
   `work` still running at 13:16Z.
5. This run's coverage-only dispatches 51588401307, 51589850275, 51591606044, 51592332595 were cancelled, each for the
   next, which carries more modules; 51595337949 carries all of them.

## Work

1. **The Euler product** (`O/ffbsd/euler/EulerB.lean`): `cast_ne_zero` (reader B's `ℓ ≠ ringChar k` gives `(ℓ : K) ≠ 0`
   through OpenAI's `CharP B.K B.p`); **`lfun_eq_euler`** (both sides `tprod`; reindexed by `Equiv.tprod_eq` along
   `FFBSDCurve.places`, each factor by `FFBSDLocalB.euler_factor`; compiled at the first attempt); `ratEquiv`,
   `rank_eq` (`rank_ℤ A(K)` is OpenAI's `BSD.rank`, from `ptEquiv` at `L = K` and `Claim.mw`); **`rank_order_B`**;
   **`reading_ffbsd_rank_B_of_conv`** (with run 0627Z's `FFBSDRankSplit.rank_iff`). One loop: `rw [BSD.rank]` fails
   on OpenAI's `def` ("failed to rewrite using equation theorems"; `show … from rfl` works).
2. **Reader B's leading claim is not attempted**: run 0827Z's referee judged it FALSE AS STATED (its `NeronTateData`
   does not pin the pairing's scale; doubling the pairing keeps every axiom and multiplies the regulator by `2^r`,
   `runs/2026-12-23T0827Z/O/ffbsd/referee/test_B_rescale.lean`), and reader B's own justification says so. Run 1027Z's
   next step had planned to close it; the annex LIV fix below prevents that.
3. **The curve model, sized and started** (`O/ffbsd/CURVE_ROUTE.md`): readers A and C need, for a global function
   field `K`, an OpenAI `Base` with function field `K`. Mathlib's relative normalization and OpenAI's normality,
   smoothness-in-dimension-one and projectivity tools cover most of it; the one missing piece in characteristic `p` was
   finiteness, built here (all general tools, Mathlib only): `curve/SepFinite.lean` (`FFCurveFin.finite_of_sep`),
   `curve/NormFin.lean` (`isFinite_fromNormalization`: finiteness of `fromNormalization` from finiteness of integral
   closures, open by open; `finite_integralClosure`, `finite_integralClosure_of_subsingleton`), `curve/NormGen.lean`
   (`genMap`, `preimage_eq_top`, `secIso`, **`app_secIso`**: `Γ(Spec K, genMap⁻¹ U) ≅ K` compatibly with the germ at
   the generic point; `finite_ic`, **`isFinite_genMap`**, `affine_ic` (integrally closed stalks give integrally closed
   affine sections), **`isFinite_genMap_of_stalks`**); `curve/SmoothIC.lean` (`affine_ic_of_smooth`, through OpenAI's
   public `isIntegrallyClosed_of_smooth`), `curve/NormBase.lean` (**`isFinite_base`**: for every OpenAI `Base`),
   `curve/NormSmooth.lean` (`normSmooth`, `normProper`, `genMap_apply`, `from_surjective`, **`norm_dim`**,
   **`normDim1`**, **`normProjective`**: from OpenAI's public `smooth_of_dim_le_one`, `normal_normalization`,
   `dim_le_of_locallyQuasiFinite`, `rdim_eq_dim`, `GoodCurve.quasiProjective` and run 0427Z's
   `FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective`), `curve/BaseP1.lean` (**`baseP1`**: ℙ¹ over any finite
   field as a `Base`, OpenAI's `Line.B` proofs without `ZMod p`). Each compiled in one to four loops. The `app_secIso` proof needed
   `set_option backward.isDefEq.respectTransparency false` and `erw` across `(f ≫ g)⁻¹ U` against `g⁻¹ (f⁻¹ U)`.
4. Manifest line O-ffbsd-b extended with `FFBSDEulerB` and the eight `FFCurve*` modules (`check_manifest.py` OK).

## Annex LIV

- **Root cause found and fixed:** run 1027Z's next step planned closing a reading claim (reader B's leading term) that
  a referee had judged FALSE AS STATED two days earlier; the per-claim verdicts lived only in `REFEREE.md` files that
  next-step writers do not reopen. New `scripts/external/referee_verdicts.py` (`--selftest`, `--all`, families) lists
  every non-FAITHFUL per-claim verdict; `scripts/start_run.sh` now prints them for every `O/<family>/` the next step
  names, before any closure is planned (today: FunctionFieldBSD reader B leading FALSE AS STATED, reader C Ш and
  leading DEFECT; across the release also Tate reader C's two claims). Experiment for a later run: does the next run
  that plans a closure skip the listed claims without reopening the referee file?
- Experiments evaluated: (a) run 1027Z's note (no local `Algebra F (AlgebraicClosure K)` instance): no closure of this
  run declared local algebra instances on closures (not evaluated); (b) run 0827Z's PRIVATE marking: positive again
  (`ilean_decls.py` showed `finite_aux` and the normalization helpers private, so this run rebuilt the finiteness from
  Mathlib's public normalization instead of routing through OpenAI's proof); (c) run 0627Z's brief note: no brief
  written (not evaluated).
- PROMPT working note (oldest moved to `PROMPT_NOTES.md`): check referee verdicts before planning; Mathlib now has
  the relative normalization with sections as integral closures; the transparency trap for preimages along composites.
- `validation/TOOLS.md` regenerated (three new general tools).

## Not done

- Readers A and C: no claim moved (the curve model is pieces (iv)-(vi) away, `CURVE_ROUTE.md`).
- The convergence of the Euler product on `Re s > 3/2` (Weil's bound) is not proved; OpenAI's library has the Weil
  conjectures as a proved class (`Mu.Weil.functionBSD`), but the bound at every place, bad places included, is a
  separate route not sized here.
- Coverage-only 51595337949 had not finished at the end of this run.
- OpenAI's library states no bound on the roots of its local polynomials (no file that mentions `LocalPoly` uses a
  norm), so the convergence route would need the good-reduction comparison and the weights at bad places from scratch.
- No message to Alexander: no verified finding against the release and nothing seriously wrong.
