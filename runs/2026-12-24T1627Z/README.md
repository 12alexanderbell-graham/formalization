# Run 2026-12-24T1627Z

Scheduled. Lock holder from 16:29Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): the places of the curve model, and the first
transport of reader A's objects to reader B's, toward closing readers A and C.

**What a scientist can now trust without checking, that they could not before:** that for every OpenAI `Base` (the
curves OpenAI's frozen FunctionFieldBSD theorem quantifies over) the closed points are exactly the places of the
function field: Lean definition **`FFCurveFin.placeEquiv`** (closed points onto the surjective valuations into ℤᵐ⁰,
which is reader A's notion of place; injective by the uniqueness half of the valuative criterion, surjective by the
existence half), so for a global function field with its constant field the places are the closed points of run
1427Z's model (**`FFCurveFin.modelPlaces`**, **`modelPlaces_vval`**); that reader A's curve exists for every such field
(**`FFBSDCurveA.nonempty_smoothCurve`**: reader A's leading claim is not vacuous for want of a curve); that every
`Base` is reader B's curve with the same function field and reader A's completions at its places are reader B's
(**`FFBSDCurveA.curveData`**, **`complA`**); and that reader A's abelian variety, its points over every algebra, its
separable closure and its Galois action move along a field isomorphism to reader B's
(**`FFBSDTransA.avB`**, **`ptsEquiv`**, **`ptsEquiv_push`**, **`ksEquiv`**, **`galEquiv`**, **`globalEquiv`**,
**`globalEquiv_gal`**), and so do its completions, local Galois groups and local points at every place of the model
(**`FFBSDLocalA.complK`**, **`kvsEquiv`**, **`galvEquiv`**, **`localEquiv`**, **`localEquiv_gal`**, `sigmaOf`). Two
Mathlib-only tools: **`FFCurveFin.val_eq_of_le`** (two surjective ℤᵐ⁰-valuations whose integers are nested are equal)
and **`FFCurveFin.completionEquiv`** (completions along a valuation-preserving ring isomorphism of two fields, with
`uniformContinuous_map`; Mathlib at the pin has it only for one ring). 99 declarations, axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`O/ffbsd/axioms.txt`); compiled locally at OpenAI's pin (25d68c071, Lean 4.34.1, Mathlib d13f23b) against the
O-ffbsd-b build of 51615165114; CI coverage-only 51639278259 dispatched at 186e2687 (reader A's reading now on the
line: expected `COVERAGE 0/6`).

**Weakest unchecked step behind it:** none inside these declarations; for the row, no reading claim of readers A or C
is closed yet. The remaining links are sized in `O/ffbsd/SHA_A_ROUTE.md`: (t1) and (t2) are done, (t3) is done but for one
statement (reader A's `locPush` along a local embedding against reader B's `ptMap` along `sigmaOf`, which ran out of
memory, see Annex LIV), then continuity of `galEquiv` for the Krull topologies and the map of Ш (t4), and reader A's
Ш claim from reader B's closure (t5). The
row stays **NOT DONE**.

## Environment

Repository reachable (session clone already at origin/main). `add_repo` is not a tool of this session; the
repository was already cloned with push access. Lean: elan installed by `start_run.sh` (background, as PROMPT says);
pin environment `/home/claude/ext/pin` (`pin_env.sh`, Mathlib cache); O-ffbsd-b build fetched (`fetch_build.sh`,
artifact of 51615165114, 3,639 oleans, with run 1427Z's modules); openai/math at 25d68c071 by sparse checkout
(`lean/OAI/AlgebraicGeometry`, `lean/OAI/NumberTheory`, `lean/ComparatorChallenges`). The container has 8 GB of
memory: three compiles were killed (exit 137) by one `rfl` and one `simp`/`ext` (annex LIV note). CI working.

## CI read by run and job ID

1. Coverage-only 51615165114 (run 1427Z, at 699e23ca), job `coverage (O-ffbsd-b)`: every module built, the eight new
   ones standard axioms (`FFCurveSepT` 3, `FFCurveP1FF` 12, `FFCurveP1Const` 11, `FFCurveConstAlg` 7,
   `FFCurveGeomConn` 2, `FFCurveNormFF` 7, `FFCurveModel` 6, `FFCurveModelConst` 4 declarations, 0 non-standard),
   `COVERAGE 0/3` (423 closure theorems; reader B's Ш UNIVERSE-SPECIALIZED), exit 1 as expected.
2. Judge 51595548419 (cf5419c0, run 1227Z's final commit): every job green, `work` included.
3. Judge 51615366529 (6e4ba175, run 1427Z's final commit): every job but `work` green at 17:00Z; `work` running.
4. This run's coverage-only 51628971837 (at b1e1c8de, five modules) and 51633387163 (at cc895fda, six) were cancelled,
   each for the next; 51639278259 (at 186e2687, eight modules) is the one to read.

## Work

1. **Valuations** (`places/ValEq.lean`, Mathlib only): `lt_one_of_le`, `eq_one_of_le`, **`val_eq_of_le`**.
2. **Closed points are places** (`places/Places.lean`): `fromSpecStalk_cancel` (maps out of a stalk are determined by
   their composite with `fromSpecStalk`: affine chart and `IsLocalization.ringHom_ext`), `spec_cancel`, **`vval`**,
   `vval_surj`, `vval_le_one_iff`, `val_const_le_one` (every ℤᵐ⁰-valuation is trivial on the finite constants),
   `constR`, `sq` (the valuative square of a valuation), `eV`, `lmap`, `liftOf`, **`vval_injective`** (Mathlib's
   `IsSeparated.valuativeCriterion`), **`vval_surjective`** (`UniversallyClosed.eq_valuativeCriterion`, a closed point
   in the closure of the centre by `IsClosed.exists_closed_singleton`, then `val_eq_of_le`), **`placeEquiv`**,
   **`placesTransport`**. About 40 minutes, six compile loops.
3. **The model's places** (`places/ModelPlaces.lean`): `modelKB`, **`modelPlaces`**, **`modelPlaces_vval`**,
   `modelPlaces_le_one_iff`. One compile.
4. **Reader A's curve** (`places/CurveA.lean`): `curveOf`, **`nonempty_smoothCurve`**, `placesA`. One compile.
5. **Reader B's curve and reader A's completions** (`places/CurveDataA.lean`): **`curveData`** (OpenAI's
   `GeometricallyIntegral.of_smooth_connected`), `placesB`, `vval_eq`, `placeA`, `placeAEquiv`, **`complA`** (Mathlib's
   `adicCompletion.equiv`), `complA_toKv` (by `rfl`). Two compiles.
6. **Transport along a field isomorphism** (`trans/TransA.lean`): `sf`, `Fn`, `hF`, **`avB`** (`Over.map` of
   `Spec K ≅ Spec L`, `Functor.Monoidal.ofChosenFiniteProducts`, `Functor.grpObjObj`), `precompEquiv`, `hobj`,
   **`ptsEquiv`** (`FullyFaithful.homMulEquiv`), `eqToHom_ptsMap`, **`ptsEquiv_push`**, `isSepClosure_Ks`,
   **`ksEquiv`**, `galL`, **`galEquiv`**, `galEquiv_apply`, `ptsMap_comp`, `push_comp`, `push_id`, `pushEquiv`, `phiS`,
   **`globalEquiv`**, **`globalEquiv_gal`**. About 40 minutes.
7. **Completions along a ring isomorphism** (`trans/ValMap.lean`, Mathlib only): **`uniformContinuous_map`** (a ring
   map with `w ∘ f = v` onto is uniformly continuous on `WithVal`; adapted from Mathlib's one-ring proof
   `IsEquiv.uniformContinuous_equiv`), **`completionEquiv`**, `completionEquiv_coe`. Three compiles.
8. **Reader A's local objects as reader B's** (`trans/LocalA.lean`): `placeOfX`, **`placeEquivK`**, `placeOfX_val`,
   **`complK`**, `complK_toKv`, **`kvsEquiv`**, **`galvEquiv`**, `galvEquiv_apply`, `eD`, `phiL`, `kvsEquiv_alg`,
   `phiL_comp`, **`localEquiv`**, `localEquiv_apply`, `galLoc_eq`, `galActL_eq`, **`localEquiv_gal`**, **`sigmaOf`**,
   `sigmaOf_ks`, `locPush_eq`. The statement `localEquiv (locPush A e' P) = ptMap (sigmaOf e') (globalEquiv P)` was
   proved up to its last step and removed: every closing step after `refine Eq.trans ?_ key` was killed for memory
   (the pretty-printed goal is 305 KB: the `letI := algKs …` instances are inlined into every type).
9. Route for reader A's Ш sized from the library (`O/ffbsd/SHA_A_ROUTE.md`). Manifest line O-ffbsd-b extended with
   reader A's reading and the eight modules.

## Annex LIV

- **Pattern noticed:** three compiles in this run were killed by the kernel for lack of memory (8 GB container), with
  no Lean error to read; the cause each time was a definitional check between two terms that agree only by unfolding
  a structure built from a monoidal functor (an `rfl` closing `… ≫ (avB e A).X` against `… ≫ (Fn e).obj A.X`, and a
  `change` across `globalEquiv`; later, any step after `Eq.trans ?_ key` in `localEquiv_locPush`, whose goal printed
to 305 KB because the `letI := algKs …` algebra instances are inlined into every type). `maxHeartbeats` did not stop it. Fix: PROMPT working note (state the `toMul`/`apply`
  lemma with a type ascription to the unfolded object and rewrite with it, never close such a goal by `rfl` or
  `change`; bisect an exit 137 with `sorry`, not with heartbeats; give an algebra structure needed in many statements a
  NAME, as a type synonym with an instance, instead of `letI := algKs e` in every statement, so terms stay small). Experiment for a later run: no exit 137 in the
  transport modules (t2)-(t4).
- Experiments evaluated: (a) run 1427Z's sizing note (size from the library): positive; the places piece, sized "two
  runs" in run 1227Z's CURVE_ROUTE, took about an hour with the valuative criterion and `equivValuationSubring` found
  first, and the transport route of this run was sized only after listing the Mathlib tools it uses; (b) run 1227Z's
  `referee_verdicts.py`: positive again (the start printed the three non-FAITHFUL verdicts; the route plans none of
  those claims).
- PROMPT working note (oldest moved to `PROMPT_NOTES.md`); `validation/TOOLS.md` regenerated.
