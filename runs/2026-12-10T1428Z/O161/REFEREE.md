VERDICT: no defect found

# Hostile referee report: O161 (OpenAI family 381, rev 231fff3d8), "the smooth 4-dimensional Poincaré conjecture is false"

Run 2026-12-10T1428Z, referee subagent. Local files only, no web. Toolchain v4.34.1, Mathlib d13f23b (`/home/claude/pin`).
The OAI build used for my own checks is `/home/claude/art/sp` (5.1 GB, file times 13:42Z, consistent with CI run
48547014785; **not hash-verified against the source by me**). My check files and outputs are in `referee_checks/` (T1-T5).

## Summary of what I did myself (beyond reading)
- T1/T2/T3 (Mathlib only): elaborated `ExoticFourSphere` (copied verbatim from FourSphere.lean) and the challenge's
  `SmoothConjectureFor` with `pp.explicit`, and checked the instances and the meaning of `∞`.
- T4 (against the OAI build): stated the result **in my own words using only Mathlib names** (no OAI definitions, no
  notation) and proved it from `OAI.Yamabe.exotic_four_sphere_exists`; standard axioms only. Also an axiom walk of
  my own that reads every type and body (it does not use Lean's precomputed `exportedAxiomsExt` cache).
- T5: **fresh Lean-kernel replay** (`Kernel.Environment.replay` into `mkEmptyEnvironment`) of the full dependency
  closure of `smooth_dimension_four_false` and `exotic_four_sphere_exists`: 134,796 constants, no unsafe/partial
  constant reached, **OK in 766 s**, both targets present with types identical to the imported ones.

## Attack 1: what the statement means
Read: ComparatorChallenges/SmoothPoincare.lean:27-42; OAI/Yamabe/FourSphere.lean:1-30; Mathlib
Analysis/Calculus/ContDiff/FTaylorSeries.lean:116-120; Geometry/Manifold/Diffeomorph.lean:61,82-93;
Geometry/Manifold/Instances/Sphere.lean:337-423; Geometry/Manifold/PoincareConjecture.lean.
- `∞`: the only `∞` in scope in both files is `scoped[ContDiff] ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)` (C^∞; `ω` is the other
  notation). Elaborated terms (T1, T2) contain `@WithTop.some ENat (@Top.top ENat instTopENat)` in both `IsManifold`
  and `Diffeomorph`. The `≃ₘ⟮I, J⟯` notation is defined in Diffeomorph.lean:93 under `open scoped ContDiff` (line 61)
  and expands to `Diffeomorph I J M N ∞`, i.e. C^∞. Checked in T3: the fields of `Diffeomorph` are
  `ContMDiff I I' n e` and `ContMDiff I' I n e.symm`.
- The sphere: `Metric.sphere (0 : EuclideanSpace ℝ (Fin (4+1))) 1` (L² norm, subspace topology). Its charted-space
  instance in the elaborated term is `instChartedSpaceEuclideanSpaceRealFinElemHAddNatOfNatSphere 4`
  (Sphere.lean:360), which is `EuclideanSpace.instChartedSpaceSphere` (Sphere.lean:353, stereographic projections
  from every point); T1 proves the two equal by `rfl`. Mathlib proves it analytic (`instIsManifoldSphere`, standard
  axioms). This is the standard smooth S⁴.
- `SmoothConjectureFor 4` unfolds by `Iff.rfl` (T2) to: for every `M : Type u` with topology, T2, charts on ℝ⁴ and
  `IsManifold (modelWithCornersSelf ℝ ℝ⁴) C^∞`, a `ContinuousMap.HomotopyEquiv M S⁴` gives a C^∞ `Diffeomorph`.
  It differs from Mathlib's `NonemptyDiffeomorphSphere` only by adding `T2Space` and quantifying over `M`.
  It assumes neither compactness nor second countability, so its negation is formally weaker than "an exotic closed
  4-manifold exists". This is a nit, not a defect: (a) mathematically the two are equivalent (a connected noncompact
  manifold has H₄ = 0, so it cannot be homotopy equivalent to S⁴); (b) the proof goes through a compact witness
  anyway, and T4's `my_spc4_false` proves the closed version (T2 + compact + second countable) directly.
- Instance environment: FourSphere.lean imports only Mathlib's Sphere and Diffeomorph files and the challenge imports
  only `Mathlib`, so OAI instances cannot affect how either is elaborated. No local instance, `Fact`, or coercion
  appears in either statement (T1 explicit print).
- A cheap X? `ExoticFourSphere X` takes ONE topology `t` and ONE atlas `c` over `t`. Its three conjuncts are:
  `c` is pairwise C^∞-compatible, `(X,t) ≃ₜ S⁴`, and there is no C^∞ `Diffeomorph` from `(X,c)` to standard S⁴.
  Charts are `OpenPartialHomeomorph`s for `t`, and `chartAt` charts lie in the atlas and cover X. So any witness is
  a genuine smooth structure on a topological S⁴ that is not diffeomorphic to the standard one. Topology/chart
  diamonds cannot make it cheaper because the predicate is consistent by typing. I found no cheap witness, and the
  standard sphere is not one: T1 proves `¬ ExoticFourSphere Sphere4`.
- The actual witness (ExoticSphere.lean:20-41; Manifolds/AtlasMathlib.lean:207-243;
  Surgery/FillingCalibration.lean:31-42; Manifolds/MeasuredManifold.lean:75-90): `filling` is a bundled
  `MeasuredManifold` with its own `instTopology` (T2, second countable). Its atlas `charted` is every
  `OpenPartialHomeomorph` for that topology that is OAI-smooth both ways; `charted_isManifold` proves C^∞
  compatibility. `filling_homeomorphic` is a `Homeomorph` for the same `instTopology`, which the kernel enforces when
  `⟨filling, inferInstance, inferInstance, …⟩` typechecks against `ExoticFourSphere`.

## Attack 2: the checks
Read: scripts/external/replay.sh:403-532; compare_decls.lean (all); Lean v4.34.1 Environment.lean:2438-2441,
AddDecl.lean:110-126, Util/CollectAxioms.lean (all), LeanChecker.lean, Replay.lean; CI log lines 195-250.
- Comparison: `compare_decls` loads the challenge's declarations from its .olean and walks from the target statement,
  reaching 2 declarations (`SmoothConjectureFor`, `smooth_dimension_four_false`). For each it compares kind,
  universe parameters, type and definition value with `Expr ==`, which covers instance arguments and the fully
  expanded notation. Result: 0 differences. The 5 skipped declarations are the private notation/macro declarations.
- `#print axioms` and the module system: in 4.34.1, `importModules` defaults to `level := .private`
  (Environment.lean:2440), so theorem bodies from `module` files are loaded. At `.exported` level a theorem would
  appear as `axiomInfo` (AddDecl.lean:116); nanoda's hard error on unpermitted axioms would then have failed, and it
  did not. Caveat found: `collectAxioms` trusts per-module axiom lists precomputed at .olean export
  (CollectAxioms.lean, `exportedAxiomsExt`), so it is not an independent check. My T4 walk does not use that cache:
  it reaches 132,908 constants, 0 missing, axioms `[propext, Classical.choice, Quot.sound]`.
- nanoda: 134,798 declarations, no type-checker errors, axiom whitelist enforced as a hard error (red team P3 showed
  the whitelist works). The "Unable to print axioms" pretty-printer message is still unexplained (cosmetic as far as
  is known; **unverified**). lean4export's import level: **unverified** (I have no source), but its output must
  have contained the bodies, by the argument above.
- leanchecker: not run in this job (LC_SKIP=1). EXTERNAL_O.md reports 16 of 24 shards passed at 14:27Z, the rest
  still running. **Final shard status unverified by me.** T5 stands in for it on the target closure (my own fresh
  replay with the Lean kernel, using the checker that `leanchecker --fresh` uses, restricted to the reachable
  constants).
- Scan (closure_scan.txt) and my grep of OAI/{Yamabe,Geometry,GeometricTopology,DifferentialTopology,
  AlgebraicTopology}: 0 axiom/sorry/native_decide/implemented_by/extern/skipKernel. No `addDeclWithoutChecking`,
  `setEnv` or `modifyEnv` hacks. The `initialize` lines are attribute and trace-class registrations; the `partial`
  defs are meta code in SmoothVariants. The `backward.isDefEq.respectTransparency` and `maxSynthPendingDepth` options
  act on the elaborator only. 4 `opaque` constants are reached (`selectDen`, `selectVolume`, `representation`, one
  hygienic `wrapped`); opaque values cannot be unfolded, so they cannot make a proof easier. None of these can change
  what the kernel checks, and T5 replays everything reached.
- Mathlib provenance: OAI's lake-manifest names leanprover-community/mathlib4 at d13f23b, the same as the pin, and the
  replay builds Mathlib from the manifest, not from OAI's tree.

## Attack 3: the proof route (top levels, in plain words)
Read: OAI/Geometry/SmoothPoincare.lean:41-73; ExoticSphere.lean:28-41; RoundSphere/Diffeomorphism.lean:37-40;
RoundSphere/Spherical.lean:22-23; RoundSphere/TopologicalSphere.lean:14-15; CountTransfer/Calibration.lean:52-73,
178-193; RoundObstruction/RoundContradiction.lean:85-; Surgery/EulerCharacteristic/FillingConnected.lean:29-36;
GeometricTopology/SphereRecognition/{EulerCharacteristic,SmoothSphere}.lean.
- L0 `smooth_dimension_four_false`: take OAI's exotic `(M : Type, t, c)`. Lift it to `ULift.{u} M` with pulled-back
  charts, which are a C^∞ manifold diffeomorphic to M via `liftDiffeomorph`. Get T2 from the homeomorphism, apply
  the assumed conjecture to the homotopy equivalence coming from `homeomorphism ∘ lift`, compose the resulting
  diffeomorphism with the lift, and contradict non-diffeomorphism.
- L1 `exotic_four_sphere_exists`: the witness is `filling` with the `charted` atlas.
- L2 `filling_has_degree_two_and_is_exotic` has four parts:
  (a) `filling_homeomorphic`: the filling is simply connected with Euler characteristic 2, so a formalized
  sphere-recognition theorem (handle slides, finger moves, Whitney-disk/tower filling; a Freedman-type result)
  gives `filling ≃ₜ S⁴`;
  (b) `Calibrated filling`: a nonabelian monopole count of absolute degree 2, from `calibrated_of_transfer` and
  `count_transfer_hypotheses filling_calibration`;
  (c) `charted_isManifold`;
  (d) a Mathlib diffeomorphism gives OAI's `DiffeomorphicSphere` (a homeomorphism to S⁴ that is OAI-smooth both
  ways; bridge `diffeomorphicSphere_of_diffeomorphism`, using `CompatibleCharts` for the sphere and for `filling`).
  `Calibrated.not_diffeomorphic_sphere` turns that into a contradiction: on a round S⁴ (positive scalar curvature)
  the degree-two endpoint forces a curvature vanishing that is incompatible with the target charge
  (RoundContradiction.lean).
- Hypotheses in disguise: the top theorem has no hypotheses and T5 replays its full closure with only the standard
  axioms. So every `structure`/`class` field on the route (`Certificate`, `CountTransfer.Hypotheses`,
  `GeometricInput`, `CompatibleCharts`, …) is inhabited by a checked term, and no circular instance is possible
  (the kernel has no cyclic definitions). `Classical.choice` cannot produce an element of an empty type without a
  proof that it is nonempty. Internal definitions (`DiffeomorphicSphere`, `Calibrated`) cannot weaken the result:
  the final statement mentions only Mathlib notions (T4). I did **not** audit the mathematics of the monopole
  count or of sphere recognition; that is not needed for the claim, only for understanding it.

## Residual risks (no defect found; listed so the verdict is not over-read)
1. A soundness bug shared by the Lean 4.34.1 kernel (build and T5) and nanoda 7aa17cf, or an inconsistency in
   Lean+Mathlib. Either would itself be a major finding. Not tested beyond the three kernel runs.
2. The faithfulness of Mathlib's definitions of `ContMDiff`/`IsManifold`/`Homeomorph`/`HomotopyEquiv`. I checked the
   sphere atlas, `∞` and the `Diffeomorph` fields. I did not re-derive `ContMDiff` (**unverified**, standard library).
3. Artifact provenance: my T4/T5 used `/home/claude/art/sp`, which I assume is the CI build of the pinned source
   (**unverified** by hash). The CI's own compare, axiom and nanoda steps built from source at 231fff3d8.
4. The CI leanchecker shards are incomplete as recorded (**unverified**); T5 covers the target closure.
5. The Lean proof does not follow the six manuscripts (docs/381.md says so). The papers' Khovanov and Yamabe
   arguments, and the index's other claims (infinitely many smoothings, the Yamabe value, the monoid), are not in
   Lean and are not covered by this verdict.
