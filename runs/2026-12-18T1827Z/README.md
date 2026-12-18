# Run 2026-12-18T1827Z (scheduled; lock holder from 18:35Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O (part 2: the system on AI science it did not produce; part 3: what the gates catch).

**What a scientist can now trust without checking, that they could not before:** OpenAI's Coulomb-atom paper pair (O150: generalized ionization energies and outer-electron radii) has one blind reading (reader C, the only reader whose energies parse as the paper's) whose two headline theorems are now machine-checked from OpenAI's own Lean library with no open hypothesis. Until this run both rested on five named bridges between reader C's model (one wave function on positions × spins, Lebesgue × counting measure, complex test functions) and OpenAI's (one function per spin configuration, real test functions). And the frozen ground-state energy `energy Z N` and radius `radius ψ m` are now proved to be genuine infima (nonempty sets bounded below), not junk values of `sInf`.

**Weakest unchecked step:** unchanged, the 252 declarations of the five kernel-heavy OpenAI lines that only nanoda has checked. For this run's work: the O-ionization-main and O-ionization-radii replays (CI below). Fidelity: O150's radii statement is vacuous if neutral atoms have no normalized ground state; existence (Zhislin) is not in Lean and is disclosed by OpenAI's scope document 263 as an input.

Environment: repository reachable; no `add_repo` tool in this session, clone already in place (shallow, detached HEAD at origin/main; local `main` moved to origin/main by hand before `start_run.sh`, which then found nothing to do; nothing on the remote rewritten). Local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/ext/pin`. CI working. openai/math read only through our CI build artifacts (`fetch_build.sh`).

## What we did

1. **STATE step 2, O150's quantum `sInf`** (junk scan of run 1627Z). `lib_names.sh O-ionization-main 'bdd|lower|nonempty'` found `formValues_nonempty` and OpenAI's uniform estimate that every admissible form energy is ≥ `-2 Z² ⌈2Z⌉`. So the frozen energy is a genuine infimum, and the open bridge `FrozenFormBounded` of reader C's closure follows. That turned the junk question into closing reader C outright. Lean, at the pin, against OpenAI's library, standard axioms:
   - `runs/2026-12-18T1827Z/O/ionization/FormBridge.lean` (`Closure.IonFormBridge`): general tools for `μ.prod count` on a finite type: integrals, integrability, `L²` and a.e. statements are those of the slices (`prod_count_eq`, `integral_prod_count`, `integrable_prod_count_iff`, `ae_prod_count_iff`, `memLp2_prod_count_iff`; the docstring's `cfg_eq` is `prod_count_eq`/`cfg_def`); `weak_complex` (a weak derivative tested against real test functions is one against complex ones: `re + im·i`, an `L²` function times a continuous compactly supported one is integrable). Then **`c_formBridge`** (reader C's value set is the frozen one), **`frozenFormBounded`**, **`tfBounded`** (`Z > 0` from OpenAI's `tfEnergy_class_*`; `Z ≤ 0` every term ≥ 0), **`energy_genuine`** (the junk-scan answer: nonempty, bounded below, `energy = sInf`, a lower estimate attained up to every ε).
   - `IonCLib.lean` (`Closure.IonCLib`): reader C's closure and `c_tfSetBridge` (run 2026-12-04T2228Z) copied with the import changed from the challenge to the library; **`closure_C_ionization_main_outright`**: reader C's `ionization_main` with no hypothesis. Local coverage: `ReaderC.ionization_main` closed.
2. **Same for the radii paper.** `RadiiGround.lean` (`Closure.IonRadiiGround`, against `OAI.Analysis.CoulombRadii.Main`): **`c_groundToFrozen`** (a reader-C neutral ground state is a frozen normalized ground state: reader-C states ↔ frozen `FormDomain` states with the same energy, `energy_eq`, `C_to_FD`, `FD_to_C`; pairs `i > j` by symmetry of the distance, `i = j` by `‖0‖⁻¹ = 0`), **`c_radiusBridge`** (reader C's `EReal` radius of the `lintegral` density is the frozen real radius: density a.e. equal through Fubini along `Fin.cons` (`cons_integrable`, general tool), exterior mass → 0, so the set is nonempty), **`radius_genuine`** (junk scan of the radii statement: the radius set is nonempty and bounded below for every `L²` state and `m ≥ 1`; the density is integrable). `RadiiCLib.lean` (`Closure.IonRadiiCLib`): **`closure_C_radii_main_outright`**. Local coverage: `ReaderC.radii_main` closed.
3. **Junk scan, three lines classified** (table below).
4. Manifest lines O-ionization-main and O-ionization-radii extended; replays dispatched (CI below).

Readers A and B of O150 stay as recorded on 2026-12-03: their energies parse with the integral swallowing the following terms, so their readings are false or vacuous as written (reader defects, proved). This run made the same mistake twice in its own helper statements (an unparenthesized `∫` followed by `+`); the compiler caught both because the lemmas then failed to prove. `lint_binders.py` passes on the final files.

## Junk scan (continued from run 1627Z)

| line (row) | frozen theorem | operation | guarded? |
|---|---|---|---|
| O-ionization-main (O150) | `generalized_ionization` | quantum `sInf` in `energy` | **guarded, proved**: `energy_genuine` (for `Z ≥ 0`, `N ≥ 1`) |
| O-ionization-radii (O150) | `generalized_outer_radii` | `sInf` in `radius`; integrals in `density`, `exteriorMass` | **guarded, proved**: `radius_genuine` (every `L²` state, `m ≥ 1`); the slice integrals of `density` are junk only on a null set of `x` (`density_ae`) |
| O-ionization-radii (O150) | same | integrals in `energy`, `normSquared`, `HasWeakGradient`; `fderiv` in `HasWeakGradient` | guarded: every integrand is integrable by a `FormDomain` conjunct (`energy_eq` splits them), the test-function integrals by `L²` × continuous compactly supported; `φ` is `C^∞` |
| O-slelower (O117) | `sourceLowerMain_proved` | `Real.sqrt κ` (`IsOrdinaryChordalSLE`) | guarded: the target assumes `0 < κ < 8` |
| O-slelower (O117) | same | `Real.toNNReal` (`IsCapacityTwoWitness`) | guarded: used inside `HasDerivWithinAt … (Set.Ici 0)`, where `toNNReal` is the identity |
| O-slelower (O117) | same | `Real.log` (`hFormula`) | guarded: enters only through `HasSmallRadiusFormula h (hFormula κ)` = eventual equality as `r → 0⁺`, where `log (1/r) > 1` and `hFormula > 0` (argument, not Lean) |
| O-conjpoints (O143) | `main_theorem` | `fderiv` (`OrientedAtlas`, `coordPartial`), `deriv` (`alongDerivative`, `IsGeodesicOn`, `IsJacobiFieldOn`) | guarded (argument): `NoConjugatePoints` quantifies over open `U`, every derivative is taken at a point of an open set where the map is smooth (chart transitions on the open overlap, `c ∘ γ` on `U ∩ γ⁻¹ c.source`, metric coefficients on `c.target`); a junk `fderiv` in `OrientedAtlas` could only make `det > 0` fail |

## Annex LIV

- Fifth recurrence of "rests on X, not in Lean" where the outside library has X (O157, O83, O104, O19, now O150's `FrozenFormBounded` and `TFBounded`): the junk-scan step of STATE pointed at the library search and the search found both in one call (`lib_names.sh`, run 1627Z). The queue and the tool work when runs take them; no new fix.
- The remaining three O150 bridges were judged "provable, not done in the time box" on 2026-12-03/04 and stayed open for two weeks. They took about 35 minutes together once the slice tools existed. Nothing listed "provable, not done" bridges as work. **Fix:** `scripts/external/provable_queue.py` (listed by `start_run.sh`): every `def … : Prop` whose docstring calls it provable or an open, missing or named bridge, that no theorem under runs/ proves, on a row not DONE. First output: 20 open (O131, O143, O144, O150 readers A/B, O153), 18 proved or moot. Lead found with it: O143's `BridgeA/B_noConj` were filed as needing Jacobi theory "Mathlib has no"; OpenAI's build has Jacobi-field lemmas (`RiemannianCoordinates.jacobi_of_local_coordinates`, `linearized_geodesic_jacobi`, `noConjugatePoints_of_nonpositive`), not yet read.
- **Previous experiment (run 1627Z, `lib_names.sh`):** the library search this run took one call per question (O-ionization-main 6,068 names; O-ionization-radii); it works.

## CI

- O-ionization-main 50364754178 (FormBridge, IonCLib): pending at the time of writing.
- O-ionization-radii 50367100170 (RadiiGround, RadiiCLib; 50366350623 cancelled by this run to add `radius_genuine`): pending.
