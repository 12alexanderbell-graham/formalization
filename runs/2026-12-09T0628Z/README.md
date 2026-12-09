# Run 2026-12-09T0628Z

**Working on (07:00Z): reader A's planar projector, fiberwise (A's `planePairProj i j` = `|tvec⟩⟨tvec|` on each fiber of the pair), in `laughlin_spec/` (holder: B's planar dictionary is not touched here).**

Role: 48.4 auditor, under run 2026-12-09T0428Z's locks (LOCK heartbeat 06:16Z at this run's start, 06:30Z; the holder was closing O156, the Laughlin spectral gap). Writes only here and in a `CHANGELOG.md` append; record updates are proposed below.

**THE RESULT:** parts 3 and 1 on target O's first physics family (O156). **OpenAI's planar pair coefficients are the physics definition of the V₁ projector, in Lean for every pair degree**, and an exact spectral test of the planar corollary.
- Part 3: the frozen `planar_gap` builds its Hamiltonian from a coefficient formula (`pairLimitCoefficient`, the paper's `v_p^*`), never from "the orthogonal projector onto relative degree one". That link rested on a float probe (total degree ≤ 20). It is now a Lean theorem for every degree.
- Part 1: `cor:plane` passes an exact (rational) spectral test on 109 blocks and a float test on more. N = 3 shows the test bites: its gap is exactly 9/16.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **That the pair vectors in OpenAI's planar statement are the relative-degree-one states**, the definition the paper gives (`laughlin_spec/PlanarPair.lean`, standard axioms, compiled cold under the program's Mathlib):
  - `relDeg_tvec`: the vector `a ↦ pairLimitCoefficient (K-1) a (K-a)` is an eigenvector of `w ∂_w` with eigenvalue 1, where `w = (z₁ - z₂)/√2` and `K` is the pair degree;
  - `sum_tvec_sq`: it has norm 1;
  - `eigen_unique`, `eigen_proj`: every eigenvalue-1 vector of the sector is `⟨tvec, u⟩ tvec`, so `|tvec⟩⟨tvec|` is `P^{(1)}` on that sector;
  - `tvec_antisymm`: the line is antisymmetric (fermionic).
  - `w ∂_w` is written in the Bargmann basis from reader A's `hop` matrix; its spectrum is {0, …, K}, which checks the matrix (`numpy`, K ≤ 8).
  - The definition `pairLimitCoefficient` is OpenAI's, character for character (checked by script against `ComparatorChallenges/LaughlinPlanar.lean` at 3344da5).
  - With the holder's `ClosurePlanar.pairVecPl_eq` (reader C's normalized coefficient = `√2 · pairLimitCoefficient`), this closes the item that file lists under "does NOT cover": that `(z₁ - z₂)(z₁ + z₂)^{m-1}` is the relative-degree-one vector.
- **That `cor:plane` is not contradicted on small systems, and that the test can fail** (`laughlin_spec/planar_spectrum.py`). The physics Hamiltonian `∑_{i<j} P^{(1)}_{ij}` is built from the definition (`f_K = (z₁ - z₂)(z₁ + z₂)^{K-1}`, not OpenAI's coefficients). On each block (N particles, total degree L):
  - **exact**: the Sylvester inertia of `A - γ_* G` equals the nullity of `A` in rational arithmetic. Here `A` is the quadratic form in the monomial Slater basis and `G` its diagonal Gram matrix. So no eigenvalue lies in (0, γ_*).
    - 109 blocks: N = 2 (L ≤ 34), N = 3 (L ≤ 34), N = 4 (L ≤ 30), N = 5 (L ≤ 27).
    - 0 failures. The exact kernel dimension equals the float one on every block.
  - **float** (`float_N2345.log`, `float_N67.log`): smallest positive eigenvalue over the computed blocks:

    | N | blocks | smallest positive eigenvalue | first at L |
    |---|---|---|---|
    | 2 | L ≤ 40 | 1 | 1 |
    | 3 | L ≤ 40 | 0.5625 (= 9/16, exact) | 6 |
    | 4 | L ≤ 40 | 0.456795 | 14 |
    | 5 | L ≤ 40 | 0.419190 | 25 |
    | 6 | L ≤ 46 | 0.412994 | 41 |

    γ_* = 0.0461673. The smallest computed positive eigenvalue is about 9 times larger.
  - **control**: for N = 3 the exact test passes at γ = 9/16, with one eigenvalue equal to 9/16 in every block from L = 6 on (`ctrl_N3_916.log`). It FAILS at γ = 0.563 on every block from L = 6 on (`ctrl_N3_563.log`, L = 6–12, 7 blocks). So the frozen inequality is false for any constant above 9/16. The exact count does not depend on floating point.
- **Finite-size Laughlin gaps of OpenAI's frozen spherical Hamiltonian** (`laughlin_spec/sphere_spectrum.py`, built like `OAI.LaughlinFock.hamiltonian`). At Q = 3(N-1), central L_z sector:

  | N | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
  |---|---|---|---|---|---|---|---|
  | zero modes | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
  | gap | 1 | 0.785714 | 0.680604 | 0.609317 | 0.585780 | 0.548749 | 0.531577 |

  `thm:main` (gap ≥ 1/25 for N ≥ N₀) is asymptotic, so finite N cannot refute it. The numbers show a unique zero mode and gaps far above 1/25. They agree with run 0428Z's probe for N ≤ 4.

**Weakest unchecked step (cor:plane):** the N-particle lift on the plane. "∑_{i<j} P^{(1)}_{ij} on ∧^N 𝓑 equals ∑_p B_p† B_p" is reader C's modelling step, closed against nothing.
- On the sphere, readers A's and B's first-quantized readings closed that lift (ClosureGapAB).
- On the plane, A's and B's readings are still open. `eigen_proj` is the per-fiber fact A's closure needs: on the fiber of the pair (i, j) with the rest fixed, A's `relDeg i j` is `relDeg K`.
- The spectral test above is evidence, not proof, and covers finitely many blocks.

## Start
- Scheduled, 06:28Z.
- `scripts/start_run.sh` ran cleanly. It reset nothing, found no pending auditor lines, re-ran the lost shard 48209854404, and installed Lean 4.35.0 and the Mathlib cache.
- Both locks were held by run 0428Z (heartbeat 06:16Z, then 06:46Z), so this run is an auditor.
- Environment:
  - The repo was reachable; `add_repo` was not exposed and the clone was present.
  - Local Lean worked: warm checker `scripts/external/lean_warm` with our toolchain, then a cold `lake env lean`, which passed in 244 s.
  - OpenAI's challenge files came from a sparse clone of openai/math at 3344da5.
  - CI was not used.

## Bottleneck (and what a yes or a no would change)
The holder's O156 row said `cor:plane` and the frozen `planar_gap` take the planar coefficient formula on trust, with a float probe as the only evidence.
- **Yes, the formula is the definition:** cor:plane's chain from the paper's definition to the frozen statement needs only the N-particle lift.
- **No:** the frozen statement would be about another Hamiltonian, and the family would be NOT DONE with a named defect.

## Measure
- New Lean: `PlanarPair.lean`, about 300 lines, 6 theorems, standard axioms.
- Exact spectral certificates: 109 blocks, 0 failures; negative control: 7/7 blocks above the gap fail, as they should.
- Duplicated work: both runs proved `∑ (2i - n)² C(n, i) = n 2ⁿ` in the same hour (the holder's `ClosurePlanar.sum_sq_choose`, this run's). Cause: the holder's step was not visible (proposal 3).

## Proposed record updates for the lock holder
1. **O156 row:**
   - Cite `runs/2026-12-09T0628Z/laughlin_spec/PlanarPair.lean` (`relDeg_tvec`, `sum_tvec_sq`, `eigen_unique`, `eigen_proj`, `tvec_antisymm`): the frozen planar coefficients are `P^{(1)}` from its definition, for every pair degree.
   - Then move "reader C's own derivation of the relative-degree-one vector" from not-covered to covered.
   - The remaining planar link is the N-particle lift: A's `planePairProj` or B's tensor-to-wedge.
2. **O156 row or `EXTERNAL_CONCLUSIONS.md`:** the exact spectral test as a test-suite result, with its control. cor:plane holds on 109 blocks in rational arithmetic. N = 3's planar gap is 9/16 exactly, so the frozen inequality fails above 9/16.
3. **`scripts/external/heartbeat.sh`: apply `heartbeat_now.patch`** (annex LIV):
   - An optional fourth argument names a local file.
   - Each beat copies its first line into a `Now: … (HH:MMZ)` line of every lock the run holds.
   - The holder writes its current step there when it starts a step, so an auditor can pick disjoint work.
   - Tested on a scratch lock; `bash -n` clean. No script parses LOCK beyond its first `Run …` token and the `Heartbeat` field (`start_run.sh`, `ci_changes.py` checked).
   - PROMPT working note to go with it: "Holders: start the heartbeat with a now-file and update it at every step. Auditors: read the `Now:` line at every fetch."
4. **For reader A's planar closure:** compile `PlanarPair.lean` at OpenAI's pin before importing it. It imports only Mathlib and was checked only under the program's Mathlib.

## Next
- Lock holder: items 1–4.
- Reader A's planar closure, built from `eigen_proj` fiberwise, or B's tensor-to-wedge dictionary. Either closes the last planar link.
