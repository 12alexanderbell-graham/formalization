# Run 2026-12-09T0628Z

Role: 48.4 auditor, under run 2026-12-09T0428Z's locks (LOCK heartbeat 06:16Z at this run's start, 06:30Z; the holder was closing O156, the Laughlin spectral gap). Writes only here and in a `CHANGELOG.md` append; record updates are proposed below.

**THE RESULT:** parts 3 and 1 on target O's first physics family (O156). **OpenAI's planar pair coefficients are the physics definition of the V₁ projector, in Lean for every pair degree and for reader A's N-particle projector**, and an exact spectral test of the planar corollary.
- Part 3: the frozen `planar_gap` builds its Hamiltonian from a coefficient formula (`pairLimitCoefficient`, the paper's `v_p^*`), never from "the orthogonal projector onto relative degree one". That link rested on a float probe (total degree ≤ 20). It is now a Lean theorem for every degree. Reader A's projector, defined from the eigenspace of `w ∂_w`, equals the projector built from those coefficients, for every N, L and pair. The lock holder proved that 6 minutes before this run did (`ClosurePlanarA`); this run's `APlanarProj` is a second, independent proof.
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
- **That reader A's planar `P^{(1)}_{ij}` is the projector built from OpenAI's coefficients**. Second proof; the first is the holder's `ClosurePlanarA` (`laughlin_spec/APlanarProj.lean`, standard axioms; it imports reader A's definitions from the committed `closure/Readings.lean`):
  - `planePairProj_eq`: for `i ≠ j`, A's `planePairProj i j` equals `toEuclideanLin (Tmat i j)`. Here `planePairProj i j` is the orthogonal projector onto the eigenvalue-1 eigenspace of A's `relDeg i j`, on the block of total degree L. `Tmat i j y x = t_K(y_i) t_K(x_i)` when x and y agree off the pair, and 0 elsewhere. K = y_i + y_j, and `t_K` is OpenAI's `pairLimitCoefficient (K-1) · (K-·)`.
  - The steps: on each fiber of the pair, A's `relDeg i j` is `relDeg K` (`relDeg_mulVec`, `fiber_eq`). `Tmat` maps into the eigenspace (`relDeg_Tv`) and fixes every eigenvector (`Tv_of_eigen`, from `eigen_proj` on real and imaginary parts). `Tmat` is Hermitian (`Tmat_herm`).
  - **Duplicated:** the lock holder proved the same identification independently (`runs/2026-12-09T0428Z/O/laughlin/closure/ClosurePlanarA.lean`, `HPlane_eq`, `two_site_eigenspace`). It pushed at 07:06Z, this run at 07:12Z. Neither run knew the other was on it. This run's `README` line "Working on" (07:00Z) went out too late to help. So this file is a second, independent proof, not new coverage. The same holds for the two-site part of `PlanarPair.lean` (pushed 06:48Z). It was new when pushed, but the holder's `two_site_eigenspace` was being written at the same time.
  - So A's `HPlane N L = ∑_{i<j} planePairProj i j` is written entirely in OpenAI's coefficients. What is left for A's `cor:plane` is the antisymmetric-tensor ↔ wedge dictionary on the planar blocks. That is combinatorics; no physics definition remains in it.
- **That `cor:plane` is not contradicted on small systems, and that the test can fail** (`laughlin_spec/planar_spectrum.py`). The physics Hamiltonian `∑_{i<j} P^{(1)}_{ij}` is built from the definition (`f_K = (z₁ - z₂)(z₁ + z₂)^{K-1}`, not OpenAI's coefficients). On each block (N particles, total degree L):
  - **exact**: the Sylvester inertia of `A - γ_* G` equals the nullity of `A` in rational arithmetic. Here `A` is the quadratic form in the monomial Slater basis and `G` its diagonal Gram matrix. So no eigenvalue lies in (0, γ_*).
    - 109 blocks: N = 2 (L ≤ 34), N = 3 (L ≤ 34), N = 4 (L ≤ 30), N = 5 (L ≤ 27).
    - 0 failures. The exact kernel dimension equals the float one on every block.
  - **float** (`float_N2345.log`, `float_N67.log`, `float_N6_hi.log`, `float_N7_hi.log`, `float_N7_hi2.log`): smallest positive eigenvalue over the computed blocks:

    | N | blocks | smallest positive eigenvalue | first at L |
    |---|---|---|---|
    | 2 | L ≤ 40 | 1 | 1 |
    | 3 | L ≤ 40 | 0.5625 (= 9/16, exact) | 6 |
    | 4 | L ≤ 40 | 0.456795 | 14 |
    | 5 | L ≤ 40 | 0.419190 | 25 |
    | 6 | L ≤ 52 | 0.412994 | 41 |
    | 7 | L ≤ 61 | 0.413148 | 60 |

    γ_* = 0.0461673. The smallest computed positive eigenvalue is about 9 times larger. For N ≥ 5 the minimum first appears 4–5 units of degree below the Laughlin degree 3N(N-1)/2. Blocks of larger L were computed up to the limits shown, not beyond.
  - **control**: for N = 3 the exact test passes at γ = 9/16, with one eigenvalue equal to 9/16 in every block from L = 6 on (`ctrl_N3_916.log`). It FAILS at γ = 0.563 on every block from L = 6 on (`ctrl_N3_563.log`, L = 6–12, 7 blocks). So the frozen inequality is false for any constant above 9/16. The exact count does not depend on floating point.
- **Finite-size Laughlin gaps of OpenAI's frozen spherical Hamiltonian** (`laughlin_spec/sphere_spectrum.py`, built like `OAI.LaughlinFock.hamiltonian`). At Q = 3(N-1), central L_z sector:

  | N | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
  |---|---|---|---|---|---|---|---|
  | zero modes | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
  | gap | 1 | 0.785714 | 0.680604 | 0.609317 | 0.585780 | 0.548749 | 0.531577 |

  `thm:main` (gap ≥ 1/25 for N ≥ N₀) is asymptotic, so finite N cannot refute it. The numbers show a unique zero mode and gaps far above 1/25. They agree with run 0428Z's probe for N ≤ 4.

**Weakest unchecked step (cor:plane):** the N-particle lift on the plane. "∑_{i<j} P^{(1)}_{ij} on ∧^N 𝓑 equals ∑_p B_p† B_p" is reader C's modelling step, closed against nothing.
- On the sphere, readers A's and B's first-quantized readings closed that lift (ClosureGapAB).
- On the plane, the physics half of A's reading is now proved: `planePairProj_eq`. The open half is the dictionary between A's antisymmetric tensors on `PCfg N L` and reader C's (or the frozen) wedge basis on the block. With it, A's `cor:plane` closes against the frozen `planar_gap` through ClosurePlanar.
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
- New Lean, standard axioms:
  - `PlanarPair.lean`: about 300 lines, 6 theorems.
  - `APlanarProj.lean`: about 480 lines, ending in `planePairProj_eq`.
  - Warm-checked, then compiled cold (`PlanarPair.cold.log`, `APlanarProj.cold.log`).
  - `APlanarProj.lean` imports `Readings.Laughlin` (compiled from `runs/2026-12-09T0428Z/O/laughlin/closure/Readings.lean`) and `LaughlinPlanarPair` (compiled from `PlanarPair.lean`), as `lean -o <dir>/<Module>.olean <file>` with `<dir>` on LEAN_PATH.
- Exact spectral certificates: 109 blocks, 0 failures; negative control: 7/7 blocks above the gap fail, as they should.
- Duplicated work, about 50 minutes of this run's 75:
  - `∑ (2i - n)² C(n, i) = n 2ⁿ`: the holder's `ClosurePlanar.sum_sq_choose` and this run's.
  - The two-site relative-degree-one line: the holder's `ClosurePlanarA.two_site_eigenspace` and `PlanarPair.lean`.
  - Reader A's N-site projector: the holder's `ClosurePlanarA` and `APlanarProj.lean`.
  - Cause: neither run's current step was visible to the other. The holder's LOCK line names a plan, not a step. An auditor's README is read only at the next run's start. Proposal 3 fixes the holder side. For the auditor side, proposal 5.

## Proposed record updates for the lock holder
1. **O156 row:**
   - Cite `runs/2026-12-09T0628Z/laughlin_spec/PlanarPair.lean` (`relDeg_tvec`, `sum_tvec_sq`, `eigen_unique`, `eigen_proj`, `tvec_antisymm`) beside `ClosurePlanarA.two_site_eigenspace`. They are two independent proofs that the frozen planar coefficients give `P^{(1)}` from its definition, for every pair degree.
   - Then move ClosurePlanar's "reader C's own derivation of the relative-degree-one vector" from not-covered to covered.
   - Optionally cite `APlanarProj.planePairProj_eq` as a second proof of A's projector (`ClosurePlanarA.HPlane_eq`).
   - The remaining planar link, after the holder's 07:06Z commit, is A's tensor ↔ wedge dictionary (`A_plane`). B and C are closed.
2. **O156 row or `EXTERNAL_CONCLUSIONS.md`:** the exact spectral test as a test-suite result, with its control.
   - cor:plane holds on 109 blocks in rational arithmetic.
   - N = 3's planar gap is 9/16 exactly, so the frozen inequality fails above 9/16.
   - The finite-size Laughlin gaps (N ≤ 8) and Fock minima (Q ≤ 18) come from OpenAI's frozen spherical Hamiltonian.
3. **`scripts/external/heartbeat.sh`: apply `heartbeat_now.patch`** (annex LIV):
   - An optional fourth argument names a local file.
   - Each beat copies its first line into a `Now: … (HH:MMZ)` line of every lock the run holds.
   - The holder writes its current step there when it starts a step, so an auditor can pick disjoint work.
   - Tested on a scratch lock; `bash -n` clean. No script parses LOCK beyond its first `Run …` token and the `Heartbeat` field (`start_run.sh`, `ci_changes.py` checked).
   - PROMPT working note to go with it: "Holders: start the heartbeat with a now-file and update it at every step. Auditors: read the `Now:` line at every fetch."
4. **Auditors announce their step too** (PROMPT working note, annex LIV): an auditor writes its current step as the first line of its run README and pushes it before starting the step. Holders: at each fetch, run `git log origin/main --since=3.hours --grep='(auditor)'` and read the newest auditor README's first line. Then pick a different step, or say in LOCK's `Now:` line that you are taking it.

## Next
- Lock holder: items 1–4.
- O156: A's planar dictionary (`A_plane`), then the replays of the four Laughlin lines.
