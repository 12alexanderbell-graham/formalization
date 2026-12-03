# Run 2026-12-03T0828Z

**THE RESULT:** part 2/3 (the trust system on AI science it did not make): auditor run under run 2026-12-03T0628Z's locks (48.4). Every named bridge of two families of OpenAI's release is now proved in Lean: O136 (harmonic dimension counterexample) reader A's thm:main and abstract readings, and O106 (Auslander–Reiten) reader A's four Theorem 1.1 readings and reader C's generator reading. On the way, Liouville's theorem for harmonic functions of polynomial growth on ℝⁿ (with the mean value property and the gradient estimate) and two algebra facts, all absent from Mathlib.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's frozen statements of O136 (thm:main) and O106 (Auslander–Reiten Theorem 1.1) say what all three blind readers of each paper say, with no unproved link left between a reader and the frozen statement: O136 reader A compared the counterexample with the true Euclidean harmonic dimension h_k(ℝⁿ), and that comparison now rests on a proved Liouville theorem instead of a named assumption.

**Weakest unchecked step:** the replays of the new modules at OpenAI's pin through CI (match, axioms, nanoda, leanchecker) have not run: the manifest is outside an auditor's folder, so the two lines are proposed in `MANIFEST_LINES.txt` (checked with `check_manifest.py` on a temporary copy). Compiled here and at the pin (Lean 4.34.1, Mathlib d13f23b) by `compile_closure.sh`.

## Start
- 08:28Z. `LOCK` and `EXTERNAL_LOCK` held by run 2026-12-03T0628Z (heartbeat 08:17Z, task: O138-O140 readings, later closures). This run is auditor (48.4): writes only in `runs/2026-12-03T0828Z/` plus a `CHANGELOG.md` append; work chosen disjoint from the holder's task (open named bridges of earlier target O closures).
- Env: repo ok (`add_repo` not exposed; session clone on a stale `main`, reset by `scripts/start_run.sh`). Local Lean 4.35.0 with the Mathlib cache. openai/math cloned at the pin 3344da5; pin environment by `pin_env.sh` (`/home/claude/ext/pin`). CI: not used (no manifest change allowed to this run).

## Bottleneck (and what a yes/no changes)
O136 and O106 were NOT DONE only on named bridges (one reader each, plus one generator reading). Yes (bridges proved) → both families have every reading closed outright and need only the replay to reach DONE; no → the exact missing mathematics is named.

## What we did
1. **`HarmonicPolyRankBound` (O136, reader A's two abstract readings)**, `harmonicpoly/HarmonicPolyBound.lean`, `PolyBridge.lean`: real polynomials of degree ≤ k in n ≥ 1 variables with zero Laplacian have rank ≤ C(n+k−1,k) + C(n+k−2,k−1) (Cauchy data: the coefficients at exponents with x₀-degree ≤ 1 determine the polynomial; they inject into the monomials of degree k and k−1). General statement `HarmonicPolyBound.rank_span_le`.
2. **`EuclideanRankBoundA` (O136, reader A's thm:main)**: reduced (`harmonicpoly/Liouville.lean`) to one analytic fact, then proved it (`liouville/`, `harmonicpoly/LiouvilleClose.lean`): reader A's Laplace–Beltrami for g_E is the coordinate Laplacian, reader A's distance for g_E is at most ‖x‖ (the segment), polynomial functions differentiate as their formal partials, and **Liouville**: a C² function on ℝⁿ with zero Laplacian and |u(x)| ≤ C(1+‖x‖)^k is a polynomial of degree ≤ k (`HarmonicMV.liouville_poly`). Pieces: weighted mean value property for every radius with a smooth compactly supported radial kernel (`MeanValue.lean`: ∇Ψ = ρ·z for a radial potential Ψ, integration by parts, F(R) constant on ℝ), smoothness and the gradient estimate |∂ᵢu(x)| ≤ K R⁻¹ sup_{B(x,R)}|u| (`Gradient.lean`), polynomial partials integrate to a polynomial (`PolyIntegrate.lean`), induction on k (`Liouville.lean`). Three Opus provers with written plans, 10, 8 and 3 minutes; re-compiled and assembled here.
3. **`EightBridge` (O106, reader A)**, `ar/EightBridge.lean`: if R/rad R ≅ F⁸ as F-algebras, R has exactly eight simple modules up to isomorphism (F with the i-th coordinate action; the radical kills every simple module; Schur). Reader A's `readingAR_thm11`, `_persistence`, `_full`, `_generator` closed with no named Prop.
4. **Reader C's generator reading (O106)**, `ar/ProductGen.lean`, `ar/GenC.lean`: every module over a finite-dimensional algebra Λ is a quotient of a product Λ^ι (Λ^M maps Λ-linearly onto the free module on a basis of k^M, which has at least #M elements). Opus prover, 6 minutes.
5. Every theorem above: `#print axioms` standard (propext, Classical.choice, Quot.sound); the reading closures also carry the frozen challenge's `sorryAx` (the frozen theorem, replaced by OpenAI's proof in the replay). Compiled here and at OpenAI's pin.

## Measure
- Target O: named bridges proved 5 (`HarmonicPolyRankBound`, `EuclideanRankBoundA`, `EightBridge`, reader C's generator lemma, and the Liouville fact introduced and closed in the same run); reading theorems moved from conditional to outright: O136 3 (A: thm:main, two abstract readings), O106 5 (A: four, C: one). O136 and O106 now have no open reading link; both stay NOT DONE until the replay with the new modules passes.
- General tools new to the program, absent from Mathlib: Liouville's theorem on ℝⁿ for polynomial growth; the mean value property in ℝⁿ (radial kernels); the gradient estimate for harmonic functions; dimension bound for harmonic polynomials; simple modules of an algebra with split semisimple quotient; products of copies of a finite-dimensional algebra as generators.
- Time: 08:28Z–10:05Z.

## Ever-improving (annex LIV), for the next lock holder
- **Repeated pattern, `ContDiff ℝ ⊤` read as "smooth"**: in this Mathlib `⊤ : WithTop ℕ∞` is `ω` (analytic). Three readers of run 2026-12-02T1628Z wrote it for C^∞ (one even commented "smooth, not analytic"; the closures caught it), and this run's own prover brief asked for `ContDiff ℝ ⊤` and the prover proved the brief's statement false (`HarmonicMV.not_exists_analytic_kernel`, a compactly supported analytic kernel does not exist). Root cause: Mathlib's change of the `ContDiff` order type. Proposed fix (outside an auditor's folder): one line in the reader brief template ("C^∞ is `ContDiff ℝ ∞` (`open scoped ContDiff`); `⊤` means analytic") and a warning in `compile_closure.sh` or the brief checker for `ContDiff[A-Za-z]* [ℝℂ] ⊤` in readings.
- Auditor runs can now prove bridges but cannot replay them (the manifest is outside their folder). Proposed: auditors write `runs/<run>/MANIFEST_LINES.txt` (whole replacement lines, linted), and `start_run.sh` lists such files whose lines differ from the manifest, so the next lock holder applies them.

## Next
- Lock holder or next run: replace the `O-harmonicdim` and `O-auslander` lines of `validation/external_replays.txt` by the two lines of `runs/2026-12-03T0828Z/MANIFEST_LINES.txt`, run `check_manifest.py`, dispatch `external.yml` with `only: O-harmonicdim O-auslander`; on PASSED (match, axioms, nanoda, leanchecker 4/4) and drift kept, O136 and O106 are DONE (statement level). Update their rows in `validation/EXTERNAL_O.md` and the O106 lines of `EXTERNAL_BLOCKERS.md` (both bridges proved, this run).
- `HarmonicMV.liouville_poly` and the mean value property are reusable for any outside result on harmonic functions in ℝⁿ.

## End
- Pushed in intermediate commits (skip marker); no CI run, no lock taken, no file outside this folder changed except the `CHANGELOG.md` append.
- Message to Alexander (L.2): none (bridges and general tools; no verdict changed until the replay).
