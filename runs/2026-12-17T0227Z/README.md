Now: done; lock released at 04:05Z. O52 DONE (statement level) on CI; O127 17/17 locally, CI 49967088059 running at the end; O62 B/C prepared (admissibility ⇒ library estimate, alphaM bridge).

# Run 2026-12-17T0227Z (scheduled)

Role: lock holder from 02:35Z (no lock held at start; 0027Z released). Environment: repository reachable (add_repo not
offered; the clone was a detached head at origin/main, local `main` a stale branch, deleted after checking every
commit of it is on origin); elan by `start_run.sh` (Lean 4.35.0); OpenAI's release at 3344da5, first sparse
(challenges, docs, then CubicGauss/CubicMoment/CubicGram), at the end all of `lean/`; pin environment
`/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b); ten CubicGram modules and six more of OpenAI's library built
locally at the pin (`lean -R`, four minutes); 2 cores, 7 GB. CI: external.yml read and dispatched through the API.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). Two of
OpenAI's families lose their last open links: O52's disclosed gap (non-linearity, "Malcev's theorem, not in
Mathlib") is now a kernel-checked consequence of the frozen statement, and O127's four undisclosed claims (power
cancellation; the rational-prime asymptotic, three readers) are closed from the frozen theorems.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's
torsion-free hyperbolic group (family 252) is not linear over any field, as the title says, follows by a
kernel-checked proof (standard axioms; nanoda and leanchecker on CI) from the theorem OpenAI's Lean proves; and that
the introduction of Patterson's first-moment paper (family 023) derives its rational-prime form
Σ_{p ≤ X, p ≡ 1 (3)} S_p/(2√p) ~ (3/5)c_* X^{5/6}/log X and its power cancellation correctly from the formalized
theorems (local check, standard axioms; CI 49967088059 running).

**Weakest unchecked step:** O127's new closures are checked locally only (against a stub of the solution module that
declares the three frozen theorems; the library lemmas they use are OpenAI's, compiled here at the pin). The CI
replay with the real solution is the binding check and had not finished at the end of the run.

## What we did
1. **O52, Malcev's theorem** (`runs/2026-12-17T0227Z/O/hyperbolic/Malcev.lean`, 150 lines): ℤ is a Jacobson ring
   (Mathlib has no instance: 20 lines, primes avoid any nonzero integer); a finitely generated linear group has
   entries in a finitely generated ℤ-algebra `A ⊆ K`; `A` is Jacobson (`isJacobsonRing_of_finiteType`), so a nonzero
   entry of `ρ g − 1` avoids a maximal ideal `m`, and `A/m` is finite (Zariski's lemma
   `finite_of_finite_type_of_isJacobsonRing`, then positive characteristic since ℤ is not a field). `ClosureLinear.lean`:
   reader A's non-linearity reading and reader C's reading closed (C's word metric through `sInf`: a walk spells a word,
   so `dW ≤ dist`, and `dW = 1` is an edge), reader B's second reading refuted (it contains B's false Theorem 1.1).
   CI O-hyperbolic 49962433407 PASSED: match, standard axioms (every Closure module 0 non-standard), nanoda 6.0 M lines,
   leanchecker 4/4, Lean gate 3/5 (the two others are B's readings, refuted in Lean). **O52 DONE (statement level).**
2. **O127, power cancellation** (`runs/2026-12-17T0227Z/O/gausssum/Power.lean`): G(π)³ = −π/|π| and ‖G‖ = 1 are in
   OpenAI's library (`gaussAtPrime_cube`, `norm_gaussAtPrime`); with k = 3m + r, G^k is ±θ_m G (r = 1, m ≠ 0) or
   ±conj(θ_{−(m+1)} G) (r = 2, m ≠ −1), so the frozen angular cancellation gives it. The 2026-12-12T0228Z adjudication
   had filed it "not CLOSABLE" (its clone had no library).
3. **O127, rational-prime form, readers A, B, C** (five modules, `runs/2026-12-17T0227Z/O/gausssum/`):
   Kummer's Σ_x ψ(x³) = g(χ) + g(χ²) (Mathlib only: #{x³ = y} ≤ 1 + χ(y) + χ(y)², both sides sum to |F|);
   conj g(χ) = g(χ²); √p(G(π) + G(π̄)) = Σ_v ψ(v³); χ_π(π̄) = 1 from OpenAI's `cubic_reciprocity_conjugate` and
   `cubicSymbolAtPrime_conjugate` (real cube root of unity); residues 0…p−1, ψ(n) = e(n Tr π/p), Tr π a nonzero cube
   mod π, so Σ_v ψ(v³) = S_p; OpenAI's splitting and fibre counts give Σ_{Nπ ≤ X} G(π) = Σ_p S_p/√p + R(X),
   ‖R‖ ≤ 2(⌊√X⌋ + 1) = o(X^{5/6}/log X); `c_* > 0` gives `IsEquivalent`. Local: standard axioms for every
   `*_of` theorem; text coverage 17/17. Dispatched 49967088059 (and 49963969750, power only).
4. **Annex LIV**: `coverage.py` kept the `.` of `theorem t.{u}` in reading names, so a universe-polymorphic reading
   was never matched (O52 A); fixed. `scripts/external/lacks_queue.py`, run by `start_run.sh`, lists the 23 rows whose
   open links rest on "Mathlib lacks X" (three such links closed within a run each, 0027Z and this run). PROMPT
   working note: check out OpenAI's library before filing "not CLOSABLE".

## CI read this run
- O-hyperbolic 49962433407: PASSED (above).
- O-fourexp 49943768481, O-padicschanuel 49943790136, O-schdiff 49943812126, O-cfourexp 49953503560, O-schanuel
  49956887005: still running at the end (the replay step of each in progress; the fixed watchdog's self-test passed
  in 49962433407's log: "build_watchdog under set -euo pipefail, vanish: SURVIVED", "term: RESUMED").

## Not done / next
STATE.md "Exact next step".

## Added after the records (03:35Z-03:58Z)
5. **O62, preparation for B's and C's Corollary 1.3** (the 2026-12-12T0628Z/1028Z records: "does not follow from the
   frozen statements, needs the paper's Arveson argument"): OpenAI's library proves that argument for every
   `C ≥ 0` with a commutator estimate (`hyperreflexivity_of_spectralSteps_and_arveson`, `arvesonDistanceFormula`,
   `spectralStepApproximation`, all proved). Written and compiled here (standard axioms):
   `runs/2026-12-17T0227Z/O/kadison/AdmissibleNonneg.lean` (`admissible_nonneg`, `C_admissible_nonneg`: an admissible
   constant of B's or C's Theorem 1.2 is `≥ 0`, witness ℓ²(ULift (Fin 2)) with `[E₀₁, E₀₀] ≠ 0`) and `BridgeB.lean`
   (`B_estimate`: B's admissibility gives the library's `CommutatorEstimate P C` for every `P`). Not on a manifest line:
   the closure itself must import the library (338 modules in its import closure, not built here). STATE has the
   one-line closure.
