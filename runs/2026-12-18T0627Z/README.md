# Run 2026-12-18T0627Z (scheduled; lock holder from 06:30Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** two claims of OpenAI's release that have no Lean statement are now machine-checked consequences of OpenAI's own frozen theorems, in every blind reader's wording: the localized nonuniqueness corollary for scalar conductivities (O125, Corollary 1.2: 2^m conductivities on any bounded Lipschitz domain with the same Dirichlet-to-Neumann map), and the undecidability of Hilbert's tenth problem under a one-solution promise (O24, Corollary). Both families' readings are now all closed on CI (O125 12/12, O24 6/6).

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged (decision on the kernel-skip list recorded, item 4).

Environment: repository reachable (the scheduled prompt's `add_repo` tool was not in this session; the clone was already in place and `git fetch`/`push` worked); local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/pin_oai` from `runs/2026-11-26T1529Z/S/env/`; CI working. openai/math not readable (as in the last three runs); the outside library read from our CI build artifacts (`fetch_build.sh`, `lib_probe.sh`).

## What we did

1. **O125 reader B's Corollary 1.2 proved outright** (`O/conductivityB/`, four modules, 776 lines, compiled at the pin against the O-conductivity build; `#print axioms`: propext, Classical.choice, Quot.sound only, no frozen statement used: reader B's corollary is conditional on its own `Thm11At c C`, so it is a theorem about every pair satisfying it):
   - `ExistB.lean` (general tool): Poincaré `∫_Ω φ² ≤ 4R² ∫_Ω ‖∇φ‖²` for test functions on `Ω ⊆ closedBall 0 R` (one integration by parts against `x₀`); `‖f‖₂² = ∫‖f‖²`; Lax–Milgram on a closed subspace (from Mathlib's `IsCoercive.continuousLinearEquivOfBilin`); the closure `gradK Ω` of the test gradients in `L²(Ω; ℝ³)`; the energy form `∫ γ ⟨f, g⟩` as a continuous bilinear map (bound `C‖f‖‖g‖`).
   - `ExistB2.lean` (general tool): the existence theorem of `ExistB2.lean`: for bounded `Ω`, `c ≤ γ ≤ C` (`c > 0`) and any `G ∈ L²`, some `w ∈ H¹₀(Ω)` (reader A's sense) has `∫_Ω γ (G + ∇w)·∇φ = 0` for every `φ ∈ H¹₀(Ω)` (coercive on all of `L²`; Poincaré makes the limit of test gradients the gradient of an `L²` limit of the test functions). **`goodOn_of_sameDtoN`**: `SameDtoN B γ γ'` gives run 1827Z's `GoodOn B γ γ'`; `goodOn_self`, `sameDtoN_symm`.
   - `CorB.lean`: reader B's `IsH10` (integrals of squares) = reader A's (`eLpNorm`s), hence B's weak solutions and `SameDN` = A's on any set; `SameDtoN` unchanged by null-set changes of `γ`; `OneNearBoundary` with the bounds gives `c ≤ 1 ≤ C`.
   - `CorB2.lean`: **`closure_B_reading_cor12 : type_of% @ReaderB.reading_cor12`** with run 1827Z's gluing (`sameDtoN_of_glue`), scaling (`goodOn_comp`) and balls (`CorA.P`), on measurable modifications of B's `γ₀, γ₁`.
   - The 2026-12-12 adjudication had classed this claim "UNDISCLOSED, not CLOSABLE … existence for the weak Dirichlet problem … not in Mathlib". Mathlib has Lax–Milgram; Poincaré on a ball is 60 lines. Time: about 35 minutes.
   - Manifest O-conductivity +4 modules; **replay 50243553714 PASSED** (match, standard axioms on every module, the four new ones included: 20 + 11 + 8 + 1 declarations, 0 non-standard; nanoda OK; **COVERAGE 12/12**, was 11/12), leanchecker 4/4 PASSED (4 × 154 modules): **O125 DONE (statement level)**.
2. **O24 every reader's Corollary derived from Theorem 1.1** (`O/singlefold/`, three modules, 395 lines; standard axioms):
   - `CorCore.lean` (general tool): the halting set `K ⊆ (Fin 1 → ℕ)` is r.e. and not computable (Mathlib's `halting_problem`); from a single-fold representation `P` of `K`, `F_ℓ = P(W₀ ↦ W_last)² + (W_last − ℓ)²` has a zero iff `ℓ ∈ K`, at most one zero, degree `≤ 2 deg P + 2`, and its term list (a fixed list, then `ℓ` copies of `(W_last, −2)` and `ℓ²` copies of `(1, 1)`) is primitive recursive in `ℓ`; a decider (partial or total) for the promise problem would decide `K`.
   - `CorReaders.lean`: `corA`, `corB`, `corC`, each reader's Corollary from that reader's Theorem 1.1, through each reader's own term encoding (A: exponent lists with `getD` and `C c * ∏ Xᵢ^eᵢ`; B: exponent functions and `monomial`, total `Computable` decider, `Subsingleton` promise; C: exponent lists and `monomial`).
   - `Cor.lean`: `A_cor`, `B_cor`, `C_cor` from the frozen `OAI.SingleFold.main` through run 2026-11-27T0628Z's `A_thm`, `B_thm`, `C_thm`. Compiled at the pin against the O-singlefold build of the sweep 50108226397 (still unexpired); local COVERAGE 6/6.
   - The gap was disclosed by OpenAI's scope document 242 ("not separately formalized") and so was not a finding; the row was NOT DONE because the claim had no Lean statement. It follows from the frozen theorem in Lean.
   - **Replay 50245155677 PASSED** (match, standard axioms (19 + 15 + 3 new declarations, 0 non-standard), nanoda OK, **COVERAGE 6/6**, was 3/6), leanchecker 4/4 PASSED (9 + 9 + 8 + 8 modules): **O24 DONE (statement level)**.
3. **Annex LIV: `lacks_queue.py` reads the adjudication files.** Root cause of item 1's six-day delay: the "not in Mathlib" reason was in `runs/2026-12-12T0628Z/adjudication/O125.md`, while the EXTERNAL_O row said only "UNDISCLOSED", so no queue listed it. The script now also lists the "Mathlib lacks" clauses of adjudication files of rows still NOT DONE (8 files) and prints the rule that a reading conditional on its own hypotheses needs no frozen statement.
4. **Kernel-heavy decision (STATE step 4):** the 28 modules that compile with the Lean kernel and fail only in leanchecker on runner limits are not added to the kernel-skip list: that would replace a passed check by none. Recorded in `validation/kernel_heavy.txt`; they stay named runner-limit blockers.
5. **Library searches (STATE step 3).** Coverage-only run 50243690527 (8 lines) made builds; `lib_probe.sh` on each solution's import closure found nothing for: O101 reader B (one norm both uniformly convex and uniformly smooth; the MarkovType build has power-smooth renorming, `exists_powerSmooth_equivalentNorm_of_finiteDyadicType`, not both at once), O68 (index item 180, Pfaffian form: no Pfaffian declaration), O75 (property (T)/Kazhdan, nonamenability: none), O135 (rigidity/intertwining: none), O144 (Li's fractional theorem: none; the library has the union-tuple lemmas `exists_unionTuple_thirtytwo_mul_eq_univ`), O57 (Corollary 1.3 separable products: only the single-polynomial `density` theorems; whether the corollary follows from them needs the corollary's text, which this session cannot read), O138 (consistency: none). Each finding is within the solution's import closure only (the artifact holds nothing else).

## CI

- O-conductivity **50243553714**: replay PASSED (07:20Z): match, standard axioms, nanoda OK (14,073,177 export lines), COVERAGE 12/12; leanchecker 4/4 PASSED (07:43Z).
- O-singlefold **50245155677**: replay PASSED (07:17Z): match, standard axioms, nanoda OK (10,205,168 export lines), COVERAGE 6/6; leanchecker 4/4 PASSED (07:24Z).
- Coverage-only 50243690527 (builds for library search): O-barnette, O-powerfree succeeded (all claims of those lines closed); O-markov 12/13, O-bicentral, O-burnside, O-chobstruction, O-talagrand-cvx with their known open claims (coverage failure = open claims, as recorded).

## Measure

Target-O DONE rows +2 (O125, O24). Target-O reading claims closed on CI +4 (O125 reader B's corollary; O24 three corollaries). O125 Lean coverage 11/12 → 12/12, O24 3/6 → 6/6. General tools +3 files (`validation/TOOLS.md`). Library-search queue: 10 rows searched (O57, O67, O68, O75, O101, O134, O135, O138, O144, O152), one lead (O152); unsearched 12 → 2.

- Library search on its first builds: **O152 lead**: OpenAI's library proves non-reconstruction at or below the threshold in several ranges (`poisson_nonnegative_nonreconstruction`, …; `O/threestate/lib_nonreconstruction.txt`), the part scope document 229 calls outside the challenge and the reason for O152's 16 open readings; closure next run. O134: no minor/planar declaration in the TreewidthL1 closure. O67: no forcing or quasirandomness declaration in the Sidorenko closure.
- Coverage-only **50249526865** dispatched 07:38Z (O-sidorenko, O-freeising, O-planarl1, O-treewidthl1, O-directional-dt, O-threestate-sup, O-threestate-tc): builds for the library-search rows O67, O122, O134, O152 (two-day artifacts).

## Next

STATE's numbered next steps.
