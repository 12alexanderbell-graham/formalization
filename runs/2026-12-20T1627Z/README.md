# Run 2026-12-20T1627Z

Scheduled; LOCK from 16:31Z (no lock held at start; 1427Z had released).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: part 2 (the system on AI science it did not produce: OpenAI's claimed proof of weak BSD over ℚ) and part 3 (the last blind-reading link of that claim closed in Lean, by formalizing the classical theorem it rested on).

**What a scientist can now trust without checking, that they could not before:** **weak Mordell–Weil over ℚ** for every elliptic curve y² = x³ + ax + b with a, b ∈ ℤ (2·E(ℚ) has finite index in E(ℚ)) is machine-checked, Mathlib only, standard axioms at OpenAI's pin (`runs/2026-12-20T1627Z/O/bsd/mw/Kummer.lean`, `KummerQ.weak_mordell_weil`); with Mathlib's height half this gives **Mordell–Weil** for these curves (`BSDClosureMW.mordellWeilQuot_proved`). On the way, **finiteness of the Selmer group K⟮S, n⟯ for number fields**, a TODO in Mathlib at the pin (`runs/2026-12-20T1627Z/O/bsd/selmer/SelmerFinite.lean`). So the last of the seven BSD reading claims of row O176, reader C's rank claim, follows from OpenAI's `RADCOM.main` with no open hypothesis (`RankMain.lean`, one line on top of run 1427Z's reduction; CI coverage dispatch 50656227404 checks it in the full environment).

**Weakest unchecked step:** OpenAI's O-bsd proof has one independent kernel, not two: replay 50618942174 PASSED match, standard axioms and nanoda at 17:04Z (job 156206789622, 165,321,429 export lines); its leanchecker (32 shards) was still running at the end.

Environment: repository reachable; no `add_repo` tool in this session (ToolSearch found none); the clone had a stale divergent local `main` (shallow), moved to origin/main; `start_run.sh` with `nohup`. Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/ext/pin` from a two-file stub (`pin_env.sh`). CI working through `gh api`.

## Bottleneck

STATE step 2: weak Mordell–Weil (`BSDClosureMW.WeakMWC`), the last named bridge under O176's readings; hardest part first, finiteness of K⟮S, 2⟯. A yes closes every BSD reading claim in Lean; a no names the exact missing theorem.

## What we did

1. **K⟮S, n⟯ finite** (`SelmerFinite.lean`, about 25 minutes): for a Dedekind domain with finite class group and finite Rˣ/(Rˣ)ⁿ, a class with every valuation divisible by n has (x) = Iⁿ (`exists_pow_eq_of_dvd_count`, from Mathlib's `FractionalIdeal.count` factorization); two such with I, J in the same ideal class differ by a unit times an n-th power; so K⟮∅, n⟯ modulo the image of units injects into the class group; K⟮S, n⟯ adds the finite valuation map to (ℤ/n)^S. Number fields: Mathlib's class number theorem and Dirichlet's unit theorem.
2. **Weak Mordell–Weil** (`Kummer.lean`, about 70 minutes), factor by factor through ℚ[T]/(T³ + aT + b), so no product decomposition of the cubic algebra is needed: halving (x₀ − T a square mod f and y₀ ≠ 0 ⇒ (x₀, y₀) ∈ 2E(ℚ), through the tangent line built from the square root); the collinear identity (x₁ − θ)(x₂ − θ)(x₃ − θ) = (ℓ(θ − x₁) + y₁)² from Mathlib's `addPolynomial_slope`; even valuations of x − θ at primes not dividing 4a³ + 27b² (the resultant identity 4a³ + 27b² = (4a² + 6aθ² − 9bθ)·f′(θ) − 9(2aθ − 3b)·f(θ)); Chinese remainder over the factors of the squarefree f; and the count: with H = 2E(ℚ) + E(ℚ)_tors (finite, Mathlib), the Kummer map is injective on E(ℚ)/H away from 0, and H/2E(ℚ) is a quotient of the torsion.
3. `WeakMWProof.lean`: `weakMWC_proved : WeakMWC`, `mordellWeilQuot_proved`. Compiled at the pin with `pin_compile.sh` (modules `Closure.BSDSelmerFinite`, `Readings.BSDC`, `Closure.BSDWeakMW`, `Closure.BSDKummer`, `Closure.BSDWeakMWProof`, all OK); `#print axioms`: propext, Classical.choice, Quot.sound.
4. `RankMain.lean`: `closure_C_rank_main : type_of% @ReaderBSDC.reading_bsd_rank := closure_C_rank_weakMW weakMWC_proved`. Manifest O-bsd +4 modules; coverage-only dispatch **50656227404** (expected `COVERAGE 7/7`). After the dispatch, all 20 modules of the O-bsd line were compiled in order at the pin against the replay's build (`fetch_build.sh O-bsd`, `pin_compile.sh`, 17:32Z–17:52Z): every one OK, `Closure.BSDRankMain` included.
5. CI read: coverage 50641580802 (run 1427Z's manifest), job 156267241220: `COVERAGE 6/7`, every module's axioms standard, C rank CONDITIONAL on `WeakMWC`, as expected. O-bsd replay 50618942174 (job 156206789622): **PASSED** match, standard axioms and nanoda (`== external replay PASSED: OAI.NumberTheory.BSD.WeakBSD proves ComparatorChallenges.BSD`); leanchecker shards started 17:14Z.
6. **Annex LIV:** four size estimates of "several runs" / "large" in two days were each finished in under 75 minutes (O113 non-vacuity, O140 uniqueness and refutations, this weak Mordell–Weil); each time Mathlib at the pin already had the hard inputs and nobody had listed them when the estimate was written. `scripts/size_claims.py` lists every open item in STATE's next step and the OPEN blockers that is sized as long work; `start_run.sh` prints it. Experiment: the next run that defers an item as long work writes its piece list with a `mathlib_concept.py` hit or named gap per piece.

## Measure

O176 BSD reading claims closed in Lean with no hypothesis: 6 → 7 of 7 (local `#closure_coverage` at the pin against the O-bsd build, 17:56Z: `COVERAGE 7/7`, `closure_C_rank_main` standard axioms; CI had confirmed 6/7 in 50641580802; CI's 7/7 is coverage dispatch 50656227404). Named bridges open on rows not DONE: 17 → 16 (`WeakMWC` proved; `MordellWeilQuot` proved through it). Mathlib TODOs proved: 1 (finiteness of K⟮S, n⟯ for number fields). New general tools: 2 files.

## Not done

- O176 stays NOT DONE: O-bsd's second kernel (leanchecker, 32 shards of 50618942174, running); the heavy leanchecker modules of O-shaav/O-shafin/O-ffbsd (50615711147, 50615743040, 50615818917 still running at 17:20Z); statement fidelity of ShaAV, FunctionFieldBSD and Tate (no Lean closure).
