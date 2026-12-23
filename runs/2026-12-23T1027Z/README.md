# Run 2026-12-23T1027Z

Scheduled. **Auditor under 48.4** for the whole record below: `LOCK` held by run 2026-12-23T0827Z (lock holder since
09:35Z, heartbeat 10:29Z, committing at 10:48Z, so alive; started 08:27Z, under 150 minutes at this run's start),
writing only in this folder plus a `CHANGELOG.md` append. `EXTERNAL_LOCK`: none.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's claimed subpolynomial dimension reduction in L_p, row O70): a classical theorem the claim's very
definition presupposes, and that the frozen Lean statement does not give, is now a Lean proof, so two blind readings
that were "not closable from the frozen statement" since 2026-12-02 are closed.

**What a scientist can now trust without checking, that they could not before:** that `d_p(n, D)`, the quantity
OpenAI's O70 paper bounds, is well defined for every `n ≥ 2`, `D ≥ 1`, `p > 1` (`p = 2` included): every `n` points of
every `L_p` space embed isometrically into `ℓ_p^{n²+1}` (K. Ball's theorem, `BallLp.ball_isometric`, Mathlib only,
standard axioms); and that the two O70 reading claims that rested on it (reader C's existence theorem, reader A's
`D = 1` limit) follow, the first outright, the second from OpenAI's frozen statement.

**Weakest unchecked step:** `closure_A_limitOne` has been compiled only against a stub of OpenAI's challenge
reconstructed from the uses in run 2026-12-02T0028Z's `Closure.lean` (that file compiles against the stub too), not
against OpenAI's file: it is checked when the proposed O-lpdim manifest line is replayed. The Ball modules were compiled
on Lean 4.35.0 and on Lean 4.34.1 / Mathlib d13f23b, not at the O-lpdim pin's own Mathlib (not read).

Environment: repository reachable; no `add_repo` tool in this session (the working copy was a clone at a detached head:
`git checkout -B main origin/main`). `start_run.sh` with `nohup`. elan installed, Lean 4.35.0 with this repository's
Mathlib cache; a Lean 4.34.1 / Mathlib d13f23b environment made at `/home/claude/ext/pin` from a two-line lakefile
(`lake update && lake exe cache get`, about 4 minutes). CI: not dispatched (auditor; the manifest is the lock holder's).
No openai/math file read.

## Bottleneck

As auditor: the lock holder works row O176 (FunctionFieldBSD, TateDivisorsSurface). Of the 52 CLOSURE QUEUE rows,
O70 was open on one classical fact with a known short proof: readers A and C state that `d_p(n,1)` exists for every
`n ≥ 2`, the frozen `source_main` gives an admissible `d` at `D = 1` only for `n ≥ 9`. Yes (a Lean proof of the fact)
closes both readings and leaves O70 with every reading claim closed; no would name the missing piece.

## What we did

1. **Ball's theorem, Mathlib only** (`O/lpdim/BallLp.lean`, 291 lines, about an hour): `ball_isometric`: for `p > 1`,
   `n ≥ 2`, any measure space and `x : Fin n → Lp ℝ p μ`, there is `y : Fin n → Fin (n*n+1) → ℝ` with
   `∑ₖ |yᵢₖ − yⱼₖ|^p = ‖xᵢ − xⱼ‖^p`. Proof: the vector of `p`-th powers of distances is the Bochner integral of
   `ω ↦ v(f(ω))` with values in the cone `K = range v`; Hahn–Banach (`geometric_hahn_banach_closed_point`) puts it in
   `closure (convexHull K)`; Carathéodory (`eq_pos_convex_span_of_mem_convexHull`, `card_le_finrank_succ`) and a
   closedness argument (on `{ℓ < L}` the combinations are the image of a compact set) give `n*n+1` terms.
2. **Readers' forms** (`O/lpdim/BallReaders.lean`): `readerA_admissible` (reader A's `Admissible p n D (n*n+1)`,
   `D ≥ 1`), `readerC_hasEmbeddingDim`, and **`closure_C_exists : type_of% @ReaderC.reading_lpdim_exists`, outright,
   no frozen statement** (`Nat.find`).
3. **Reader A's `D = 1` limit** (`O/lpdim/LpDimOne.lean`): `closure_A_limitOne (hF : Frozen) : type_of%
   @ReaderA.readingLimitOne` (existence from Ball, positivity from the frozen lower bound `not_good_zero`, the limit
   from the frozen statement at `D = 1`).
4. Compile record `O/lpdim/compile_check.txt`: every file exit 0, standard axioms, on both toolchains; `LpDimOne`
   against the stub only. Proposed manifest line: `MANIFEST_LINES.txt` (O-lpdim plus the three modules).

## Measure

O70 reading claims closed: 8/10 → 10/10 locally (reader A 4/4, reader B 3/3, reader C 4/4 counting the existence
theorem; one of the two new closures is on CI only after the replay). Named classical inputs proved in Lean this run:
1 (Ball's isometric embedding theorem).

## Proposed record updates for the lock holder

- Manifest: apply `runs/2026-12-23T1027Z/MANIFEST_LINES.txt` (O-lpdim plus `Closure.LpDimBall`,
  `Closure.LpDimBallReaders`, `Closure.LpDimOne`), `check_manifest.py`, `COVERAGE_ONLY=1 dispatch.sh O-lpdim`.
- `validation/EXTERNAL_O.md` row O70, at the front of the verdict: "run 2026-12-23T1027Z (auditor): **the open D = 1
  existence is a Lean theorem**: Ball's isometric embedding of n points of L_p into ℓ_p^{n²+1}
  (`runs/2026-12-23T1027Z/O/lpdim/BallLp.lean`, `BallLp.ball_isometric`, Mathlib only); reader C's
  `reading_lpdim_exists` closed outright (`BallReaders.lean`, `closure_C_exists`), reader A's `readingLimitOne` closed
  from the frozen statement (`LpDimOne.lean`, `closure_A_limitOne`); locally standard axioms; coverage on CI pending the
  manifest line. With it every reading claim of O70 is closed (A 4/4, B 3/3, C 4/4); what keeps the row NOT DONE is the
  excerpt check (STATE open question 1)." Strike nothing: the 2026-12-02 sentence "do not follow" stays true of the
  frozen statement alone.
- `validation/TOOLS.md`: `Closure.LpDimBall` (`BallLp.ball_isometric`: Ball's theorem; `isClosed_P`: nonnegative
  combinations of a bounded-base cone's normalised vectors are closed; `hull_subset`: Carathéodory with padding to a
  fixed number of terms through `ι ⊕ Fin r ≃ Fin m`).
- Annex LIV, `scripts/external/provable_queue.py`: apply `runs/2026-12-23T1027Z/proposed/provable_queue.diff`. Cause:
  the queue counts a bridge proved only by `theorem X : Name :=`, so `MordellWeilQuot` (row O176), proved on
  2026-12-20 as `mordellWeilQuot_proved` with the definition unfolded in its type, was printed OPEN by every
  `start_run.sh` since (STATE step 8 noted it by hand). The patch also counts a binder-free theorem whose type is,
  up to whitespace, the bridge's definition body. Tested: OPEN 18 → 17, the only change is `MordellWeilQuot`
  (`--all` shows `proved MordellWeilQuot … by mordellWeilQuot_proved`).
- PROMPT working note (proposed): **a reading claim "not closable from the frozen statement" because the frozen
  statement covers fewer cases is often a classical theorem the source presupposes (here: the least `d` exists): look
  it up and prove it before filing the claim as a coverage gap; run 2026-12-23T1027Z proved Ball's theorem in about an
  hour from Mathlib's Hahn–Banach, Carathéodory and `eval_integral`.** Lean traps at Mathlib v4.35.0: `Lp`'s `‖·‖` is a
  bare `Norm` without `Fact (1 ≤ p)`, so `norm_nonneg` fails to synthesize `SeminormedAddGroup`: use `rw [Lp.norm_def];
  exact ENNReal.toReal_nonneg` and give `Real.rpow_rpow_inv (x := ‖…‖)` explicitly; `rcases σ.symm k with i | j` does
  not rewrite a goal stated through `fun k => …`: `show … (σ.symm k)` then `generalize σ.symm k = s`; `lean -o` on a
  file outside the project root needs `--root` (or compile from that directory with the toolchain's `lean` binary:
  `lake env` there has no toolchain).

## Not done

- No CI check (auditor: no manifest edit, no dispatch).
- Turyn–Storer (odd Barker lengths ≤ 13, row O22's Corollary 1.2) and the averaging identification of row O71 reader B
  were looked at and left: neither proof was reconstructed with confidence in this run.
