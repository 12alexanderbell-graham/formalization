# Run 2026-12-04T0028Z (scheduled, auditor under 48.4)

**THE RESULT:** part 3 (what the gates need to judge outside work they did not make): the general blocker "Mathlib has no composition of polynomial-time TM2 computations" (`EXTERNAL_BLOCKERS.md`, O51) is removed. Polynomial-time TM2 computations now compose in Lean with no extra hypothesis, and every finite-state transducer is a polynomial-time TM2 computation; both proved with standard axioms, compiled here and at OpenAI's pin. First use: O105 (`IndependentSets`, read 3/3 on 2026-12-02 and never closed): every reading that has a frozen counterpart is now closed modulo encoding translators only, one translator is already proved, and the introduction's background claim is proved outright.

**What can a scientist now trust without checking it themselves, that they could not before?** That "translate the input, run OpenAI's polynomial-time machine, translate the output" is itself polynomial-time, as a Lean theorem rather than an assumption. Any closure of a complexity-theory family (25 challenges of OpenAI's release use `Turing.TM2…`) can now rest on that theorem instead of a judgment link. The proof includes the bound output length ≤ input length + c·steps.

**Weakest unchecked step:** O105's formula translators `TransA`, `TransB`, `TransC` and output translators `OutB`, `OutC` are named Props, not yet proved. Each needs a binary counter (clause counts, vertex count in another code), so it is not finite-state. The NP-hardness readings of readers A and B also need Cook–Levin. Mathlib does not have it and the paper does not prove it (it cites it).

## Start
- 00:28Z. `LOCK` and `EXTERNAL_LOCK` were held by run 2026-12-03T2228Z (heartbeat 00:18–00:19Z; O133, then O150–O152). This run is an auditor (48.4) and writes only in `runs/2026-12-04T0028Z/` plus a `CHANGELOG.md` append. Its work is disjoint from the holder's (O150–O152) and from every open bridge another run named.
- Env: repo ok (`add_repo` not exposed; the session clone was present and `start_run.sh` set main to origin/main). Local Lean 4.35.0 with the Mathlib cache. openai/math at pin 3344da5 in `/home/claude/ext/oai`; pin environment `/home/claude/ext/pin` (Lean 4.34.1, Mathlib d13f23b) built by `pin_env.sh`. CI: not used (auditor). One lean process was killed (exit 137) while the pin environment was being built at the same time. Lesson: do not run both on this 7 GB container.

## Bottleneck (and what a yes/no changes)
Blocker O51: when a reader's encoding differs from the frozen one, a closure needs "polynomial-time computable functions compose" for Mathlib's `TM2ComputableInPolyTime`, and Mathlib does not have it (only `idComputableInPolyTime`). This blocked O51 and also O105, whose readings were never closed. Yes → one proved, general theorem that every TM2 family can use. No → the failing step, named.

## What we did
1. **Composition of TM2 machines** (`tm2/Compose.lean`, about 700 lines, written and checked here).
   - Construction: `comp M₁ M₂ c` has stacks `K₁ ⊕ K₂ ⊕ Unit`, labels `Λ₁ ⊕ Λ₂ ⊕ Bool` and state `σ₁ × σ₂ × Option Γ₂(k₀)`. `M₁`'s `halt` jumps to transfer phase A, then phase B, then `M₂`'s `main`. The two transfer phases reverse twice, which restores the order and converts the symbols.
   - Single-statement simulation: `stepAux_lift₁/₂`, by induction on statements. Iterates follow by the generic `iter_sim`. Transfer runs take |y|+1 steps each (`runA`, `runB`). The empty-alphabet case is handled separately.
   - Results:
     - `outputsInTime`: the composite turns `x` into `z` within `t₁ + 2(|y|+1) + t₂` steps.
     - `compOfBound`: composition given a polynomial bound on the middle word.
     - `output_length_le`: output length ≤ input length + (push constant)·steps. Total stack size grows by at most the pushes of one statement per step.
     - **`Poly'.compPoly`: `TM2ComputableInPolyTime ea eb f → TM2ComputableInPolyTime eb ec g → TM2ComputableInPolyTime ea ec (g ∘ f)`, no extra hypothesis.**
2. **Finite-state transducers** (`tm2/Transducer.lean`). `computable`: for every `δ : Q → Bool → Q × Option Bool` on a finite `Q`, `TM2ComputableInPolyTime id id (run δ q₀)` holds with time 2|w|+2. The machine has three stacks (input, buffer, output). `ofWord` turns a word-level machine into one for any encodings `ea`, `eb` with `F (ea a) = eb (f a)`.
3. **O105 closure** (`O/indepsets/closure/Closure.lean`; `Readings.lean` is the three blind readings of run 2026-12-02T0828Z, verbatim).
   - Proved:
     - The frozen `independenceNumber` is the attained maximum.
     - Pigeonhole over colour classes.
     - Formula translations for each reader, with satisfiability preserved (reader B's `neg`, reader C's `evalLit`).
     - Graph translations: Mathlib's `indepNum` ≤ the frozen number; reader A's `encodeGraph` = the frozen matrix bits.
   - Readings:
     - A `reading_thm_main`: closed modulo `TransA` (`closure_A_reading_thm_main'`). **`StripA` is proved** by a three-state transducer (`stripA_proved`).
     - A `reading_intro_color_class` (n/3 ≤ α for 3-colourable graphs): **proved outright**. It has no frozen statement.
     - B `reading_main`: closed modulo `TransB`, `OutB`.
     - C: all three readings closed modulo `TransC`, `OutC`, including C's "distinguishing" iff and the c-colouring consequence (δ = 1/(c+1)).
     - The output-size conjuncts come from `output_length_le`, not from an assumption.
   - The NP-hardness readings of A and B ("every NP language reduces"; "a c-colouring solver puts NP in P") have no frozen statement. They need Cook–Levin, which Mathlib lacks; the paper cites it and scope document 106 does not mention NP-hardness. This is a judgment link and a minor undisclosed coverage gap; there is no statement mismatch.
   - Frozen statement attacked:
     - `frozen_delta_pos_needed`: for δ ≤ 0 there is no `RealGraphReduction δ` (the empty clause), so `0 < δ` is necessary.
     - `frozen_unsat_not_three_colorable`: for δ ≤ 1/3 the soundness output is never 3-colourable, so the frozen statement makes the reduction decide 3SAT and is not weak.
     - Encodings, `finiteAlphabets`, and the full-matrix output inside the time bound match scope document 106 and the paper's Theorem 1.1.
4. Axioms:
   - Every new declaration uses standard axioms only (propext, Classical.choice, Quot.sound).
   - The reading closures also carry the frozen `mainTheoremReal`'s `sorryAx`, which the replay replaces with OpenAI's proof.
   - No `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern` in the new files; `scan_escapes` found no hits.
   - **Compiled here and at OpenAI's pin** (`compile_closure.sh`, with and without `PIN=`).
5. `MANIFEST_LINES.txt`: replacement line for O-indepsets. It adds `Readings.indepsets`, `Closure.TM2Compose`, `Closure.TM2Transducer` and `Closure.IndepSets`, and was linted with `check_manifest.py` on a temporary copy (OK). Auditors may not dispatch, so the lock holder applies it.

## Measure
- Blocker O51 (general): the composition step is **proved**. What remains for any TM2 family is its concrete translators. Finite-state translators are now one definition plus a correctness lemma each (`StripA` took about 30 lines).
- O105: 0 → 6 reading theorems closed (1 outright, 5 modulo translators), 1 of 6 translators proved, frozen statement attacked (2 theorems). Status: **NOT DONE, on the named translators** `TransA`, `TransB`, `OutB`, `TransC`, `OutC`, and the replay with the closure (not yet run).

## Proposed record updates for the lock holder (an auditor does not edit these files)
- `EXTERNAL_BLOCKERS.md` line O51: status OPEN → "general step FIXED, run 2026-12-04T0028Z (`runs/2026-12-04T0028Z/tm2/Compose.lean` `TM2Compose.Poly'.compPoly`; `tm2/Transducer.lean` for finite-state translators). Remaining per family: the concrete encoding translators."
- `EXTERNAL_O.md` row O105: the text of item 3 above. O51: closable now with the same tools (its readers' translators are the remaining step).
- PROMPT working note: "**TM2 families: compose, don't assume.** A reader with another encoding is closed by `Poly'.compPoly` (translator ; frozen machine ; translator) from `runs/2026-12-04T0028Z/tm2/Compose.lean`. A translator that reads once with ≤ 1 output bit per input bit is `TM2Transducer.computable` + `ofWord` (`tm2/Transducer.lean`). Output-size conjuncts follow from `output_length_le`. Import them as `Closure.TM2Compose`, `Closure.TM2Transducer` in the manifest line."

## Next
- O105 translators. Each is a stream plus a binary counter, which is not finite-state. Build one general tool: "transducer plus an LSB-first binary counter whose value is emitted as a header" (prepend `nameBits`/`encNat`/Elias-gamma of a count). It would cover `TransA` (clause count; the literal count is ≤ 3, so finite), `TransB`, `TransC`, `OutB` (unary-length header = count of payload bits) and `OutC` (gamma of n+1 needs an increment).
- Design note for those translators: a count that must precede an unbounded block (the frozen clause header `nameBits(#literals)` before the literals) is not finite-state left to right. It is finite-state right to left, because the count (≤ 3) is known when the clause start is reached. So `TransA`'s per-clause part = reverse ; transducer ; reverse, where reverse is a two-stack TM2 machine (pop onto the output stack) and the pieces are joined by `compPoly`. Only the global clause count needs a genuine binary counter: one "prepend nameBits(number of marked symbols)" machine. With it, `TransA`, `TransB` and `TransC` all follow; `OutB`/`OutC` rewrite only the header of `graphBits`.
- O51 (superstring): close its readings with `compPoly` and the transducer tool.
- Apply `MANIFEST_LINES.txt` (lock holder) and replay O-indepsets.

## End
- Commits pushed to main with the skip marker. No LOCK taken; the holder (run 2026-12-03T2228Z) was alive throughout (heartbeats to 01:04Z+).
- Message to Alexander (L.2): none. This is a general tool and a partial closure, not a verified finding or a mismatch.
