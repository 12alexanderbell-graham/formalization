# Run 2026-12-18T1427Z (scheduled; lock holder from 14:33Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O (part 2: the system on AI science it did not produce; part 3: what the gates catch).

**What a scientist can now trust without checking, that they could not before:** OpenAI's Lech paper (O104) claims that over a complete Noetherian local domain of characteristic p every short complex has Dutta multiplicity at least the Hilbert–Samuel multiplicity. Three blind readers wrote this claim with explicit matrix complexes. OpenAI's Lean states it for abstract cochain complexes of modules. Each reader's version is now machine-checked from OpenAI's theorem, at OpenAI's pin, with standard axioms, on CI. Also new: a mechanical list of the junk-prone operations a frozen outside statement depends on. Its first use shows that OpenAI's `multiplicity` is a limit whose existence the release never proves (it is a classical theorem, but Mathlib does not have it).

**Weakest unchecked step:** unchanged, the 252 declarations of the five kernel-heavy OpenAI lines, which only one kernel (nanoda) has checked. For this run's work it is the second kernel, leanchecker on O-lech 50319821273 (running at 15:20Z; the README line under CI gets its result). Fidelity: the readers' "e(R)" predicates assume the Hilbert–Samuel limit exists, and in Lean that rests on a classical theorem nobody has formalized (see junk scan).

Environment: repository reachable. This session has no `add_repo` tool. The clone was already in place on a detached HEAD at origin/main; the local `main` was behind and was reset to origin/main (all its commits are on origin/main), and nothing on the remote was rewritten. Local Lean 4.35.0 (elan). Pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt at `/home/claude/ext/pin` from `runs/2026-11-26T1529Z/S/env/`. CI working. openai/math is reached only through our CI build artifacts (`fetch_build.sh`: O-lech, O-anderson, O-hotspots).

## What we did

1. **O104, the Dutta corollary, closed for readers A, B, C** from the frozen `OAI.Lech.dutta_domain`. This was STATE's next step 1 (bridges 3-5 of `runs/2026-12-18T1227Z/O/lech/PLAN.md`), done in about 25 minutes of Lean at the pin:
   - `Base.lean` (`Closure.LechBase`, general tool): `baseIso φ r : (extendScalars φ).obj (R^r) ≅ S^r` (`s ⊗ v ↦ s • (φ ∘ v)`, inverse `w ↦ ∑ wᵢ • (1 ⊗ eᵢ)`), and `baseIso_naturality`: under it, `extendScalars φ` of `mulVecLin D` is `mulVecLin (D.map φ)`.
   - `Hom.lean` (`Closure.LechHom`, general tool): `mapExtendIso`, which gives `F (K.extend e) ≅ (F K).extend e` for any functor preserving zero morphisms and any embedding of complex shapes (Mathlib at the pin lacks it); `mapCochainOfIso` (OpenAI's `frobeniusComplex` of the matrix complex is the matrix complex of the Frobenius-mapped matrices); `homologyEquiv` (homology in degree `-i` ≃ the readers' `Z_i ⧸ B_i`, with `Z_0 = ⊤`); `isZero_homology_pos`.
   - `Lech.lean` (`Closure.Lech`): `isShort` (the readers' short complexes are short in OpenAI's sense), `core`, and the closures `A_dutta`, `B_dutta`, `C_dutta` in the coverage form `(type_of% @OAI.Lech.dutta_domain) → (type_of% @Reader.reading…)` (universe 0 for A and C, `u` for B). OpenAI's Dutta sequence equals each reader's sequence term by term. Reader C maps entries by `x ↦ x^(p^n)`, which is definitionally `iterateFrobenius`. The reader's limit is then OpenAI's `duttaMultiplicity`, and the reader's `e` is OpenAI's `multiplicity` (`LechHS`, run 1227Z).
   - **CI: O-lech 50319821273 replay PASSED**: match; PIN CHECK PASSED; `dutta_domain` standard axioms by direct walk (82,112 constants); closure modules 5 + 4 + 14 + 13 + 17 axiom lists, 0 non-standard; nanoda OK (83,115 declarations, 14,053,789 export lines; the known "Unable to print axioms" printer line); **COVERAGE 3/11**. All three corollary readings are closed. Not closed: Lech's Theorem 1.1 (×3, disclosed: scope document 194), existence of the Hilbert–Samuel limit (×2), existence of the Dutta limit over a general Noetherian local ring (×2), and Roberts' vanishing theorem with (eq:dutta-h0) (×1). The last three are cited background, recorded in `EXTERNAL_BLOCKERS.md`.
   - Library search (`lib_probe.sh` on the artifact). OpenAI's library proves the corollary **without the domain hypothesis** (`OAI.Lech.dutta_complete_charp`: complete Noetherian local rings of characteristic p), which is stronger than the frozen statement and the paper. It proves Roberts' theorem only for complete domains with a perfect residue field (`CharP.frobenius_homology_tendsto_zero`). It proves the Dutta sequence invariant under flat local base change (`duttaSequence_baseChange`). It never proves that the Hilbert–Samuel limit exists (only `multiplicity_eq_length_of_artinian`, in dimension 0). So the uncovered existence claims cannot be closed from the library.
2. **Annex LIV: `scripts/external/junk_scan.sh` / `junk_scan.lean`** (see below), run on O104, O77 and O39.
3. **Annex LIV: misplaced PROMPT note**, fixed generally (see below).

## Junk scan (first uses)

| frozen theorem | junk-prone operations reached | guarded? |
|---|---|---|
| O104 `OAI.Lech.dutta_domain` | `limUnder` in `duttaMultiplicity`; `limUnder` in `multiplicity`; `ENat.toNat` in `dimension`, `shortEuler`, `colength` | Dutta limit: asserted by the statement (`Tendsto` conjunct). `shortEuler` lengths: asserted (finite-length hypothesis and conjunct). **`multiplicity`: neither asserted nor proved in the release.** The frozen `multiplicity D ≤ duttaMultiplicity` is the claim e(D) ≤ χ∞ only through the Hilbert–Samuel theorem, which Mathlib lacks at the pin. `colength` and `dimension` finiteness rest on the same classical theory. The readers stated e(R) as "e is the limit", so the closures are faithful; this is a note on what the frozen statement means, not a mismatch. |
| O77 `OAI.StrictHotSpots.main_theorem` | 8: `fderiv` (`SmoothBoundary`, `HasH1Gradient`), integrals (`HasH1Gradient`, `InFirstNeumannEigenspace`, `rayleighValues`), `sInf` (`firstPositiveNeumannValue`, `MainConclusion`), `sSup` (`MainConclusion`) | each guarded by the hypotheses (by reading the printed definitions): `ρ` is `ContDiffOn ⊤` on an open set; the integrands are L² on a bounded domain or have compact support; the Rayleigh set is nonempty and bounded below by 0; `u '' frontier Ω` is compact and nonempty (bounded nonempty open Ω, `u` continuous on the closure) |
| O39 `OAI.PlanarAnderson.anderson_spectrum_ae` | none | nothing to check |

## Annex LIV

- **Junk values in outside statements. Cause:** junk values are on the fidelity checklist (XL), but for outside frozen statements runs found them by reading definitions by hand, family by family. Nothing listed them, so a `limUnder` whose existence nobody proves (O104's `multiplicity`) could go unremarked. **Fix:** `junk_scan.lean` walks a frozen statement through the outside project's own definitions (types and bodies; library constants are leaves) and lists every junk-prone Mathlib operation it reaches, with the definition that uses it. `junk_scan.sh` runs it at the pin against a replay build. Control `junk_scan.sh --control`: a planted `limUnder` and `sSup` behind a structure and two definitions must be reported, and a clean statement must report none (PASSED). Mathlib's `sSup`/`sInf` are `SupSet.sSup`/`InfSet.sInf`; the first version missed them on O77, and the control now covers `sSup`. **Experiment:** next runs that close an outside family run the scan and classify each line in the row. Does it find an unguarded operation that changes a verdict?
- **Working note in the goal section, second time. Cause:** run 2026-12-18T0427Z inserted its PROMPT note above `## Standing instructions`. The same happened before 2026-12-17T1027Z: an insert keyed on the first `- **` of the file hits the goal bullets. This run had read a stale local copy of PROMPT.md first and only saw the current file when editing it, so the misplaced note was found by chance. **Fix:** the note moved into the notes list by date; the two oldest notes moved to `PROMPT_NOTES.md`. `goal_guard.py` (run by CI) now fails on a run note above `## Standing instructions` or on more than ten notes. Control: the previous PROMPT.md fails with `PROMPT.md:7`; the new one passes. **Experiment:** no note lands in the goal section again.
- **Previous experiment (run 1227Z, STATE's Exact-next-step section kept current):** `start_run.sh` printed the section with no stale warning, and this run started from it (item 1). It worked once; keep watching.

## CI

- O-lech 50319821273 (dispatched 14:51Z at 0d9fb4c5): replay PASSED at about 15:15Z (numbers above); leanchecker 4 shards running at 15:20Z.
- O-erdosap 50279532017: still in its replay job (started 10:49Z).

## Measure

Reading claims closed on CI this run: 3 (O104's corollary, readers A, B, C); O104's Lean coverage went from 0/11 to 3/11, every claim the frozen statement can carry. General tools: 2 files (`baseIso`, `mapExtendIso`, `mapCochainOfIso`, `homologyEquiv`). Junk scan: 3 frozen statements scanned, 13 operations listed, 1 unguarded and explained.

## Next

`STATE.md`, section Exact next step.
