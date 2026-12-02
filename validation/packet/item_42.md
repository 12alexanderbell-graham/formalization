# Item 42

**Area:** Quantum chemistry

**Source (hand-written: the author's title of the finding or a fixed source line; no check reads it):** see the claim

## Claim generated from the Lean statement (machine-produced; this is what was proved)

**Status (generated):** **The source's own form, as a blind reader wrote it from the source without seeing this statement (each body occurs in the statement below, `check_literals.py`):** `Checked.Trust.SecondReading.h2pWindow` := `Set.Icc (-0.6026342144950) (-0.6026342144949)`; `Checked.Trust.SecondReading.h2pRadialRange` := `Set.Ici 1`; `Checked.Trust.SecondReading.h2pRadialRangeU` := `Set.Ici 1`; `Checked.Trust.SecondReading.h2pRadialOpen` := `Set.Ioi 1`; `Checked.Trust.SecondReading.h2pRadialFlux` := `fun L' x => (x ^ 2 - 1) * L' x`; `Checked.Trust.SecondReading.h2pRadialRhs` := `fun E A L ξ => -((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)`; `Checked.Trust.SecondReading.h2pDecay` := `fun L => Filter.Tendsto L Filter.atTop (nhds 0)`; `Checked.Trust.SecondReading.h2pNormWeight` := `fun L ξ => L ξ ^ 2 * ξ ^ 2`; `Checked.Trust.SecondReading.h2pAngularRange` := `Set.Icc (-1) 1`; `Checked.Trust.SecondReading.h2pAngularRangeU` := `Set.Icc (-1) 1`; `Checked.Trust.SecondReading.h2pAngularOpen` := `Set.Ioo (-1) 1`; `Checked.Trust.SecondReading.h2pAngularFlux` := `fun M' x => (1 - x ^ 2) * M' x`; `Checked.Trust.SecondReading.h2pAngularRhs` := `fun E A M η => (2 * (E - 1 / 2) * η ^ 2 + A) * M η`. the statement is proved in module `Checked.Quantum.H2Plus` of `Checked`; axioms, computed by Lean when this page was generated: `Classical.choice`, `Quot.sound`, `propext`. This status is decided by Lean and the registry `scripts/trust/headlines.txt`, never by prose: a headline is withdrawn only by removing it from `Checked` and the registry, which removes it from this page. **Fidelity record (generated; what has been machine-checked about what the statement means, not a proof that it matches its source), in two parts. (A) Re-derived by the kernel from the statement; holds whoever wrote the statement, its witnesses and its proofs; shows the statement is not vacuous and which hypotheses matter, not that it says what its source says:** non-vacuity: nothing to witness (the statement has no hypothesis to meet); hypotheses: none numbered; no assumption outside the numbering (`TRUST_MAP.md`, shape); part A complete. **(B) Rests on who wrote a statement; CI checks the route of each item (commit order, briefs without the answer), not that its writer was independent of the authors, so each item is evidence of meaning only as far as that independence holds:** open fidelity objections on record (`scripts/trust/objections.txt`, where every objection to the meaning of a listed headline is entered when it is first written anywhere): none; statement literals: 13 definitions written by a blind second reader of the source are registered for this statement in `scripts/trust/literal_readings.txt` and occur in it (`check_literals.py`) (printed at the head of this line); no literal of the statement is grandfathered as unread (`check_literals.py` requires every other literal to be read twice or certified by the proof); program definitions the claim uses: none. The statement is frozen (`scripts/trust/frozen.txt`): changing it needs a `LEDGER.md` entry naming it (`check_relock.py`), and a changed statement changes the claim on this page. CI regenerates this page on every push and fails if the committed copy differs, so it cannot lag the Lean sources.

**It holds that**

- there is `E : ℝ` such that (`E ∈ Set.Icc (-0.6026342144950) (-0.6026342144949)`) and (there is `A : ℝ` such that there is `L : ℝ → ℝ` such that there is `L' : ℝ → ℝ` such that there is `M : ℝ → ℝ` such that there is `M' : ℝ → ℝ` such that (`ContinuousOn L (Set.Ici 1)`) and (for every `ξ : ℝ`, if `ξ ∈ Set.Ioi 1`, then `HasDerivAt L (L' ξ) ξ`) and (for every `ξ : ℝ`, if `ξ ∈ Set.Ioi 1`, then `HasDerivAt (fun x => (x ^ 2 - 1) * L' x) (-((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)) ξ`) and (for every `ξ : ℝ`, if `ξ ∈ Set.Ici 1`, then `0 < L ξ`) and (`Filter.Tendsto L Filter.atTop (nhds 0)`) and (`MeasureTheory.IntegrableOn (fun ξ => L ξ ^ 2 * ξ ^ 2) (Set.Ici 1) MeasureTheory.volume`) and (`ContinuousOn M (Set.Icc (-1) 1)`) and (for every `η : ℝ`, if `η ∈ Set.Ioo (-1) 1`, then `HasDerivAt M (M' η) η`) and (for every `η : ℝ`, if `η ∈ Set.Ioo (-1) 1`, then `HasDerivAt (fun x => (1 - x ^ 2) * M' x) ((2 * (E - 1 / 2) * η ^ 2 + A) * M η) η`) and (for every `η : ℝ`, if `η ∈ Set.Icc (-1) 1`, then `0 < M η`))

## Author's paraphrase (hand-written; checked only by prose rules)

The hydrogen molecular ion: there is an energy `E` in the window, and there are `A`, a positive continuous
radial solution `L` on `Ici 1` which tends to zero at infinity, with `L ξ ^ 2 * ξ ^ 2` integrable, and a positive
continuous angular solution `M` on `Icc (-1) 1`.

## Formal statement (Lean 4)

```lean
theorem h2plus_energy :
    ∃ E ∈ Icc (-0.6026342144950 : ℝ) (-0.6026342144949), ∃ A : ℝ, ∃ L L' M M' : ℝ → ℝ,
      ContinuousOn L (Ici 1) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt L (L' ξ) ξ) ∧
      (∀ ξ ∈ Ioi (1 : ℝ), HasDerivAt (fun x => (x ^ 2 - 1) * L' x)
        (-((4 * ξ + 2 * (E - 1 / 2) * ξ ^ 2 + A) * L ξ)) ξ) ∧
      (∀ ξ ∈ Ici (1 : ℝ), 0 < L ξ) ∧
      Tendsto L atTop (𝓝 0) ∧
      MeasureTheory.IntegrableOn (fun ξ => L ξ ^ 2 * ξ ^ 2) (Ici 1) ∧
      ContinuousOn M (Icc (-1) 1) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt M (M' η) η) ∧
      (∀ η ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x => (1 - x ^ 2) * M' x)
        ((2 * (E - 1 / 2) * η ^ 2 + A) * M η) η) ∧
      (∀ η ∈ Icc (-1 : ℝ) 1, 0 < M η) := …
```

## Definitions it uses

See GLOSSARY.md: `Quantum.AngularAssembly.M`, `Quantum.AngularAssembly.ab`, `Quantum.RadialFlow.E`

## What the system checked mechanically

- Proof checked by the Lean kernel in CI (Lean 4 + Mathlib), standard axioms only.
- Definitions pinned by a machine-checked specification: —.
- Printed formulas used (transcriptions; ² = machine-checked agreement with a blind second reading): —.
- Non-vacuity (all hypotheses satisfiable at once, machine-checked witness): unconditional.
- Parameters the statement fixes to numbers (generated from the statement; the claim is proved for these values only): —.
- Source file: `Checked/Quantum/H2Plus.lean` (do not open it before submitting your answers).

## Your answers: use ANSWER_FORM.md, item 42
