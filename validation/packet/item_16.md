# Item 16

**Area:** Certified numbers of the findings

**Source (hand-written: the author's title of the finding or a fixed source line; no check reads it):** Capozziello, Cardone, Salzano, PRD 78, 063504 (2008), arXiv:0802.1583v2, App. A, Eq. (A2): lookback-distance z⁵ coefficient, 7/2 q₀⁴ should be 7/8 q₀⁴

## Claim generated from the Lean statement (machine-produced; this is what was proved)

**Status (generated):** the statement is proved in module `Checked.Records.Findings` of `Checked`; axioms, computed by Lean when this page was generated: `Classical.choice`, `Quot.sound`, `propext`. This status is decided by Lean and the registry `scripts/trust/headlines.txt`, never by prose: a headline is withdrawn only by removing it from `Checked` and the registry, which removes it from this page. **Fidelity record (generated; what has been machine-checked about what the statement means, not a proof that it matches its source), in two parts. (A) Re-derived by the kernel from the statement; holds whoever wrote the statement, its witnesses and its proofs; shows the statement is not vacuous and which hypotheses matter, not that it says what its source says:** non-vacuity: the Checked theorem `Checked.Trust.NV.F3_D4_LCDM` states the obligation `Checked.Trust.nvObligation` computes from the statement (data exist that meet its hypotheses); hypotheses: 2 numbered; 1 shown needed (a Checked example meets every other hypothesis and the conclusion fails), 1 shown redundant (the statement is proved without it, one at a time), 0 with no obligation (instance or proof used as data), 0 open (per hypothesis: `TRUST_MAP.md`, section "Hypothesis necessity"); no assumption outside the numbering (`TRUST_MAP.md`, shape); part A complete. **(B) Rests on who wrote a statement; CI checks the route of each item (commit order, briefs without the answer), not that its writer was independent of the authors, so each item is evidence of meaning only as far as that independence holds:** open fidelity objections on record (`scripts/trust/objections.txt`, where every objection to the meaning of a listed headline is entered when it is first written anywhere): none; statement literals: no blind second reading registered; 3 literals of the statement are grandfathered as never read twice (`scripts/trust/literal_baseline.txt`); program definitions the claim uses (listed under the claim): 3 pinned by a specification the program wrote (the kernel checks that the specification determines the definition, not that it says what the source means), 3 of them also determined by a blind reader's specification that they meet (on the domain printed with the definition), 3 with a blind second reading or formulation, 0 with neither (only the formula printed is checked). The statement is frozen (`scripts/trust/frozen.txt`): changing it needs a `LEDGER.md` entry naming it (`check_relock.py`), and a changed statement changes the claim on this page. CI regenerates this page on every push and fails if the committed copy differs, so it cannot lag the Lean sources.

**For every** `a : ℝ → ℝ`, `t₀ : ℝ`:

**assuming**

1. the scale factor `a` obeys the flat ΛCDM Friedmann expansion law with the present matter density parameter `Ω := 3 / 10` and the observation time `t₀` (spatially flat universe with dust and a cosmological constant; `Ω := 3 / 10` is the present matter density parameter; holds on a whole neighbourhood of `t₀`; present Hubble rate is positive so the universe is expanding)
2. `ContDiffAt ℝ 6 a t₀`

**then**

1. `RoundsTo (correctD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀) (cosmoCoeff 5 a t₀)) 0.2153 4`
2. `RoundsTo (printedD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀) (cosmoCoeff 5 a t₀)) 0.4555 4`
3. `RoundsTo (printedD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀) (cosmoCoeff 5 a t₀) - correctD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀) (cosmoCoeff 5 a t₀)) 0.24 2`
4. `RoundsTo (decel a t₀) (-0.55) 2`

Program definitions in this claim:

- `IsFlatLCDM Ω a t₀` — **PINNED** (pin theorem `flatLCDMSpec2_pins`): phrase (hand-written, linted): the scale factor `a` obeys the flat ΛCDM Friedmann expansion law with the present matter density parameter `Ω` and the observation time `t₀` (spatially flat universe with dust and a cosmological constant; `Ω` is the present matter density parameter; holds on a whole neighbourhood of `t₀`; present Hubble rate is positive so the universe is expanding); by definition, means (`0 < hubble a t₀`) and (`∀ᶠ (t : ℝ) in nhds t₀, 0 < a t ∧ DifferentiableAt ℝ a t ∧ hubble a t = hubble a t₀ * √(Ω * (1 + redshift a t₀ t) ^ 3 + 1 - Ω)`). Blind specification readings (part B: a reader who did not see the pinning specification wrote one from the source; `Checked/Trust/SpecAgreement*.lean`): reader C (from memory) DISAGREES: the definition does not meet the reader's specification (`Checked.Trust.SpecAgreement.not_meets_IsFlatLCDM_C`); the reader's specification `Checked.Trust.SecondReadingSpecC.FlatLCDMSpecC` determines it (`Checked.Trust.SpecAgreement.pins_IsFlatLCDM_C`) assuming `0 < deriv a t₀ / a t₀`; that the statement read with the reader's specification is still proved is not shown; reader D (from memory) DISAGREES: the definition does not meet the reader's specification (`Checked.Trust.SpecAgreement.not_meets_IsFlatLCDM_D`); no theorem that the reader's specification determines it; that the statement read with the reader's specification is still proved is not shown; reader G (sourced) AGREES: the definition meets the reader's specification (`Checked.Trust.SpecAgreement.meets_IsFlatLCDM_G`) and the reader's specification `Checked.Trust.SecondReadingSpecG.FlatLCDMSpecG` determines it (`Checked.Trust.SpecAgreement.pins_IsFlatLCDM_G`); reader H (sourced) DISAGREES: the definition does not meet the reader's specification (`Checked.Trust.SpecAgreement.not_meets_IsFlatLCDM_H`); the reader's specification `Checked.Trust.SecondReadingSpecH.FlatLCDMSpecH` determines it (`Checked.Trust.SpecAgreement.pins_IsFlatLCDM_H`) assuming `0 < a t₀`; `0 < deriv a t₀ / a t₀`; that the statement read with the reader's specification is still proved is not shown. Phrase lines proved in Lean (statements in PHRASE_LINES.md): «present Hubble rate is positive so the universe is expanding» only assuming the scale factor `a` obeys the flat ΛCDM Friedmann expansion law with the present matter density parameter `Ω` and the observation time `t₀` (spatially flat universe with dust and a cosmological constant; `Ω` is the present matter density parameter; holds on a whole neighbourhood of `t₀`; present Hubble rate is positive so the universe is expanding)
- `RoundsTo x d k` — MATH, not pinned; name and body agree with a blind second formulation (`Checked.Trust.Formulations.agree_RoundsTo`) (for `x : ℝ`, `d : ℝ`, `k : ℕ`): means `|x - d| ≤ 1 / (2 * 10 ^ k)`
- `correctD4 q j s l` — FORMULA, not pinned; name and body agree with a blind second formulation (`Checked.Trust.Formulations.agree_correctD4`) (for `q : ℝ`, `j : ℝ`, `s : ℝ`, `l : ℝ`): is defined as `1 + 2 * q + 3 * q ^ 2 + 5 / 2 * q ^ 3 + 7 / 8 * q ^ 4 - 5 / 3 * q * j - 7 / 8 * q ^ 2 * j - j + j ^ 2 / 12 - 1 / 8 * q * s - s / 6 - l / 120`
- `cosmoCoeff n a t` — **PINNED** (pin theorem `cosmoCoeffCore_pins`): phrase (hand-written, linted): the cosmographic coefficient with the derivative order of the coefficient `n`, the scale factor `a` and the time of evaluation `t` (`n`-th time derivative of the scale factor over the scale factor divided by the `n`-th power of the Hubble rate; orders 0 and 1 coefficients are one; The order 2 coefficient is minus the deceleration parameter usually written q; The order 3 coefficient is the jerk parameter usually written j; The order 4 coefficient is the snap parameter usually written s; The order 5 coefficient is the lerk parameter usually written l); by definition, `cosmoCoeff n a t` is `iteratedDeriv n a t / (a t * hubble a t ^ n)`. Blind specification readings (part B: a reader who did not see the pinning specification wrote one from the source; `Checked/Trust/SpecAgreement*.lean`): reader A (from memory) DISAGREES: the definition does not meet the reader's specification (`Checked.Trust.SpecAgreement.not_meets_cosmoCoeff_A`); the reader's specification `Checked.Trust.SecondReadingSpecA.CoeffSpecA` determines it (`Checked.Trust.SpecAgreement.pins_cosmoCoeff_A`) assuming `3 ≤ n`; `0 < a t`; `deriv a t ≠ 0`; `ContDiffAt ℝ (↑n) a t`; this statement read with the reader's specification is still proved: with the definition replaced by anything that meets the specification, the statement holds (`Checked.Trust.Reading.Records.F3_D4_LCDM.cosmoCoeff_A`, whose statement is the obligation `Checked.Trust.readingObligation` computes from this statement; some predicate meets the specification, `Checked.Trust.Reading.Nonempty.SecondReadingSpecA.CoeffSpecA`); that the two readings say equally much is not checked; reader B (from memory) AGREES: the definition meets the reader's specification (`Checked.Trust.SpecAgreement.meets_cosmoCoeff_B`) and the reader's specification `Checked.Trust.SecondReadingSpecB.CoeffSpecB` determines it (`Checked.Trust.SpecAgreement.pins_cosmoCoeff_B`) assuming `3 ≤ n`; `a t ≠ 0`; `ContDiffAt ℝ (↑n) a t`; `deriv a t ≠ 0`. Phrase lines proved in Lean (statements in PHRASE_LINES.md): «orders 0 and 1 coefficients are one» only assuming `a t ≠ 0`; `deriv a t ≠ 0`, «The order 2 coefficient is minus the deceleration parameter usually written q» only assuming `a t ≠ 0`
- `decel a t` — **PINNED** (pin theorem `decelSpec_pins`): phrase (hand-written, linted): the deceleration parameter with the scale factor `a` and the cosmic time of evaluation `t` (minus acceleration times scale factor over velocity squared; minus the second time derivative times the scale factor divided by the squared first time derivative; negative value means accelerating expansion); by definition, `decel a t` is `-(deriv (deriv a) t * a t) / deriv a t ^ 2`. Blind specification readings (part B: a reader who did not see the pinning specification wrote one from the source; `Checked/Trust/SpecAgreement*.lean`): reader A (from memory) AGREES: the definition meets the reader's specification (`Checked.Trust.SpecAgreement.meets_decel_A`) and the reader's specification `Checked.Trust.SecondReadingSpecA.DecelSpecA` determines it (`Checked.Trust.SpecAgreement.pins_decel_A`) assuming `0 < a t`; `DifferentiableAt ℝ a t`; `DifferentiableAt ℝ (deriv a) t`; `deriv a t ≠ 0`; reader B (from memory) AGREES: the definition meets the reader's specification (`Checked.Trust.SpecAgreement.meets_decel_B`) and the reader's specification `Checked.Trust.SecondReadingSpecB.DecelSpecB` determines it (`Checked.Trust.SpecAgreement.pins_decel_B`) assuming `a t ≠ 0`; `ContDiffAt ℝ 2 a t`; `deriv a t ≠ 0`. Phrase lines proved in Lean (statements in PHRASE_LINES.md): «negative value means accelerating expansion» only assuming `0 < a t`; `0 < deriv a t`
- `printedD4 q j s l` — PRINTED, not pinned; an independent blind second reading of the source agrees with this transcription (`Checked.Trust.Transcriptions.agree_printedD4`); its name is not checked (for `q : ℝ`, `j : ℝ`, `s : ℝ`, `l : ℝ`): is defined as `1 + 2 * q + 3 * q ^ 2 + 5 / 2 * q ^ 3 + 7 / 2 * q ^ 4 - 5 / 3 * q * j - 7 / 8 * q ^ 2 * j - j + j ^ 2 / 12 - 1 / 8 * q * s - s / 6 - l / 120`

## Author's paraphrase (hand-written; checked only by prose rules)

In every flat ΛCDM model with `Ω_m = 0.3` (q₀ = −0.55): the correct lookback `D⁴` is
`0.4555`, the printed one `0.2153`, the excess `printed − correct` is `0.24`, and `q₀ = −0.55`.

## Formal statement (Lean 4)

```lean
theorem F3_D4_LCDM (a : ℝ → ℝ) (t₀ : ℝ) (hL : IsFlatLCDM (3 / 10) a t₀)
    (hs : ContDiffAt ℝ 6 a t₀) :
    RoundsTo (CCS.correctD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀)
      (cosmoCoeff 5 a t₀)) 0.2153 4 ∧
    RoundsTo (CCS.printedD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀)
      (cosmoCoeff 5 a t₀)) 0.4555 4 ∧
    RoundsTo (CCS.printedD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀)
      (cosmoCoeff 5 a t₀) - CCS.correctD4 (decel a t₀) (cosmoCoeff 3 a t₀) (cosmoCoeff 4 a t₀)
      (cosmoCoeff 5 a t₀)) 0.24 2 ∧
    RoundsTo (decel a t₀) (-0.55) 2 := …
```

## Definitions it uses

See GLOSSARY.md: `Cosmography.Aviles.IsFlatLCDM`, `Cosmography.Aviles.cosmoCoeff`, `Cosmography.decel`, `Cosmography.CCS.printedD4`, `Cosmography.CCS.correctD4`, `Cosmography.hubble`, `Cosmography.redshift`, `Records.RoundsTo`

## What the system checked mechanically

- Proof checked by the Lean kernel in CI (Lean 4 + Mathlib), standard axioms only.
- Definitions pinned by a machine-checked specification: IsFlatLCDM, cosmoCoeff, decel.
- Printed formulas used (transcriptions; ² = machine-checked agreement with a blind second reading): printedD4².
- Non-vacuity (all hypotheses satisfiable at once, machine-checked witness): `F3_D4_LCDM`.
- Parameters the statement fixes to numbers (generated from the statement; the claim is proved for these values only): IsFlatLCDM: Ω = 3/10; RoundsTo: d = 0.2153, k = 4, d = 0.4555, d = 0.24, k = 2, d = -0.55; cosmoCoeff: n = 3, n = 4, n = 5.
- Source file: `Checked/Records/Findings.lean` (do not open it before submitting your answers).

## Your answers: use ANSWER_FORM.md, item 16
