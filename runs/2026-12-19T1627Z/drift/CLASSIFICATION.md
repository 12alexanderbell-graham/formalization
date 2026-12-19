# Pin drift: classification of direct differences (run 2026-12-19T1627Z)

Reports of the first sweep of EVERY Readings module since 2026-12-03: `drift.yml` run 50511833801 (all OpenAI lines,
12 shards, against the pin of revision 3344da5, Mathlib d13f23b) and run 50512752957 (the 34 Readings modules of the
lines at d8a83e95f and 231fff3, each measured against its own line's revision: the workflow change of this run).
Files in `ci/` (237 reports; `ci/FAILED_*.txt` lists the readings that do not build under this repository's Mathlib).
Same rules as `runs/2026-12-02T0028Z/drift/CLASSIFICATION.md`; read mechanically by `scripts/external/drift_audit.py`.

Method for the names below: `#print` of each name under this repository's Mathlib and at OpenAI's pin
(`/home/claude/ext/pin`, `pin_env.sh`), proofs hidden (`pp.proofs false`), outputs diffed.

| family (report) | definition | classification | reason |
|---|---|---|---|
| (several) | `Fin.instLinearOrder`, `IsDedekindDomain.HeightOneSpectrum.adicCompletion.instValuedWithZeroMultiplicativeInt`, `MeasureTheory.Lp.instNormedAddCommGroup`, `MeasureTheory.Measure.prod`, `Pi.instLocallyFiniteOrder` | kept | `#print` identical at both pins with proofs hidden: the fingerprint difference is inside proof terms |
| (several) | `List.instDecidableEqNil`, `instDecidableEqChar`, `instDecidableEqOfIff`, `instDecidableIff` | kept | decidability instances (subsingletons); the pin's are `match`/`if` forms of the same decision |
| (several) | `Rat.instFloorRing`, `NumberField.instCommRingAdeleRing` | kept | `#print` differs only in the index of an auxiliary proof (`_proof_1` vs `_proof_2`) or of auxiliary definitions (`_aux_30` vs `_aux_32`, same fields) |
| (several) | `PadicInt`, `PadicInt.instNormedCommRing`, `instCommRingPadicInt` | kept | ℤ_[p] is `↥(PadicInt.subring p)` here with carrier `{x : ℚ_[p] \| ‖x‖ ≤ 1}` (`Mathlib/NumberTheory/Padics/PadicIntegers.lean:62-72`) and the subtype `{x // ‖x‖ ≤ 1}` at the pin: the same set, norm and metric; the ring structure is the subring's here and `PadicInt.instCommRing` at the pin (`instCommRingPadicInt` is missing there, so instance search at the pin finds the pin's instance: same operations, restricted from ℚ_[p]) |
| (several) | `instSMulZeroClass` | kept | the same action; the pin asks `GroupWithZero β`, this repository's Mathlib generalized it to `MonoidWithZero β` |
| (several) | `IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation` | kept (presumed) | here `comap (adicCompletion.equiv K v) (WithVal.valuation (valuation K v)).extension`, at the pin `comap (adicCompletion.equiv K v) Valued.v`: both the extension of the v-adic valuation to the completion, but through different definitions; not shown equal mechanically |
| O159 diluted (`ci/FAILED_*.txt`) | `runs/2026-12-09T1628Z/O/diluted/A/reading.lean`, `runs/2026-12-09T1628Z/O/diluted/C/reading.lean` | pin-native | do not build under this repository's Mathlib (A: `Application type mismatch` at line 78; C: `Unknown identifier poissonPMFReal`, a name of the pin's Mathlib) and were compiled at OpenAI's pin by run 2026-12-09T1628Z (cold build at the pin, its README line 7): the readers' text was only ever elaborated with the pin's definitions, so there is nothing to drift |
| O167 lang (`ci/FAILED_*.txt`) | `runs/2026-12-16T2027Z/O/lang/closure/Pinned.lean` | pin-native | imports OpenAI's `OAI.NumberTheory.Vojta.Statements` (exists only at the pin) and states each reader's claim as `type_of%` of the reader's own statement applied to the library's two definitions; the readers' own files `Readings.LangA/B/C` are measured separately |
