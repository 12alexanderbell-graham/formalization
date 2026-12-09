# `#fun_keys` over the committed target-O readings (run 2026-12-09T0228Z)

Files: every `runs/*/O/*/closure/Readings*.lean` (not `_superseded`) that mentions `Sym2`, `Nodup`, `toFinset`, `dedup`,
`eraseDups`, `.card` or `ncard`: 73 files (`files.txt`), compiled with this repository's Mathlib (Lean 4.35.0) by
`scan_all.sh` (resumed by `scan_rest.sh` after the session was interrupted at file 56), then `#fun_keys` on every
namespace each file opens.

- 72 compiled; 4,288 declarations scanned. 1 did not compile here: `runs/2026-12-02T1628Z/O/ksat/closure/Readings_pin.lean`.
  It is the pin variant, with a shim that this Mathlib already declares (`MeasureTheory.Measure.uniformOfFinset`). The
  same family's readings are scanned through its non-pin `Readings.lean` (file 66).
- Hits, after dropping `Finset.card`/`Set.ncard` of sets of functions (coin-sequence counts in three probability
  families, all intended; the gate no longer checks cards). Every hit is a known, already-proved reader defect:
  | declaration | family | proof of the defect |
  |---|---|---|
  | `ReaderA.SGraph.simple` | O155 | `runs/2026-12-04T1428Z/O/ugames/Sym2Defect.lean` `readerA_double_edge` |
  | `ReaderA.UGInst.IsSimple` | O155 | same shape as B's (the term is identical) |
  | `ReaderB.UGInstance.SimpleBipartite` | O155 | `runs/2026-12-09T0228Z/O/ugcAudit/UGSimple.lean` `readerB_double` |
  | `ReaderC.VGraph.WF` | O155 | `Sym2Defect.readerC_double_edge` |
  | `ReaderC.IsPlanar` | O134 | `runs/2026-12-03T0428Z/O/planarl1/closure/ClosureCommon.lean` `readerC_planar_edgeless` |
- No new defect of this class in the committed readings. A clean control: `ReaderC.UGInst.SimpleBip` (ordered keys after
  orienting by the side function, the faithful form) is not flagged.

OpenAI's own frozen statements: `lean/ComparatorChallenges/` of github.com/openai/math at HEAD 231fff3 (854 files,
sparse clone; not the pin 3344da5 the verdicts used) has no text match for the `sym2warn` patterns (`map Sym2.mk`,
`Sym2.mk (a, b)`); six files mention `Sym2`. The semantic scan was not run on them (each needs its own elaboration).
