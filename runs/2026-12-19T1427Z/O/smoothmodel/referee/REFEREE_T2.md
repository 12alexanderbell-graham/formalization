# O128: referee on reader C's model class (non-Hausdorff manifolds)

Run 2026-12-19T1427Z. Referee: a fresh Sonnet subagent, no tools used (0 tool calls), shown only the paper's
introduction paragraph defining a smooth positive-volume model, the statement of Theorem 1.1, and the three readers'
model classes in words (A and B ask `T2Space M`; C does not). Asked: faithful, reader defect, or genuine ambiguity.

Verdict, verbatim first line: "VERDICT: A/B faithful, C defect".

Reasons given, condensed: "manifold" in standard usage is Hausdorff (and second countable); Mathlib's `ChartedSpace`
+ `IsManifold` leave T2 out only because Mathlib factors the axioms apart; C's no-model clause quantifies over a
strictly larger class and so claims more than the paper, which does not prove it; the text lists its deliberate
relaxations (smooth boundary, no orientation) and does not list non-Hausdorff spaces; not a genuine ambiguity.
Recommendation: C adds `T2Space M` (second countability is automatic for compact charted spaces over R^n).

Outcome: reader C's original clause is a reader translation defect (XL: Translation). The corrected reading
(`ReaderCT2.reading_thm_1_1`: C's text with `T2Space M` added, nothing else changed) is closed outright in
`../ModelBridgeCT2.lean` (`closure_CT2_reading_thm_1_1`, standard axioms at the pin). Not proved in Lean: whether
C's wider clause is true (OpenAI's proof metrizes `M`, which needs Hausdorff) or false.
