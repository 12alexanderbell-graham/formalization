# Referee brief: reader G's reading of Theorem C (paper 3), from the source alone (run 2026-12-11T2228Z)

Committed before the referee runs. You judge one Lean reading against the paper's text. Read only:
- the source excerpt `runs/2026-12-11T0028Z/A/lat3/sources/excerpt.pdf` (authoritative; Read tool with `pages`;
  excerpt page 5-17 = paper pages 12-24, Preliminaries; pages 19-20 = paper pages 53-54, Theorems B and C;
  `excerpt.txt` beside it only to search: it garbles formulas);
- the reading `runs/2026-12-11T2228Z/A/lat3/readerG/reading.lean`.
Nothing else in this repository, no web.

Question: does `reading_thm_C` say what the paper's Theorem C says, under the paper's own conventions? For each object
(constant C and its quantifier, every numeric hypothesis, the LWE instance and its law, truncation, the SIVP solution and
the conditional independence, what the algorithm is given and must output, "classical polynomial-time" and the
measure of time and input size, the failure probability and the space it is over), say MATCHES or DIFFERS. For each
difference: which side is stronger, and classify it as Translation (the reader departed from the text),
Underspecified (the text allows both), or Source (the text itself is defective). Quote page and line of the PDF for
every convention you use. Look hardest at: the input encoding and the bit length time is measured in (paper's
convention on bit lengths); whether the machine model is a fixed finite object; whether any hypothesis is
unsatisfiable or any definition junk (sInf of an empty set, measures of non-measurable sets); whether the failure
probability is over the right joint law.

Write `runs/2026-12-11T2228Z/A/lat3/readerG/REFEREE.md`: first line `Verdict: weight-bearing` or `Verdict: defective
(<one line>)`, then the table and the reasons, short. Do not edit the reading.

Also answer, with the page and line you rely on: does the paper's Theorem C, under its conventions, give the algorithm the
number `d` of binary digits to which the `b_i` were truncated (or the `b_i` as `d`-digit strings), or only the `b_i`
as numbers? If the text allows both, say which reading makes the claim stronger.
