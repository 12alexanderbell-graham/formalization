# Blind reading brief: target O, family 156 (O36), Borsuk counterexamples in every dimension d ≥ 9 (OpenAI release, "A nine-dimensional counterexample to Borsuk's covering assertion")

Committed before any reader runs (run 2026-12-16T2227Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
Why this reading exists: O36's replay and its eight readings of Theorem 1.1 are closed on CI; the one remaining
reason the row is NOT DONE is the paper's Corollary cor:higher-dimensions, which the introduction announces, no
comparator challenge states, and scope document 156 does not mention (adjudication
`runs/2026-12-16T0627Z/audit/rows/O36.md`). This brief reads that corollary so it can be derived in Lean from the
frozen nine-dimensional theorem, or shown open.

You have NOT seen, and must not look for, any Lean formalization of this paper (not in this repository, not in
OpenAI's release, not in `/home/claude/ext/oai`, not earlier readings of this family). Read only this brief and
`sources/excerpts.tex` in this folder (verbatim TeX of the introduction, which states Theorem 1.1, and the corollary
with the sentences before it; its first line names the files, sha256 prefixes and line ranges). No other file of this
repository; Mathlib's source at `/home/claude/pin/.lake/packages/mathlib` for names (Grep tool); no web.

**The claim to state:** Corollary cor:higher-dimensions, *"For every integer d ≥ 9, there is a compact subset of ℝ^d
of diameter √2 that cannot be covered by d+1 subsets of strictly smaller diameter."* State it as literally as you can,
from the source alone. You decide (and say why): how ℝ^d is modelled with its Euclidean metric, what "covered by d+1
subsets" means (subsets of the set or of ℝ^d; exactly d+1 or at most; may a piece be empty), what "diameter" means
for the set and for the pieces, and how junk values are avoided (Mathlib's `Metric.diam` is 0 for unbounded sets).
Do not restate Theorem 1.1; it is read and settled.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T2227Z/O/borsukhigh/<your letter>/reading.lean`,
inside `namespace ReaderH<your letter>` (`ReaderHA`, `ReaderHB`, `ReaderHC`), with every definition the claim needs
written by you, and the claim as `theorem reading_higher : … := sorry`, as literally as possible. Say in a comment
what each definition returns in degenerate cases (empty set, empty pieces, unbounded pieces) and whether the source's
claim includes or excludes them.

In a comment block below the code: every ambiguity and your choice. Check names and arities in Mathlib's source with
the Grep tool, not Bash grep.

Check the file compiles (it waits for a free slot; at most two elaborations run at once):
`PIN=/home/claude/pin bash /home/claude/formalization/scripts/external/writer_check.sh check /home/claude/scratch_bh <absolute path of your file>`
(`sorry` only in the claim theorem; "exit 0" at the end means it compiled). Reply with the file path, the theorem's
statement in one line, and one line per definition choice that could change the claim.
