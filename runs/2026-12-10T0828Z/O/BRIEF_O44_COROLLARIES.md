# Blind reading brief: target O, O44 "A proof of Seymour's second neighborhood conjecture" (OpenAI release; scope document 173): the two corollaries

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone. Why now: the family's first
readings (run 2026-11-27T1428Z) covered only the introduction's Theorem 1.1, because that brief's excerpt stopped one
line before the directed-triangle sentence (our brief defect). The paper states two corollaries; this brief asks for
them.

You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no
others: this brief; `seymour/sources/intro.tex` (sha256 prefix cf224969e7979389); `seymour/sources/weighted.tex`
(eaf62c4449fa9b9a); `seymour/sources/cycles.tex` (0bcb0633b545472d). All paths are under
/home/claude/formalization/runs/2026-12-10T0828Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/oai-math; no web. You may read Mathlib's
source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool. `\cite`, `\ref`,
`\label` are references. Macros: `\abs{x}` is |x|, `\R` the reals.

Write one file at exactly /home/claude/formalization/runs/2026-12-10T0828Z/O/seymour/<your letter>/reading.lean
(create the directory with `mkdir -p` of that exact path). One Lean 4 file, `import Mathlib` only, wrapped in
`namespace Reader<your letter>`, with every definition written by you from the source (Mathlib's notions may be used
where they say what the text says), and the claims as `theorem reading… : … := sorry`, as literally as possible.

Claims to state (one theorem each; add more only for clauses you decide to state separately, and say why):
- `reading_thm_main`: Theorem thm:main of `intro.tex` (it is the premise of both corollaries; state it as the text does).
- `reading_weighted_i`, `reading_weighted_ii`, `reading_weighted_iii`: the three items of Corollary cor:weighted-forms
  (`weighted.tex`). Keep each item's quantifier order exactly (item (i): for every weighting there is a vertex; item
  (ii): there is a weighting of total mass one for which every vertex works). Weights are real and nonnegative. In
  (iii), define the arc weighting as the text does (a function on arcs, extended by zero off the arcs), β as the text
  defines it (a maximum of a finite set containing 0), and keep "an arc of weight zero is still present".
- `reading_cycles_i`, `reading_cycles_ii`, `reading_cycles_iii`: the three items of Corollary
  cor:directed-cycle-consequences (`cycles.tex`). Define a directed 3-cycle, in- and out-degrees, δ^±, Z(v) and
  directed girth yourself from the text. In (ii) the hypothesis is δ^+ ≥ n/3 and δ^- ≥ n/3: say whether you compare
  in ℕ, ℚ or ℝ, and why it is the text's meaning (the text remarks on the integer thresholds). In (iii) "directed
  girth exactly four": define it from "length of a shortest directed cycle" and say what you count as a directed cycle
  (simple? length ≥ 2? an oriented graph has no 2-cycles).

Objects: a nonempty finite oriented graph (no loops, no multiple arcs, no pair of opposite arcs: say how you encode
it, e.g. a relation on a `Fintype` with `Nonempty`); N_1^+(v), N_1^-(v), N_2^+(v) exactly as `intro.tex` and
`cycles.tex` define them (each vertex counted once); n the order. Every theorem quantifies over all such graphs (any
finite vertex type): do not fix a vertex type, and do not add hypotheses the text does not have.

After the theorems, a comment block "Ambiguities and choices": every choice you made where the text admits more than
one reading, every junk-value risk you checked (ℕ subtraction, division, `sSup`/`max` of an empty set, casts), and why
your statement is the text's. Compile your file with `lake env lean <your file>` from /home/claude/formalization (it
must elaborate; `sorry` warnings are expected) and fix it until it does. Report: the file path, that it compiles, and
the list of theorem names.
