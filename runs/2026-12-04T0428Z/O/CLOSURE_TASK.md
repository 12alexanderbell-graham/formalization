# Closure task (target O, run 2026-12-04T0428Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-04T0428Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/oai/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/oai/lean/docs/<NNN>.md` (read them only; nothing else under /home/claude/ext/oai; no reviews,
forums, blogs or web pages). The readers' brief is `runs/2026-12-04T0428Z/O/BRIEF_O153_O154.md` (read it).

Write `runs/2026-12-04T0428Z/O/<family>/closure/Closure.lean` (one module per challenge, `Closure<Name>.lean`, when
challenges declare the same names and cannot be imported together), importing `Readings.<family>` and
`ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-04T0428Z/O/<family>/closure/Readings.lean <ChallengeName> [<ChallengeName> ...] \
     -- <closure files>
A compile is green only if the script prints no `FAILED:` line. After the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>
Before replying, compile once more at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with your own scratch dir:
  PIN=/home/claude/ext/pin scripts/external/compile_closure.sh /home/claude/ext/oai/lean \
     /home/claude/formalization/.lake/clpin_<family> Readings.<family>=… <ChallengeName> … -- <closure files>
and fix what fails there. Portable idioms: prefer long-standing lemma names; `first | exact <new> | exact <old>`.
Use your own scratch folder for helper files. Another writer compiles at the same time on 2 cores and about 7 GB:
run one `lean` at a time yourself. Do not commit. Time box: about 60 minutes of work; a bridge that would take longer
is recorded under (c) with the exact missing fact (a named Prop in the closure, the reading proved modulo it).
**Before naming a bridge Prop, spend ten minutes trying to refute it** (boundary points, junk values, empty and
degenerate cases, admissibility edges): a closure modulo a false Prop proves nothing.

Complexity readings (both families): every reader models algorithms with Mathlib's `Turing.FinTM2` /
`TM2ComputableInPolyTime` / `TM2OutputsInTime`, with its own encodings; the frozen statements use OpenAI's encodings.
Reusable, proved tools for encoding links (read their headers before writing a translator):
`runs/2026-12-04T0028Z/tm2/Compose.lean` (`TM2Compose.Poly'.compPoly`: polynomial-time TM2 computations compose),
`runs/2026-12-04T0228Z/tm2/StackMachine.lean`, `Machines.lean`, `Machines2.lean`, `Machines3.lean` (pure-step stack
machines compile to TM2; reversal, finite-state and one-counter transducers, count headers, block reversal), and
`runs/2026-12-04T0428Z/O/cooklevin/FiniteAlphabet.lean` (NOT yet compiled: restricting every stack alphabet to the
pushed symbols; Mathlib's `FinTM2` requires only the input alphabet finite). Do not spend the time box on encoding
translators: first decide each reading's relation to the frozen statement **at the level of what is claimed**
(quantifier order, hypotheses, the guarantee, the probability model, the time bound, the output condition), prove
every gap you find (a reading strictly stronger or different, a reader model that is degenerate or vacuous — e.g. an
encoding left as a universally or existentially quantified parameter, a randomized model whose probability is a junk
value), and name each remaining encoding link as one Prop with its exact statement. A reading of the randomized or P ≠ NP
claims that is a different theorem than the frozen one (other probability model, other P/NP definitions) is a bridge
to name, not a gap, unless you prove the two differ.

Families of this batch: `kmedian` (challenges `MetricKMedian`, `KMedianThreshold`, `KMedianRecovery`,
`KMedianRefinedRecovery`; scope document 125), `matchings` (`MatchingFPRAS`, `MatchingEntropy`, `BinaryMatching`,
`SingletonLoopMatching`, `MatchingEntropyBounds`, `TriangleFace`; scope document 113). Readings that restate a frozen
theorem's own content (entropy inequalities, the triangle face) come first. Also attack the frozen statements
themselves, as an auditor, and prove what you find: junk values in their definitions (`Finset.min'` defaults,
sSup/sInf of empty or unbounded sets, `if … else 0` fallbacks, log of nonpositive numbers, ℕ subtraction), vacuity
(can the hypotheses be met? build an instance), quantifier order, whether an encoding is injective (a non-injective
input encoding makes "polynomial in the input length" or the algorithm itself ill-posed), and whether each frozen
statement says what its scope-document line and the paper's printed theorem say. Classify every reading that no frozen
statement covers as disclosed or undisclosed against the scope document.
