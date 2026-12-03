# Closure task (target O, run 2026-12-03T2228Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T2228Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/oai/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/oai/lean/docs/<NNN>.md` (read them only; nothing else under /home/claude/ext/oai; no reviews, forums,
blogs or web pages).

Write `runs/2026-12-03T2228Z/O/<family>/closure/Closure.lean` (more files only if needed, e.g. one per challenge when
challenges declare the same names), importing `Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T2228Z/O/<family>/closure/Readings.lean <ChallengeName> [<ChallengeName> ...] \
     -- runs/2026-12-03T2228Z/O/<family>/closure/Closure.lean
A compile is green only if the script prints no `FAILED:` line. After the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>
Before replying, compile once more at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with your own scratch dir:
  PIN=/home/claude/pin scripts/external/compile_closure.sh /home/claude/ext/oai/lean \
     /home/claude/formalization/.lake/clpin_<family> Readings.<family>=… <ChallengeName> … -- <closure files>
and fix what fails there (the replay compiles at the pin). Portable idioms: prefer long-standing lemma names;
`first | exact <new form> | exact <old form>`; end `first` branches with `done`. Use your own scratch folder for helper
files (writers share the machine: never write into another family's folders). Two other writers compile at the same
time on few cores and little memory: run one `lean` at a time yourself. Do not commit. Time box: about 60 minutes of
work; a bridge that would take longer is recorded under (c) with the exact missing fact (state it as a named Prop in
the closure and prove the reading modulo it, so the next run can attack it). **Before naming a bridge Prop, spend ten
minutes trying to refute it (boundary points, junk values, empty and degenerate cases, measurability and admissibility
edges): a closure modulo a false Prop proves nothing.** When a reading is an iff or a classification whose right side
does not carry the left side's admissibility conditions, test that edge first: such readings have been false as written
(O126, run 2026-12-03T1828Z); prove the negation if so, and the corrected reading. Smoothness is `ContDiff ℝ ∞`; `⊤`
is analytic.

Families of this batch: `ionization` (challenges `CoulombIonization`, `CoulombRadii`, scope document 263), `directional` (`DirectionalWalk`, `DirectionalBallisticity`, `VelocityHemisphere`, 220), `threestate` (`ThreeStateSupercritical`, `ThreeStateTreeClauses`, 229). The brief the readers had is `runs/2026-12-03T2228Z/O/BRIEF_O150_O152.md` (read it). Reading theorems that restate a frozen theorem's own content come first; readings with a
different model need bridge lemmas: try them, and where the bridge is long, prove the cheapest direction the reading
needs before giving up. Where a reading's definitions could be vacuous or degenerate, say so and prove it if you can.
Also attack the frozen statements themselves, as an auditor, and prove what you find: junk values in their definitions
(sSup/iSup/sInf of empty or unbounded sets, log of nonpositive numbers, toReal of ⊤, derivatives of non-differentiable
maps, Bochner integrals of non-integrable functions, ℕ subtraction, Classical.choose of unproved existence), vacuity
(can the hypotheses be met? build an instance), quantifier order, and whether each frozen statement says what its
scope-document line and the paper's printed theorem say. Classify every reading that no frozen statement covers as
disclosed or undisclosed against the scope document.
