# Closure task (target O, run 2026-12-03T0028Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T0028Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`), frozen statements `/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean`
and OpenAI's scope document `/home/claude/ext/openai-math/lean/docs/<NNN>.md` (read them only; nothing else under
/home/claude/ext/openai-math; no reviews, forums, blogs or web pages).

Write `runs/2026-12-03T0028Z/O/<family>/closure/Closure.lean` (more files only if needed), importing
`Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && source ~/.elan/env
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T0028Z/O/<family>/closure/Readings.lean <ChallengeName> \
     -- runs/2026-12-03T0028Z/O/<family>/closure/Closure.lean
(after the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>).
The replay compiles the closure at OpenAI's Mathlib pin d13f23b (weeks older than ours): prefer long-standing lemma
names. Use your own scratch folder /tmp/claude-0/-home-claude-formalization/2725f18f-bb02-5614-95d9-ee885d33536f/scratchpad/<family>
for helper files (writers share the machine: never write into another family's folders). Two other writers compile at
the same time on 2 cores and 7 GB: run one `lean` at a time yourself. Do not commit. Time box: about 75 minutes of
work; a bridge that would take longer is recorded under (c) with the exact missing fact (state it as a named Prop in
the closure and prove the reading modulo it, so the next run can attack it).

Families of this batch (second of the run): `cubictorus` (challenge `CubicTorus`, scope document 354), `gausssum`
(`PattersonFirstMoment`, 023), `smoothmodel` (`SmoothObstruction`, 152). Reading theorems that restate the frozen
theorem's own conjuncts come first; readings with a different model (the readers' perimeter, torus and isometries; their
ring ℤ[ω], cubic residue symbol and Gauss sum; their standard spaces, entropy and manifold models) need bridge lemmas:
try them, and where the bridge is long, prove the cheapest direction the reading needs before giving up. Where a
reading's definitions could be vacuous or degenerate (a perimeter that is ⊤ for every set, a symbol that is junk off
primes, an entropy that is 0 for every system, a model class that is empty), say so and prove it if you can: a reading
that the frozen statement implies only because the reading is weak is worth recording. Classify every reading that no
frozen statement covers as disclosed or undisclosed against the scope document.
