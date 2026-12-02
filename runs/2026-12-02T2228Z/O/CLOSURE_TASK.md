# Closure task (target O, run 2026-12-02T2228Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-02T2228Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`), frozen statements `/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean`
(read them only; nothing else under /home/claude/ext/openai-math; no reviews, forums, blogs or web pages).

Write `runs/2026-12-02T2228Z/O/<family>/closure/Closure.lean` (more files only if needed), importing
`Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-02T2228Z/O/<family>/closure/Readings.lean <ChallengeName> \
     -- runs/2026-12-02T2228Z/O/<family>/closure/Closure.lean
No local compile at OpenAI's pin this run (the disk cannot hold the pin environment); the replay compiles the closure
at the pin. Do not commit. Time box: about 60 minutes of work; a bridge that would take longer is recorded under (c)
with the exact missing fact, so the run can attack it next.

Families of this run: `logconcave` (challenge `LogConcaveQuery`), `affine` (`AffineBernstein`), `ising` (`FreeIsing`).
Reading theorems that restate the frozen theorem's own conjuncts are the first priority; readings with a different
model (a different tree, a different notion of completeness, a different algorithm class) need bridge lemmas: try
them, and where the bridge is long, prove the cheapest direction that the reading needs (often the frozen definition
implies the reader's, or the reader's objects embed into the frozen ones) before giving up.
