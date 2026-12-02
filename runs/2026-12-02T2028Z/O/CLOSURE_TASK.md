# Closure task (target O, run 2026-12-02T2028Z), one family per writer

You write the closure of one family's three blind readings (readers A, B, C, concatenated in
`runs/2026-12-02T2028Z/O/<family>/closure/Readings.lean`, namespaces ReaderA/B/C) against OpenAI's frozen
challenge statements `/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean` (read them; they are the frozen
statements, `sorry` stands for OpenAI's proof). Do not read anything else under /home/claude/ext/openai-math, and no reviews,
forums, blogs or web pages about these results. You may read Mathlib (/home/claude/formalization/.lake/packages/mathlib)
with the Grep tool.

Write `runs/2026-12-02T2028Z/O/<family>/closure/Closure.lean` (more files `Closure2.lean`, … only if two challenges
declare the same names and cannot be imported together; a closure that imports two challenges must keep each
challenge's instantiations in its own module). It imports `Readings.<family>` and the challenge modules
(`import ComparatorChallenges.<Name>`), opens nothing globally that changes elaboration, and for EVERY reading
theorem of every reader either
 (a) proves it from the frozen theorems (use them by name, e.g. `OAI.Foo.bar`; never retype their statements),
     as `theorem closure_<reader>_<name> : <the reading theorem's statement, via type_of% @ReaderX.readingY> := …`
     — the cleanest form is `theorem closure_X : type_of% @ReaderA.readingFoo := by …`; or
 (b) proves the gap: a Lean theorem showing the reading does NOT follow (a counterexample to a reading's
     definition matching the frozen one, or the reading provably false, or strictly stronger in a stated way); or
 (c) if neither is possible in the time, says in the module doc exactly which bridge is missing and why
     (the mathematical fact, the Mathlib lemma that is absent).
Reader definitions that differ from the frozen definitions need bridge lemmas (equivalences proved in Lean).
Watch for: junk values, a reader's definition being weaker or stronger than the frozen one, quantifier scope,
strict vs non-strict inequalities, conventions (Fourier kernel sign, 2π, index order of Kronecker products),
and whether a frozen definition is satisfiable at all (if a frozen hypothesis could be vacuous, prove an example).
No `sorry`, no `axiom`, no `native_decide` in the closure; standard axioms only (the frozen theorems' `sorry` is
replaced by OpenAI's proof in the replay). End the file with `#print axioms` of every closure theorem.
The module doc lists every link: reader theorem → frozen theorem used, or the gap / missing bridge.

Compile (the outside options `autoImplicit false` etc. are applied by the script):
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean <scratch dir of your own, e.g. /tmp/cl_<family>> \
     Readings.<family>=runs/2026-12-02T2028Z/O/<family>/closure/Readings.lean <ChallengeName> [<ChallengeName> ...] \
     -- runs/2026-12-02T2028Z/O/<family>/closure/Closure.lean
It prints only errors and `#print axioms` lines. Challenges are compiled with this repository's Mathlib, which is newer
than OpenAI's pin; if a challenge does not elaborate here, say so (the orchestrator compiles at the pin too).
Do not commit. Reply with: the files, per reader theorem its status (closed / gap proved / open, with the reason),
and any finding (a frozen statement weaker or different than the paper's claim as the readers read it).

Families of this run: `sle` (challenge `SLELowerPositivity`), `bernoulli` (`BernoulliNonflatInSeven`), `trace`
(`TraceReconstruction`). Where a reading states a claim of the paper that no frozen statement covers (for example a
finiteness, an expectation bound, a classification in other dimensions), say so under (c) as "no frozen statement"
and do not try to prove it; but first check whether the reading follows from the frozen theorems after all (a
consequence the paper derives in a few lines from the stated part is a closure, not a gap). Compiles take several
minutes on this machine (2 cores, other compiles running); compile one file at a time. The machine has little free
disk: put your scratch dir under /home/claude/formalization/.lake/cl_<family> and nothing else large.
