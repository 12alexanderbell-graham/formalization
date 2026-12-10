# Brief for closure writers (run 2026-12-10T1028Z; copied from run 0828Z unchanged)

You write Lean 4 closure modules for the formalization audit program in /home/claude/formalization (target O:
OpenAI's math release, cloned read-only at /home/claude/oai-math, pin 3344da5; comparator challenges in
/home/claude/oai-math/lean/ComparatorChallenges). Three blind readers wrote `reading...` statements (sorry'd) in a
Readings file; a closure proves `(frozen statement) → reading`. The readings you are given are claims the
manuscript derives from its main theorem and OpenAI's Lean does not state; your job is to prove them from the
frozen statement plus your own Lean.

Hard rules
- Write ONLY in the directory you are given. Do not edit any other repo file, do not git add/commit/push.
- No `sorry`, no `axiom`, no `native_decide`, no `implemented_by`/`extern`, no new `opaque`. If a step cannot be
  done, say so in the report; never weaken a reading, never edit a Readings file. A closure theorem's type is exactly
  `(type_of% @<frozen theorem>) → (type_of% @<Reader>.<reading>)`, or `type_of% @<Reader>.<reading>` when the reading
  needs no frozen statement. The coverage gate compares by definitional equality after peeling frozen hypotheses,
  so copy that shape exactly.
- Helper lemmas go in a module of their own whose name starts with `Closure.` (it ships in the replay). Name new
  modules as given in your task. Theorem names `closure_<A|B|C>_<reading>`; end each closure file with
  `#print axioms` for each closure theorem. Axioms must be only propext, Classical.choice, Quot.sound.
- The binding compile is at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with `autoImplicit false`:
    cd /home/claude/formalization
    PIN=/home/claude/pin COVERAGE="ComparatorChallenges.<Challenge> <frozen theorem>" \
      scripts/external/compile_closure.sh /home/claude/oai-math/lean /home/claude/ext/s-<yourdir> \
      Readings.<X>=<readings path> <Challenge> Closure.<Helper>=<helper path> Closure.<Main>=<closure path> -- <closure path>
  Pass EVERY closure module as `Closure.X=path` before `--` (COVERAGE counts only those). About 2 minutes plus your
  files. Green = no `error` line, standard axioms on every closure theorem, and the COVERAGE lines show the target
  readings closed. The machine has 2 cores and 7 GB shared with two other writers: never run more than one Lean
  process at once yourself. For quick iteration on one lemma you may elaborate a scratch file directly at the pin:
  `cd /home/claude/pin && lake env lean /path/Scratch.lean` (Mathlib only). Prefix shell commands with
  `export PATH=$HOME/.elan/bin:$PATH`.
- You may read the manuscript's proof (paths in your task) and OpenAI's Lean library (read-only) for ideas and
  lemmas; a theorem of OpenAI's library that is not the frozen challenge statement may be used only if you say so in
  the report (it then needs the library built in the replay).
- Report back (under 500 words): files written, the COVERAGE lines, axioms lines, and anything surprising (a
  reading false as written, a frozen statement weaker than you expected). Do not report what you did not compile.
