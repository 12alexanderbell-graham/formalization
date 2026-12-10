# Common brief for closure writers (run 2026-12-10T0428Z)

You write Lean 4 closure modules for the formalization audit program in /home/claude/formalization (target O: OpenAI's
math release, cloned read-only at /home/claude/oai-math, pin 3344da5, Lean sources /home/claude/oai-math/lean/OAI).
Three blind readers wrote `reading...` statements (sorry'd) in a Readings file; closures prove each reading. Some
readings are still NOT CLOSED and a survey found that OpenAI's library proves their core. Your job: close them.

Hard rules
- Write ONLY in the directory you are given under /home/claude/formalization/runs/2026-12-10T0428Z/O/<dir>/. Do not
  edit any other repo file, do not git add/commit/push, do not touch validation/external_replays.txt.
- No `sorry`, no `axiom`, no `native_decide`, no `implemented_by`/`extern`, no new `opaque`. If a step cannot be done,
  state it as a named `def XBridge : Prop` hypothesis of the closure theorem (status "modulo XBridge") and report why.
  Never weaken a reading: the closure theorem's type must be exactly `type_of% @ReaderX.reading_name`.
- A module cannot import both the comparator challenge (`ComparatorChallenges.X`) and OpenAI's library module that
  restates it (same declaration names). A closure that uses library lemmas imports the library module (and our
  Readings module), never the challenge. If you need lemmas from our earlier closure modules that import the
  challenge, COPY them into your new module (or make a verbatim copy of the earlier closure file with only the import
  line replaced by the library module, as runs/2026-12-10T0428Z/O/harmonicdim/ClosureLib.lean does).
- Module names are global: name new modules `Closure.<Family><Something>Lib` (unique; check with
  grep -c "Closure.<Name>=" /home/claude/formalization/validation/external_replays.txt, must be 0).
- Theorem names: `closure_<A|B|C>_<reading>_lib` in the namespace the earlier closure uses; end the file with
  `#print axioms` for each new closure theorem. Axioms must be only propext, Classical.choice, Quot.sound.

How to compile (at OpenAI's pin, with the library build downloaded from CI):
  export PIN=/home/claude/ext/pin ART=/home/claude/ext/art/<LINE> S=/home/claude/ext/s-<yourdir>
  COVERAGE="<challenge module> <target theorem>" /home/claude/ext/pc.sh Closure.<Name> runs/2026-12-10T0428Z/O/<dir>/<File>.lean
(run from /home/claude/formalization). pc.sh queues: at most two Lean processes run at once on this 2-core machine,
so it may wait. It prints errors, the #print axioms lines, OK/FAILED, and with COVERAGE the statement-level count of
the readings closed by the module just compiled (COVERAGE closed / NOT CLOSED lines). A compile is green only with
"OK" and no "error". Compile helper modules first, in dependency order (each compiled module stays in S).
For fast iteration on a small lemma you may compile a scratch file the same way under a scratch module name.
Earlier closure modules of the line (Closure.*, Readings.*) are already in the ART build and importable.

Report back (under 600 words): files written (module name = path), which readings now close (paste the COVERAGE
lines), any named bridge left and why, axioms lines, and anything surprising (a reading false as written, a
library statement weaker than its docstring). Do not report what you did not compile.
