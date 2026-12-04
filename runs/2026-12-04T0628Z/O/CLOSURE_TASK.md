# Closure task (target O, run 2026-12-04T0628Z), family `ugames` (O155, scope document 102), two writers

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the junk-value
list and the reply format) and `runs/2026-12-04T0428Z/O/CLOSURE_TASK.md` (complexity readings, reusable TM2 tools,
"decide at the level of the claim first"), with this run's paths: readings concatenated in
`runs/2026-12-04T0628Z/O/ugames/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/oai/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/oai/lean/docs/102.md` (read them only; nothing else under /home/claude/ext/oai; no reviews, forums,
blogs or web pages). The readers' brief is `runs/2026-12-04T0628Z/O/BRIEF_O155.md` and the TeX excerpts are in
`runs/2026-12-04T0628Z/O/ugames/sources/` (read them).

Writer 1: challenges `UniqueGamesTheorem` (`OAI.UniqueGamesTheorem.theorem11`) and `OptimalMaxCut`
(`OAI.OptimalMaxCut.main`); reader theorems `reading_ugc*`, `reading_maxcut_*`, `reading_gw*`.
Writer 2: challenges `VertexCover` (`explicit_cover_gap`, `every_fixed_factor_below_two`), `MinUncut` (`main`),
`DirectedFeedback` (`main`); reader theorems `reading_vc_*`, `reading_minuncut_*`, `reading_dfvs_*`.
Write one module per challenge, `runs/2026-12-04T0628Z/O/ugames/closure/Closure<Name>.lean`, importing
`Readings.ugames` and `ComparatorChallenges.<Name>` (one challenge per module: the manifest replays each challenge as
its own line). Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_ugames_<writer> \
     Readings.ugames=runs/2026-12-04T0628Z/O/ugames/closure/Readings.lean <ChallengeName> [...] -- <closure files>
A compile is green only if the script prints no `FAILED:` line. Iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_ugames_<writer> lean -DautoImplicit=false <file>
If `/home/claude/ext/pin/.lake/packages/mathlib` exists when you finish, compile once more at OpenAI's pin
(`PIN=/home/claude/ext/pin scripts/external/compile_closure.sh … /home/claude/formalization/.lake/clpin_ugames_<writer> …`)
and fix what fails; if it does not exist yet, say so. Another writer compiles at the same time on 2 cores and about
7 GB: run one `lean` at a time yourself. Do not commit. Time box: about 55 minutes.

Order of work (most weight first):
1. **Attack the frozen statements as an auditor and prove what you find** (this family claims the Unique Games
   Conjecture, unconditional optimal Max-Cut hardness and factor-two Vertex Cover hardness; a frozen statement weaker
   than the claim would be a major finding, and so would a vacuous or trivially satisfiable one). Check in Lean:
   - the frozen 3SAT language is the standard one and not easier: `decodeFormula` inverts a concrete formula encoding
     (`decodeFormula (encode φ) = some φ`, written by you, for every formula), so every formula is an input; garbage
     words are NO instances; clauses with three slots (repeats allowed) are 3-CNF;
   - every output encoding (`gameBits`, `ScaledGraph.bits`, `ExplicitGraph.bits`, `Output.bits`, `GapInstance.bits`,
     `natListBits`) is injective where the reduction's meaning depends on it (a non-injective output encoding lets the
     machine compute something other than `construct`), and is not exponentially larger than the paper's explicit
     output (unary numbers are allowed and only make the claim stronger: say so if that is what you find);
   - the gap conditions really give hardness: e.g. for `OptimalMaxCut.GapReduction α` prove that the per-input
     `scale` cannot trivialize the gap (completeness and soundness compare `maxCut / scale` with fixed rationals, and
     `noBound < α · yesBound`), and for `MinUncut.Reduction` that `threshold ≥ 1` and the strict `K * threshold < opt`
     make the gap non-trivial; prove a small lemma deriving "an α-approximation decides the frozen language" where it
     is cheap, or name it;
   - `alphaGW` (an `sInf` over `[-1, 1)`): nonempty, bounded below, and its value is the paper's α_GW (prove at least
     `0 < alphaGW < 1`, and the equality with each reader's α_GW definition, which is a closure link anyway);
   - value/opt/dfvs/coverNumber definitions: no junk (`min'`, `Nat.find`, `sup` over `image`), the simple-bipartite
     structure of the UG output (`endpoints_injective` on occurrence indices) is the paper's "at most one constraint
     on each pair of opposite vertices", the translation condition, `2 ≤ alphabet`, `1 ≤ dimension`;
   - quantifier order (alphabet, dimension, machine and polynomial fixed before the input; MinUncut's one machine for
     all `K` with `time K` is stronger than "for each fixed K", say so);
   - which paper claims no frozen statement covers (Max-Cut thm:gap, Min-UnCut cor:min-2cnf-deletion, the DFVS
     "only if"/approximation sentence, the UGC-resolution sentence), classified disclosed/undisclosed against
     scope document 102 (only "the scope document says the Lean does not cover it" is disclosed).
2. For every reading theorem: decide its relation to the frozen statement at the level of the claim (quantifier
   order, the YES/NO conditions, strictness, the alphabet and shape conditions, what "NP-hard"/"implies P = NP" means
   in the reader's definitions versus the frozen one), prove every gap (a reading strictly stronger or different, a
   degenerate reader model: an encoding as a parameter, a P/NP definition that is junk or trivially equal), close
   what closes outright (e.g. readings that are pure consequences of the frozen statement with matching definitions),
   and name each remaining encoding link as one Prop with its exact statement (translators between the reader's
   formula/graph encodings and the frozen ones, composed with `TM2Compose.Poly'.compPoly`; do not spend the time box
   writing translators). **Before naming a bridge Prop, spend ten minutes trying to refute it** (encodings of
   garbage words, n = 0, empty formulas, empty constraint lists, k = 0): a closure modulo a false Prop proves nothing.
