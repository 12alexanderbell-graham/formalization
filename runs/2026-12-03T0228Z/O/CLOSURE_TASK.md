# Closure task (target O, run 2026-12-03T0228Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T0228Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`), frozen statements `/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean`
and OpenAI's scope document `/home/claude/ext/openai-math/lean/docs/<NNN>.md` (read them only; nothing else under
/home/claude/ext/openai-math; no reviews, forums, blogs or web pages).

Write `runs/2026-12-03T0228Z/O/<family>/closure/Closure.lean` (more files only if needed), importing
`Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T0228Z/O/<family>/closure/Readings.lean <ChallengeName> \
     -- runs/2026-12-03T0228Z/O/<family>/closure/Closure.lean
(after the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>).
The replay compiles the closure at OpenAI's Mathlib pin d13f23b (weeks older than ours). Write portable proofs:
prefer long-standing lemma names; where a lemma's signature changed between versions, use
`first | exact <new form> | exact <old form>` (known differences: `MemLp` is `eLpNorm f p μ < ∞` here and a structure
with a measurability field at the pin; `eLpNorm_add_le`/`eLpNorm_mono` lost their measurability arguments here;
`ContDiff.continuous_fderiv`/`.differentiable` take `n ≠ 0` here and `1 ≤ n` at the pin;
`memLp_indicator_iff_restrict` takes a `NullMeasurableSet` here; a bare `simp` that closes a goal here may leave it
open at the pin: end such branches with `done` inside `first`). Use your own scratch folder
/tmp/claude-0/-home-claude-formalization/de042e5b-748f-5c60-aea2-cb19044eab9b/scratchpad/<family> for helper files
(writers share the machine: never write into another family's folders). Two other writers compile at the same time on
2 cores and 7 GB: run one `lean` at a time yourself. Do not commit. Time box: about 75 minutes of work; a bridge that
would take longer is recorded under (c) with the exact missing fact (state it as a named Prop in the closure and
prove the reading modulo it, so the next run can attack it).

Families of this batch: `klinvariance` (challenge `KLInvariance`, scope document 168), `cannon`
(`CannonGeometricAction`, 246), `threemachine` (`ThreeMachine`, 124). Reading theorems that restate the frozen theorem's
own conjuncts come first; readings with a different model need bridge lemmas: try them, and where the bridge is long,
prove the cheapest direction the reading needs before giving up. Where a reading's definitions could be vacuous or
degenerate, say so and prove it if you can. Also attack the frozen statement itself, as an auditor: where it selects
an object by `Classical.epsilon`/`choose` (klinvariance: `klFamilies`), state exactly what the statement says if the
selected property were unsatisfiable, and whether the readings need existence, uniqueness, or neither; where it fixes
an encoding, a machine model or a topology (threemachine: the input encoding, `Machine`, `Produces`; cannon: the
topology on `Boundary`, `ThinTriangles`, `H3Isom`), check that it is not weaker than the paper's words (e.g. a
machine that may write extra symbols, a boundary topology that makes `hsphere` unsatisfiable or trivially satisfiable,
an isometry group that is too large or too small) and prove what you find. Classify every reading that no frozen
statement covers as disclosed or undisclosed against the scope document.
