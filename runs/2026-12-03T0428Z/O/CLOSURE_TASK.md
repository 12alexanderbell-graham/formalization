# Closure task (target O, run 2026-12-03T0428Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T0428Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`), frozen statements `/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean`
and OpenAI's scope document `/home/claude/ext/openai-math/lean/docs/<NNN>.md` (read them only; nothing else under
/home/claude/ext/openai-math; no reviews, forums, blogs or web pages).

Write `runs/2026-12-03T0428Z/O/<family>/closure/Closure.lean` (more files only if needed, e.g. one module per
challenge when two challenges declare the same names), importing `Readings.<family>` and
`ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T0428Z/O/<family>/closure/Readings.lean <ChallengeName> [<ChallengeName> ...] \
     -- runs/2026-12-03T0428Z/O/<family>/closure/Closure.lean
(after the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>).
Before replying, compile once more at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with your own scratch dir:
  PIN=/home/claude/ext/pin scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean \
     /home/claude/formalization/.lake/clpin_<family> Readings.<family>=… <ChallengeName> … -- <closure files>
and fix what fails there (the replay compiles at the pin). Portable idioms: prefer long-standing lemma names;
`first | exact <new form> | exact <old form>`; end `first` branches with `done`; `MemLp` is `eLpNorm f p μ < ∞` here
and a structure with a measurability field at the pin (`first | exact ⟨hm, hlt⟩ | exact hlt`); `eLpNorm_add_le`/
`eLpNorm_mono` lost their measurability arguments here; `ContDiff.continuous_fderiv`/`.differentiable` take `n ≠ 0`
here and `1 ≤ n` at the pin. Use your own scratch folder for helper files (writers share the machine: never write into
another family's folders). Two other writers compile at the same time on 2 cores: run one `lean` at a time yourself.
Do not commit. Time box: about 60 minutes of work; a bridge that would take longer is recorded under (c) with the exact
missing fact (state it as a named Prop in the closure and prove the reading modulo it, so the next run can attack it).

Families of this batch: `dixmier` (challenges `DixmierAllDiscrete` and `Dixmier`, scope document 251: both declare
`OAI.Dixmier.Amenable` etc., so close against each in its own module, e.g. `ClosureAll.lean` and `ClosureSep.lean`),
`liebthirring` (`LiebThirring`, 262), `planarl1` (`PlanarL1` and `BoundedTreewidthL1`, 089). Reading theorems that
restate the frozen theorem's own conjuncts come first; readings with a different model need bridge lemmas: try them,
and where the bridge is long, prove the cheapest direction the reading needs before giving up. Where a reading's
definitions could be vacuous or degenerate, say so and prove it if you can. Also attack the frozen statement itself, as
an auditor, and prove what you find:
- dixmier: `Unitarizable` is quantified over Hilbert spaces in one universe (`Unitarizable.{u, max u v}` inside the
  iff): which direction does the restriction weaken or strengthen, and is either direction thereby trivial? Is
  `SimilarToUnitary` (an isometry condition on S π(g) S⁻¹) the paper's "similar to a unitary representation"? Is the
  `Amenable` positivity condition (only real nonnegative f) the paper's "positive linear functional"? The separable
  witness has bound 101, the paper 1 + ε: is that covered by `DixmierAllDiscrete`'s `Countable G → SeparableSpace H`?
- liebthirring: `negativeMoment` is a supremum over finite orthonormal families of weak eigenfunctions of the form:
  does it equal the paper's Σ|λ_j|^γ with multiplicities (could a weak eigenfunction of the frozen form fail to be an
  eigenfunction of H_{−W}, e.g. through a Bochner integral that is junk 0 when not integrable; is ∫ W |v|² integrable
  for every `H1` v when W is `Admissible`)? Is `oneStateMoment` the lowest-eigenvalue moment? Is `sharpConstant` the
  printed constant, and is `equalityPotential` admissible with finite positive mass? Can `H1`'s weak-derivative
  condition be met by pairs that are not in H¹ (it quantifies over complex-valued test functions with `deriv`)?
- planarl1: `IsPlanar` takes an arc for each ordered adjacent pair (u, v) and (v, u) separately: is it still the usual
  planarity (prove both directions if cheap)? `graphDistance` is an `sInf` over walks with a two-argument `length`
  required symmetric only on hypotheses: is the readers' metric the frozen one? `BoundedTreewidthL1` puts `V : Type`
  and uses paths: any loss? The finite-dimensional ℓ₁ remark: which frozen statement covers it?
Classify every reading that no frozen statement covers as disclosed or undisclosed against the scope document.
