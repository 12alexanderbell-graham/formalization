# Closure task 2 (target O, run 2026-12-03T0628Z, second batch), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T0628Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/openai-math/lean/docs/<NNN>.md` (read them only; nothing else under /home/claude/ext/openai-math; no
reviews, forums, blogs or web pages).

Write `runs/2026-12-03T0628Z/O/<family>/closure/Closure.lean` (more files only if needed), importing
`Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T0628Z/O/<family>/closure/Readings.lean <ChallengeName> \
     -- runs/2026-12-03T0628Z/O/<family>/closure/Closure.lean
(after the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>).
Before replying, compile once more at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with your own scratch dir:
  PIN=/home/claude/ext/pin scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean \
     /home/claude/formalization/.lake/clpin_<family> Readings.<family>=… <ChallengeName> -- <closure files>
and fix what fails there (the replay compiles at the pin). Portable idioms: prefer long-standing lemma names;
`first | exact <new form> | exact <old form>`; end `first` branches with `done`; `MemLp` is `eLpNorm f p μ < ∞` here
and a structure with a measurability field at the pin; `eLpNorm_add_le`/`eLpNorm_mono` lost their measurability
arguments here; `ContDiff.continuous_fderiv`/`.differentiable` take `n ≠ 0` here and `1 ≤ n` at the pin. Use your own
scratch folder for helper files (writers share the machine: never write into another family's folders). Two other
writers compile at the same time on 2 cores and 7 GB: run one `lean` at a time yourself. Do not commit. Time box:
about 60 minutes of work; a bridge that would take longer is recorded under (c) with the exact missing fact (state it
as a named Prop in the closure and prove the reading modulo it, so the next run can attack it).

A compile is green only if `compile_closure.sh` prints no `FAILED:` line (it now reports a `lean` killed by the
out-of-memory killer, which used to print nothing). Never make the kernel evaluate large numerals (`decide`, `rfl` on
`Nat.choose`, cardinal arithmetic at literals); state such lemmas for general arguments.

Families of this batch: `chobstruction` (challenge `CHObstruction`, scope document 240), `brenier` (`Brenier`, two
theorems `one_third_stability` and `one_third_exponent_is_sharp`, 374), `elasticity` (`ElasticityUniqueness`, 372).
Reading theorems that restate the frozen theorem's own conjuncts come first; readings with a different model need
bridge lemmas: try them, and where the bridge is long, prove the cheapest direction the reading needs before giving up.
Where a reading's definitions could be vacuous or degenerate, say so and prove it if you can. Also attack the frozen
statement itself, as an auditor, and prove what you find:
- chobstruction: models are `RelModel` with a `ZFSet.{u}` carrier and the language `L : ℕ → Type` (universe 0):
  does the frozen `IsAEC` say the paper's axioms (isomorphism closure of objects and of `strong` through `iso_strong`,
  coherence, unions of chains indexed by `γ.ToType` for every nonzero ordinal with smoothness, the LS bound with
  θ ≥ |τ| + ℵ₀)? Is `HasLSNumber ℵ₀` "LS(K) = ℵ₀"? Is `Categorical` with existence, and `TwoModels` "at least two
  nonisomorphic models"? `endpoint = hanf ℵ₀` and `tailThreshold`: the printed ℶ_{ω₂} = h(ℵ₀) and Λ = ℶ_{(2^{ℵ₁})^+}?
  The readers' models live in other types (subsets of ordinals, `Type u`, ZFSet with relations as sets): transport
  the frozen class to each reader's model class by isomorphism (and cardinalities through `ZFSet.card`, `Cardinal.lift`),
  or prove where it cannot be done. Is the frozen `main` satisfiable only trivially (e.g. could `Categorical μ` hold
  vacuously because no `ZFSet.{u}` has cardinality μ for large μ, or `TwoModels` be easy)? The "in particular"
  sentence and the negation of the prescribed-threshold transfer should follow from `main`; derive them.
- brenier: `wasserstein2` is `√(toReal (sInf …))` in ℝ≥0∞: finite for compactly supported probability measures? Is
  `mapL2Dist` a genuine integral (are optimal maps bounded a.e. on the support)? `IsUniqueQuadraticOptimalMap`'s
  uniqueness clause (every optimal plan is the graph plan) vs readers' a.e. uniqueness of maps; `uniformMeasure` vs
  readers' ρ; `IsSupported` vs Prob(Y); `HasExactlyThreeAtoms` vs readers'. Readers' ℝ≥0∞ forms of W₂ and the L² distance:
  bridge to the frozen real forms (toReal of a finite quantity). Does `one_third_exponent_is_sharp` say the printed
  sharpness (any larger exponent fails even on the cube with three atoms)?
- elasticity: the frozen `H1` is the L²-closure of jets of smooth f on ℝ³ with L² restriction; `BoundaryData` is `H1`
  modulo the closure of test jets; `DN` uses `dirichletSolution` (Classical.choose of an existence) and `g.out`: show
  the junk branch is never taken for admissible coefficients if you can (existence of a weak solution with given
  trace: Lax–Milgram plus Korn; if too long, name it), and that `DN` does not depend on the representative `g.out`
  for a weak solution (energy(u, v) = 0 for zero-trace v). Is `energy`'s Bochner integral genuine (λ, μ bounded on
  Ω̄, jets in L²)? `SmoothBoundary` (`OpenPartialHomeomorph` charts with `e y 0` as the normal coordinate) vs readers'
  graph or defining-function boundaries; `Admissible` vs readers' smoothness up to the boundary. Readers' relational
  DN equality vs the frozen `DN … = DN …`: which direction does each reading need, and does it hold?
Classify every reading that no frozen statement covers as disclosed or undisclosed against the scope document.
