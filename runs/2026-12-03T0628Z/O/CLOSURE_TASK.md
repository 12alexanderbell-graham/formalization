# Closure task (target O, run 2026-12-03T0628Z), one family per writer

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

Families of this batch: `bicentral` (challenge `BoundedRecovery`, scope document 290), `harmonicdim`
(`HarmonicGrowth`, 361), `coulomb` (`CoulombCounterexample`, 373). Reading theorems that restate the frozen theorem's
own conjuncts come first; readings with a different model need bridge lemmas: try them, and where the bridge is long,
prove the cheapest direction the reading needs before giving up. Where a reading's definitions could be vacuous or
degenerate, say so and prove it if you can. Also attack the frozen statement itself, as an auditor, and prove what you
find:
- bicentral: is `StandardModularData` satisfiable together with `ScalarCentralizer` (build an example, e.g. H = ℂ,
  M = all operators, ξ = 1, D the evaluation calculus at 0, J complex conjugation) so the theorem is not vacuous? Is
  `fixedMean` free of junk: is `t ↦ ‖T (S.D.unitary t h)‖ ^ 2` continuous (the nondegeneracy field should give strong
  continuity of `unitary` on a dense set, and `‖unitary t‖ ≤ 1` everywhere), so the interval integral is a genuine
  integral, and does the ultrafilter limit of the bounded sequence `symmetricAverage f k` exist, so `limUnder` is the
  limit? Is `hfree` exactly "ω free"? Is `halfGraph` the graph of Δ^{1/2} (monotone truncations) and does
  `tomita_graph` with `J` involutive say S = JΔ^{1/2} as the paper does? Each reader models D, Δ, J differently:
  bridge each reader's structure to `StandardModularData` (the direction the reading needs: from the reader's data
  build frozen data with the same `M`, `ξ`, `unitary`, spectral support). Readings of thm:rigidity and Theorem 1.1
  have no frozen statement: classify against scope document 290.
- harmonicdim: the frozen `MainClaim` is an existential over n, k, g; the readings' n = 16, k = 50000 sentence and the
  abstract: which follow, which have no frozen statement (classify against scope document 361, which says "The
  construction uses dimension 16 and degree 50000")? Bridge each reader's metric, Christoffel symbols, Ricci,
  Laplace–Beltrami, distance, completeness, volume ratio and dimension count to the frozen ones (index conventions of
  `christoffel` and `ricci`, the sign convention of Ricci, `coordDeriv` via `fderiv` on `Fin n → ℝ` vs readers'
  `EuclideanSpace`; reader C's divergence-form Laplacian; `Module.rank` of a span vs `LinearIndependent` of a
  `Fin (N+1)` family). Is the frozen `euclideanDimension` the printed count (ℕ subtraction at k − 1, k ≥ 2)? Could the
  frozen `distance` be degenerate (junk `deriv`, a non-integrable integrand, an empty or unbounded `sInf`)?
- coulomb: bridge the readers' cost (if-then-⊤ forms, `rpow`), coupling spaces (`Fin 3 → E3` or triple products
  associated differently) and Monge pushforwards to the frozen `coulombCost`, `IsThreeCoupling`, `Preserves`; the
  readers' "pairs with finite cost approach it" (ε-forms, sequences converging to E_*) from the frozen
  `FiniteMongeApproximation`; `mongeValue` vs readers' Monge infima. Is `invDistance` +∞ exactly on coincidence? Is
  `IsSmoothCompactProbabilityDensity` the printed regularity? Riesz readings (thm:riesz, the abstract's last
  sentence): no frozen statement, classify against scope document 373.
Classify every reading that no frozen statement covers as disclosed or undisclosed against the scope document.
