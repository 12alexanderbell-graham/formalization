# Closure task (target O, run 2026-12-03T0828Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T0828Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/openai-math/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/openai-math/lean/docs/<NNN>.md` (read them only; nothing else under /home/claude/ext/openai-math; no
reviews, forums, blogs or web pages).

Write `runs/2026-12-03T0828Z/O/<family>/closure/Closure.lean` (more files only if needed), importing
`Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T0828Z/O/<family>/closure/Readings.lean <ChallengeName> \
     -- runs/2026-12-03T0828Z/O/<family>/closure/Closure.lean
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

Families of this batch: `epni` (challenge `EntropyPhotonNumber`, scope document 273), `vlasov` (`VlasovMaxwell`,
362), `conjpoints` (`ConjugatePoints`, 358). Reading theorems that restate the frozen theorem's own conjuncts come
first; readings with a different model need bridge lemmas: try them, and where the bridge is long, prove the cheapest
direction the reading needs before giving up. Where a reading's definitions could be vacuous or degenerate, say so and
prove it if you can. Also attack the frozen statement itself, as an auditor, and prove what you find:
- epni: `entropy` is a `tsum` of diagonal entries of `cfc (−x log x) ρ`: when that family is not summable the value is
  the junk 0. Is it summable (finite) for every state with `FiniteEnergy`, and is `ρC` (any state with
  `IsBeamSplitterOutput η ρA ρB ρC`) of finite energy, so that no junk value enters the inequality? Prove what you can
  (e.g. finite energy of ρC from the `outputBlock` sums: passive mixing preserves total number) and name the rest. Is
  `gInv` the genuine inverse on [0, ∞) (the set nonempty and bounded below, `g` continuous and strictly increasing,
  `g 0 = 0` with Lean's `Real.log 0 = 0`)? Is `IsBeamSplitterOutput` satisfiable (non-vacuity: e.g. η = 1 with ρC = ρA,
  or vacuum inputs), and does `oneModeBeamCoefficient` encode c = √η a + √(1−η) b (check the inverse rotation and the
  factorial normalisation on a one-photon example)? Bridge each reader's Fock space, states, energy, entropy, g⁻¹ and
  beam-splitter output to the frozen ones; a reader whose output state is an abstract parameter is a reader defect
  only if the parameter can be instantiated wrongly (show it). Corollary cor:thermal-attenuator and the broadcast
  region: classify against scope document 273 (it says the attenuator and broadcast consequences are outside).
- vlasov: compare `Equations` term by term with each reader's system (signs, the relativistic velocity v/√(1+|v|²),
  constants, the Lorentz force), `Admissible` with each reader's data (C_c^∞, C_b^∞ with all derivatives, L², the two
  constraints), `Classical` (C¹ on the closed half-space, one-sided time derivatives, nonnegativity, time-continuity
  in L², compact support on finite horizons) and uniqueness classes. A reader whose solution class is smaller or larger
  than the frozen one changes what uniqueness and existence mean: decide each direction in Lean (existence: frozen
  solution ⇒ reader's solution; uniqueness: reader's class ⊆ frozen class). Is `Admissible` satisfiable (non-vacuity:
  f₀ = 0, E₀ = B₀ = 0, or a nonzero f₀ with the Coulomb field: at least the zero datum) and is `rho` a genuine integral
  for compactly supported smooth f₀? Abstract sentences: classify against scope document 362.
- conjpoints: is the frozen curvature convention the usual one (`curvatureTerm u v w = R(u,v)w` with
  R(X,Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_[X,Y], and `⟨R(u,v)v,u⟩ ≤ 0` is K ≤ 0; check on a round-sphere chart or prove the
  formula for a metric that is a constant multiple of the identity)? Is `NoConjugatePoints` non-vacuous (geodesics and
  Jacobi fields exist under `IsGeodesicOn`/`IsJacobiFieldOn`: e.g. a constant geodesic with J = 0, a line in a flat
  chart with a linear J): a vacuous no-conjugate-points clause would reduce the theorem to "some closed orientable
  three-manifold has no nonpositively curved metric", far weaker than printed. The frozen statement quantifies over
  `atlas E3 M` (the given atlas, not the maximal one): does every reader's chart-based definition agree on it? Bridge
  each reader's manifold, orientation, metric, curvature, geodesics, Jacobi fields and conjugate points. CAT(0) and
  focal-point readings: classify against scope document 358 (it says they are not included).
Classify every reading that no frozen statement covers as disclosed or undisclosed against the scope document.
