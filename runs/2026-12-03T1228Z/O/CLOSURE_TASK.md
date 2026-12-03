# Closure task (target O, run 2026-12-03T1228Z), one family per writer

Same protocol as `runs/2026-12-02T2028Z/O/CLOSURE_TASK.md` (read it once for the rules (a), (b), (c), the
junk-value list and the reply format), with this run's paths: readings concatenated in
`runs/2026-12-03T1228Z/O/<family>/closure/Readings.lean` (namespaces ReaderA/B/C, each reader's file verbatim inside a
`section Wrap<letter>`; the concatenation compiles), frozen statements
`/home/claude/ext/oai/lean/ComparatorChallenges/<Name>.lean` and OpenAI's scope document
`/home/claude/ext/oai/lean/docs/<NNN>.md` (read them only; nothing else under /home/claude/ext/oai; no reviews, forums,
blogs or web pages).

Write `runs/2026-12-03T1228Z/O/<family>/closure/Closure.lean` (more files only if needed, e.g. one per challenge when two
challenges declare the same names), importing `Readings.<family>` and `ComparatorChallenges.<Name>`. Compile:
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_<family> \
     Readings.<family>=runs/2026-12-03T1228Z/O/<family>/closure/Readings.lean <ChallengeName> [<ChallengeName> ...] \
     -- runs/2026-12-03T1228Z/O/<family>/closure/Closure.lean
A compile is green only if the script prints no `FAILED:` line. After the first compile, iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_<family> lean -DautoImplicit=false <file>
Before replying, compile once more at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b), with your own scratch dir:
  PIN=/home/claude/ext/pin scripts/external/compile_closure.sh /home/claude/ext/oai/lean \
     /home/claude/formalization/.lake/clpin_<family> Readings.<family>=… <ChallengeName> … -- <closure files>
and fix what fails there (the replay compiles at the pin). Portable idioms: prefer long-standing lemma names;
`first | exact <new form> | exact <old form>`; end `first` branches with `done`. Use your own scratch folder for helper
files (writers share the machine: never write into another family's folders). Two other writers compile at the same
time on few cores and little memory: run one `lean` at a time yourself. Do not commit. Time box: about 60 minutes of
work; a bridge that would take longer is recorded under (c) with the exact missing fact (state it as a named Prop in
the closure and prove the reading modulo it, so the next run can attack it). Smoothness is `ContDiff ℝ ∞`; `⊤` is
analytic.

Families of this batch: `talagrand` (challenges `TalagrandExpectationThreshold`, `TalagrandDiscreteConvexity`, scope
document 175), `percolation` (`CriticalZ3`, `CriticalPercolation`, 213), `diskmax` (`SignedFiniteBand`, `DiskMaximal`,
085). Reading theorems that restate a frozen theorem's own content come first; readings with a different model need
bridge lemmas: try them, and where the bridge is long, prove the cheapest direction the reading needs before giving up.
Where a reading's definitions could be vacuous or degenerate, say so and prove it if you can. Also attack the frozen
statements themselves, as an auditor, and prove what you find:
- talagrand: `q`, `qf` are `sSup` of the feasible sets: prove each set nonempty (0 is feasible when ∅ ∉ F) and bounded
  above, so no junk; is `F ≠ Finset.univ` for a nonempty increasing family equivalent to ∅ ∉ F (the paper's "proper")?
  Is `FractionalCover` the printed ⟨g⟩ with g : 2^X → [0,1] (powerset sum over S ⊆ H), with weight allowed on ∅? A
  reader who writes the maxima with `IsGreatest`: prove the max is attained (closedness) or close the reading through
  the feasible sets. The sentence after thm:main (every fractional cover at r gives an integral cover at r/(25·512⁴))
  needs attainment or monotonicity of `Small` in p: prove what is needed. Convexity: `familyMeasure` is the Bernoulli
  product measure (sum over D of p^|s|(1−p)^{N−|s|}); `exceptional` with k = 2^75 tuples allowing repetition; strict vs
  non-strict at 1 − 1/k. Corollaries cor:two-unions / cor:two-union and the positive-selector consequence: no frozen
  statement? (they use Li's theorem, an outside input; classify against scope document 175, which does not mention
  them; but first check whether a reading follows from the two frozen theorems after all, e.g. the selector
  consequence from the convexity theorem by Markov's inequality).
- percolation: `bondCritical`, `siteCritical` are `sInf` over p ∈ [0,1] with positive probability: prove the set
  nonempty (p = 1: everything open, the product of Dirac masses) so the value is not the junk 0; `parameter` clamps p
  to [0,1]; outer measure on possibly non-measurable events (a null outer measure is stronger, not weaker). Is
  `Bond = Vertex × Fin 3` with `(x, i)` the edge {x, x + e_i} a bijection onto nearest-neighbour edges? Site: does
  `SiteConnected` require x open (zero-length path), as printed? `CriticalPercolation`: what is
  `ProbabilityTheory.setBernoulli Set.univ p` (each bond retained independently with probability p)? The frozen
  `criticalProbability` is an `sInf` in `unitInterval` (sInf ∅ = 1, then `hpc` is false: harmless); `Aut` preserves
  bond multiplicities (multigraph automorphisms): bridge a reader's simple-graph automorphism group (E = edge set);
  `LocallyFinite` counts bonds. The "|C_x| = ∞ has probability 0 for every x" form follows from `percolates` null by
  monotonicity. Cor:lattices (every d ≥ 2) needs p_c(ℤ^d) < 1 to apply the frozen theorem: a Peierls bound is a named
  bridge if not done (try d = 2 embedding monotonicity at least in words); d = 3 is `CriticalZ3` directly (bond, and
  check the two critical points agree with the BondGraph form if a reader uses it). Joint gluing (thm:joint-gluing) and
  the continuity consequence θ(p) → 0 as p ↓ p_c: no frozen statement? classify against scope document 213; the
  continuity consequence is derived in the paper in a few lines from the theorem (finite-box events, continuity in p):
  try it or name the bridge.
- diskmax: `maximal` is an `ENNReal` `iSup` over r > 0 of lintegral averages of |f|; `maximalReal` is its `toReal`, and
  the frozen statement asserts finiteness a.e. first, so no junk. `HasWeakGradient` uses Bochner integrals: show they
  are genuine (integrable products) for the functions involved, or show where a junk 0 could enter (e.g. a test
  function times a merely locally integrable G). The frozen W^{1,1} hypothesis is `Integrable f`, `Integrable g`,
  `HasWeakGradient f g` with g quantified: is that the paper's W^{1,1}(ℝ²) and is the bound independent of the
  representative? `signedBand` is an `sSup` over the image of `Icc a b`: bounded above for smooth compactly supported f
  (prove it, else junk); b = 2^m·a covers "b/a a power of two, including one" (m = 0). Weak gradients are unique a.e.:
  a reader who writes "every weak gradient G satisfies the bound" vs the frozen "∃ G": bridge by uniqueness (named
  bridge if long). Is the frozen statement non-vacuous (f = 0: Mf = 0, G = 0)? Cor:bv-input (BV inputs, perimeter):
  scope document 085 says a BV extension is outside: disclosed. The Lipschitz/compact-support sentence for S_{a,b}: no
  frozen statement? classify.
Classify every reading that no frozen statement covers as disclosed or undisclosed against the scope document.
