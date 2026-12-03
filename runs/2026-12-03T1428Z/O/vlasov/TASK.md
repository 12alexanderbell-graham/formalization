# Prover task (run 2026-12-03T1428Z, target O, family O142 `vlasov`): coordinate-transport bridges

Run 2026-12-03T0828Z closed reader B's existence reading of OpenAI's relativistic Vlasov–Maxwell theorem and left
readers A and C modulo named coordinate-transport Props. Prove them.

Files to read (read only): the closure `runs/2026-12-03T0828Z/O/vlasov/closure/Closure.lean` (its module doc lists
every link; the named Props are `TransportA_exist` (~line 503), `TransportA_back` (~511), `TransportC_exist` (~564);
the helper transports `fT`, `ET`, `solT`, `datumT`, `eL`, `admissible_T`, `integral_eL`, `fT_smooth`, `ET_smooth`,
`fT_support` are already proved there), the readings `runs/2026-12-03T0828Z/O/vlasov/closure/Readings.lean`
(namespaces `ReaderA.Vlasov`, `ReaderC`), the frozen challenge `/home/claude/ext/oai/lean/ComparatorChallenges/VlasovMaxwell.lean`
and OpenAI's scope document `/home/claude/ext/oai/lean/docs/362.md`. Nothing else under /home/claude/ext/oai; no web,
reviews, forums or blogs.

Order: `TransportA_exist`, then `TransportC_exist` (same kind), then `TransportA_back`. Each: the transported frozen
classical solution satisfies the reader's equations, written with `fderivWithin` on slabs `[0,T) × ℝ³ (× ℝ³)` or
`{t ≥ 0}` in `V3 = Fin 3 → ℝ` coordinates (sup norm), versus the frozen one-sided time derivative `derivWithin (Ici 0)`
and full spatial `fderiv` in `EuclideanSpace ℝ (Fin 3)`. Tools: the chain rule through the linear equivalence `eL`
(`ContinuousLinearEquiv` composition lemmas for `fderiv`/`fderivWithin`), `UniqueDiffOn` of the slabs
(`uniqueDiffOn_convex` with nonempty interior), `HasDerivWithinAt.mono`, components of `fderiv` via
`ContinuousLinearMap.apply`, change of variables for `ρ` and `j` (`integral_eL` is done for `ρ`), `L²` continuity under
a measure-preserving linear equivalence, `contDiffOn_of_locally_contDiffOn` for the converse. Smoothness is
`ContDiff ℝ ∞` (`⊤` is analytic in this Mathlib).

Write `runs/2026-12-03T1428Z/O/vlasov/Transport.lean`, `import Closure.Vlasov` (the 0828Z closure, built once into your
own scratch dir, see below), prove `theorem transportA_exist : VlasovClosure.TransportA_exist` etc. (check the closure's
namespace name), and then the readings modulo only what is left (`NonnegA` stays a hypothesis: positivity along
characteristics is a separate task): e.g. `closure_A_thm_global_of_nonneg (h : NonnegA) : type_of% @ReaderA.Vlasov.reading_thm_global`.

Compile (from /home/claude/formalization, `export PATH=$HOME/.elan/bin:$PATH`); build the closure and its imports once:

    scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_vlasovT \
      VlasovMaxwell Readings.vlasov=runs/2026-12-03T0828Z/O/vlasov/closure/Readings.lean \
      Closure.Vlasov=runs/2026-12-03T0828Z/O/vlasov/closure/Closure.lean -- runs/2026-12-03T1428Z/O/vlasov/Transport.lean

(the challenge name must come before the `Closure.X=` module; a compile is green only if no `FAILED:` line is printed).
Iterate faster with
    LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_vlasovT lean -DautoImplicit=false runs/2026-12-03T1428Z/O/vlasov/Transport.lean
Before replying compile once at OpenAI's pin: the same compile_closure command with `PIN=/home/claude/ext/pin` and
scratch dir `.lake/clpin_vlasovT`; fix what fails there (portable idioms: `first | exact <new> | exact <old>`, end
`first` branches with `done`).

Rules: no `sorry`, `axiom`, `native_decide` in the final file; `#print axioms` on each main theorem must show only
`propext`, `Classical.choice`, `Quot.sound` (reading theorems also the frozen theorem's own `sorryAx`). Two cores, 7 GB
shared with another Lean user: one `lean` process at a time, never `lake build`. Do not commit or push; write only in
`runs/2026-12-03T1428Z/O/vlasov/` and your `.lake/cl*_vlasovT` dirs. Search Mathlib with the Grep tool
(`/home/claude/formalization/.lake/packages/mathlib/Mathlib`), not Bash grep. A Prop you cannot close in the time box:
state the exact remaining fact as a smaller named Prop and prove the rest modulo it.

Time box: about 75 minutes. Reply with what is proved (names, file), `#print axioms`, what is open and the exact
missing fact, and the compile commands that pass (here and at the pin).
