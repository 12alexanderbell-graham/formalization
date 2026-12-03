# Prover task (auditor run 2026-12-03T2028Z, target O, family O140 `elasticity`): the two domain bridges

Run 2026-12-03T0628Z closed readers A and B of OpenAI's elasticity uniqueness theorem modulo named Props. Prove the
two geometric ones, `BridgeA_domain` and `BridgeB_domain`, in a new file `runs/2026-12-03T2028Z/O/elasticity/Domain.lean`
(`import Closure.Elasticity`), as `theorem bridgeA_domain : ClosureElasticity.BridgeA_domain` and
`theorem bridgeB_domain : ClosureElasticity.BridgeB_domain`.

**First, ten minutes: is each Prop true as stated?** (Working note of run 1628Z: a closure modulo a false Prop proves
nothing.) Check boundary points, degenerate cases, the sign conventions (`0 < e y 0` in the frozen chart; reader B has
`y 0 < 0` for Ω), and the smoothness classes (`(⊤ : ℕ∞)` coerced into `WithTop ℕ∞` is `∞`, i.e. C^∞; check that this is
what elaborates). If one is false, prove its negation instead (`theorem not_bridgeX_domain : ¬ …`) and say so.

Files to read (read only): the closure `runs/2026-12-03T0628Z/O/elasticity/closure/Closure.lean` (lines ~95-190: the
Props, `eB`), the readings `runs/2026-12-03T0628Z/O/elasticity/closure/Readings.lean` (`ReaderA.HasSmoothBoundary`,
`ReaderA.IsSmoothDomain` ~line 33-41; reader B's `SmoothBoundary`, `GoodDomain` ~line 250-265), and the frozen challenge
`/home/claude/ext/oai/lean/ComparatorChallenges/ElasticityUniqueness.lean` (`SmoothBoundary`, `Domain`, lines 20-33).
Nothing else under /home/claude/ext/oai; no web, reviews, forums or blogs.

Plans (our reading; check them):
* **B** (easier, do it first). Given reader B's chart at `eB x`: `φ, ψ` with `φ '' U = V`, `LeftInvOn ψ φ U`, both smooth
  on open `U`, `V`. Then `φ` is injective on `U`, `ψ` maps `V` into `U` and inverts `φ` there, so
  `(U, V, φ, ψ)` is an `OpenPartialHomeomorph` (continuity from `ContDiffOn`). Compose with `eB` on both sides and with
  the reflection of coordinate 0 (so that Ω goes to `0 < y 0`). `y ∈ Ω ↔ φ y 0 < 0` on `U` uses injectivity
  (`φ y ∈ V ∩ {y 0 < 0} = φ '' (Ω ∩ U)`), and `e x 0 = 0` uses `φ '' (frontier Ω ∩ U) = V ∩ {y 0 = 0}`; note
  `frontier (eB ⁻¹' Ω) = eB ⁻¹' frontier Ω` (homeomorphism).
* **A**. Reader A gives `r > 0`, a linear isometry `R`, a `C^∞` `g : ℝ × ℝ → ℝ` with
  `x ∈ Ω ↔ R (x - p) 2 < g (R (x - p) 0, R (x - p) 1)` on `ball p r`. Take the global diffeomorphism
  `e y = (g (w 0, w 1) - w 2, w 0, w 1)` with `w = R (y - p)` (a rigid motion followed by a shear; explicit inverse
  `z ↦ p + R.symm (z 1, z 2, g (z 1, z 2) - z 0)`), as a `Homeomorph`/`OpenPartialHomeomorph` of the whole space
  restricted to the open source `ball p r` (`OpenPartialHomeomorph.restrOpen` or build the structure directly).
  `e p 0 = g (0, 0)`: show `g (0, 0) = 0` from `p ∈ frontier Ω` (`Ω` open, so `p ∉ Ω` gives `g (0,0) ≤ 0`; `p` in the
  closure and continuity give `≥ 0`). The domain fields (open, connected, bounded) carry over unchanged.
  The frozen `X` is `EuclideanSpace ℝ (Fin 3)` and so is reader A's `E3`: check whether they are syntactically the same
  type (then no transport).

Compile (from /home/claude/formalization, `export PATH=$HOME/.elan/bin:$PATH`); build the closure once:

    scripts/external/compile_closure.sh /home/claude/ext/oai/lean /home/claude/formalization/.lake/cl_elastD \
      ElasticityUniqueness Readings.elasticity=runs/2026-12-03T0628Z/O/elasticity/closure/Readings.lean \
      Closure.Elasticity=runs/2026-12-03T0628Z/O/elasticity/closure/Closure.lean -- runs/2026-12-03T2028Z/O/elasticity/Domain.lean

(a compile is green only if no `FAILED:` line is printed). Iterate faster with
`LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_elastD lean -DautoImplicit=false runs/2026-12-03T2028Z/O/elasticity/Domain.lean`.
Before replying, compile once at OpenAI's pin if `/home/claude/ext/pin/lakefile.toml` (or `lakefile.lean`) exists: the
same compile_closure command prefixed with `PIN=/home/claude/ext/pin`, scratch dir `.lake/clpin_elastD`; fix what fails
there (portable idioms: `first | exact <new> | exact <old>`, end `first` branches with `done`).

Rules: no `sorry`, `axiom`, `native_decide`; `#print axioms` on each theorem must show only `propext`,
`Classical.choice`, `Quot.sound`. **Memory: two cores, 7 GB, shared with another Lean user in this machine: before every
`lean` or `compile_closure` run, wait until `pgrep -x lean` prints nothing (`while pgrep -x lean >/dev/null; do sleep 20; done`).**
Never `lake build`. Do not commit or push; write only in `runs/2026-12-03T2028Z/O/elasticity/` and your `.lake/cl*_elastD`
dirs. Search Mathlib with the Grep tool (`/home/claude/formalization/.lake/packages/mathlib/Mathlib`), not Bash grep.
A Prop you cannot close in the time box: state the exact remaining fact as a smaller named Prop, prove the rest modulo it.

Also state, at the end of the file, the readings modulo what is left:
`theorem closure_A_thm_main_of_DN (hB : ClosureElasticity.BridgeA_DN) : type_of% @ReaderA.reading_thm_main :=
ClosureElasticity.closure_A_thm_main bridgeA_domain hB` and the same for `closure_A_abstract`, `closure_B_main`,
`closure_B_abstract` (check the exact names and argument order in the closure).

Time box: about 90 minutes. Reply with: is each Prop true as stated (and why), what is proved (names, file),
`#print axioms`, what is open and the exact missing fact, and the compile commands that passed (here and at the pin).
