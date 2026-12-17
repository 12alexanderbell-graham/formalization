# O125 Corollary 1.2, reader A: closed from OpenAI's frozen statement (run 2026-12-17T1827Z, fork)

**Result.** `CorA.closure_A_reading_cor_1_2 : type_of% @ReaderA.reading_cor_1_2` is proved from the frozen
`OAI.ScalarConductivity.main_nonuniqueness` (through `ConductivityClosure.frozen_reps`), with **no named facts**,
compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b, `/home/claude/pin` from `scripts/external/pin_env.sh`,
OpenAI clone at 3344da5) and also under this repository's Lean 4.35.0 / Mathlib. Reader A's Corollary 1.2 was
classed CLOSABLE by the 2026-12-12 adjudication (`runs/2026-12-12T0628Z/adjudication/O125.md`, estimate
1500-2500 lines); it took 1,271 lines. **Reader C's `reading_cor1_2` is not closed** (see "Left").

`#print axioms` at the pin (`Axioms.lean`):

```
'GlueA.sameDtoN_of_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
'BallA.goodOn_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'ScaleA.goodOn_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CorA.closure_A_reading_cor_1_2' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

The `sorryAx` of the last line is the frozen challenge's own `sorry` (`main_nonuniqueness`), which the replay
replaces with OpenAI's proof, exactly as for the existing O125 closures (`closure_A_reading_thm_1_1` shows the
same list). **Control (AXCHECK):** in a scratch copy where the challenge's `sorry` was replaced by
`axiom frozenAx : MainStatement`, the whole chain recompiled at the pin and the last line read
`[propext, Classical.choice, Quot.sound, OAI.ScalarConductivity.frozenAx]`: the frozen theorem is the only
non-standard dependency.

Binding local check (the repository's tool, at the pin, exit 0, these four lines printed):
`PIN=/home/claude/pin scripts/external/compile_closure.sh /home/claude/ext/oai/lean <scratch> Readings.conductivity=runs/2026-12-03T0028Z/O/conductivity/closure/Readings.lean Conductivity Closure.Conductivity=runs/2026-12-03T0028Z/O/conductivity/closure/Closure.lean Closure.ConductivityMollify=runs/2026-12-03T0228Z/density/Mollify.lean Closure.ConductivityDensity=runs/2026-12-03T0228Z/density/Density.lean Closure.ConductivityGlueA=… (the nine modules below, in table order) -- runs/2026-12-17T1827Z/O/conductivity/Axioms.lean`.
Only warnings (deprecated `push_neg`, unused variables). The CI replay has not run.

No file of this folder contains `sorry`, `axiom` or `native_decide`.

## Files (module names as they must appear on the manifest line, all under `Closure.`)

| file | module | content |
|---|---|---|
| `GlueA.lean` | `Closure.ConductivityGlueA` | test functions on `U`, IBP, L² limit of `∫ f g`, restriction of `H¹(Ω)` to `B ⊆ Ω`, **zero extension `H¹₀(B) → H¹₀(Ω)`** (`isH10_indicator`) |
| `GlueA2.lean` | `Closure.ConductivityGlueA2` | `H¹`, `H¹₀` closed under `+`, `-`; `H¹₀` contains `0`; energy integrable and linear |
| `GlueA3.lean` | `Closure.ConductivityGlueA3` | `GoodOn B γ γ'` (local partner with same trace and equal energy pairings) and **`sameDtoN_of_glue`** (notes 3-5 of the adjudication: replace `u₀` by its partner on each ball; `∫ γ'|∇(u₁-ũ)|² = 0`; no Poincaré, no trace) |
| `BallA.lean` | `Closure.ConductivityBallA` | compact smooth jets closed under `+`, `•` (so frozen `H10` = sequential closure of test jets), reader pairs of `L²` jets |
| `BallA2.lean` | `Closure.ConductivityBallA2` | weak gradient of an `L²` limit of test functions; **`goodOn_ball`**: two frozen conductivities with the same frozen `Λ` give `GoodOn Ω₃` (existence of the partner from the frozen `IsDirichletToNeumann`, `DensityBridge` proved) |
| `Scale.lean` | `Closure.ConductivityScale` | the affine map `x ↦ s•x + c`: image measure, change of variables in integrals and `eLpNorm`, test functions, `fderiv`/`gradient` of compositions |
| `Scale2.lean` | `Closure.ConductivityScale2` | transport of reader A's `H¹`, `H¹₀`, energies, and **`goodOn_comp`** (`GoodOn V` → `GoodOn (P⁻¹' V)`) |
| `CorA.lean` | `Closure.ConductivityCorA` | `goodOn_congr` (only values on `B` matter), `P a ρ` with `P⁻¹' B(0,3) = B(a,ρ)` |
| `CorA2.lean` | `Closure.ConductivityCorA2` | `c ≤ 1 ≤ C` (adjudication note 1), the glued conductivities `γ_ε = 1 + Σᵢ 1_{Bᵢ}(Γ_{εᵢ}∘Pᵢ - 1)`, and **`closure_A_reading_cor_1_2`** (Theorem 1.1 at the same constants, as in `ConductivityDensity.closure_A_reading_thm_1_1`) |
| `Axioms.lean` | (check file) | `#print axioms` and the type check `example : type_of% @ReaderA.reading_cor_1_2 := …` |

Proposed manifest addition (O-conductivity line, `validation/external_replays.txt`), after the existing
`Closure.ConductivityLipschitz=…` entry, in this order:
`Closure.ConductivityGlueA=runs/2026-12-17T1827Z/O/conductivity/GlueA.lean Closure.ConductivityGlueA2=…/GlueA2.lean Closure.ConductivityGlueA3=…/GlueA3.lean Closure.ConductivityBallA=…/BallA.lean Closure.ConductivityBallA2=…/BallA2.lean Closure.ConductivityScale=…/Scale.lean Closure.ConductivityScale2=…/Scale2.lean Closure.ConductivityCorA=…/CorA.lean Closure.ConductivityCorA2=…/CorA2.lean`
(not applied by this fork: it edits nothing outside this folder and dispatches nothing).

## Notes on fidelity

* Nothing about Ω beyond `IsOpen` (from reader A's `IsLipschitzDomain`) is used; the Lipschitz hypothesis,
  boundedness and connectedness are not needed (adjudication note 6).
* The local pieces use the frozen `γ₀, γ₁` themselves (not the modified representatives), composed with
  `Pᵢ x = (3/ρᵢ)(x − aᵢ)`; `γ_ε = 1` pointwise off the balls, as reader A's statement requires.
* The constants of `LocalizedConclusion` are the frozen `c, C`, the same as in `MainConclusion` (reader A's
  reading "with `c`, `C` the constants of Theorem 1.1").

## Left

* **Reader C `ReaderC.reading_cor1_2`: not attempted (time).** Exact route: translate reader C's notions
  into reader A's on an arbitrary open `Ω` and reuse `sameDtoN_of_glue`, `goodOn_ball`, `goodOn_comp`:
  `IsH1Grad Ω u g` ↔ `IsH1 Ω u (toLp ∘ g)` (coordinates), `IsH10` with `∫ (φ−w)² + Σ(∂φ−g)² → 0` ↔ reader A's two
  `eLpNorm` limits, `IsWeakSol` (tests against test functions only) → reader A's `IsWeakSolution` (extend to
  `H¹₀` by `tendsto_integral_mul`: `γ G ∈ L²`), then `SameDN` from `SameDtoN`. `Measurable (γ ε)` holds
  (`hγm` in `CorA2.lean`); `Function.Injective γ` follows from the positive-measure clause; `c ≤ C` from
  `c < C`.
* Reader B stays UNDISCLOSED/not CLOSABLE as adjudicated (it quantifies over every pair satisfying `Thm11At`).
* CI replay of the O-conductivity line with these modules: not run (the main run decides).
