# O125 Corollary 1.2, reader C: closed from OpenAI's frozen statement (run 2026-12-17T2027Z)

**Result.** `CorC.closure_C_reading_cor1_2 : type_of% @ReaderC.reading_cor1_2`, proved from the frozen
`OAI.ScalarConductivity.main_nonuniqueness` (through `ConductivityClosure.frozen_reps` and run 1827Z's gluing),
no named facts, compiled at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b; `/home/claude/pin` from `pin_env.sh`,
OpenAI clone at 3344da5), after the O-conductivity line's fourteen modules were rebuilt with `compile_closure.sh`
(all exit 0). Two new modules, 415 lines. With reader A's (1827Z), O125's Lean coverage is 11/12 locally; the last
claim is reader B's `reading_cor12` (UNDISCLOSED, not closable from the frozen statement: adjudication 2026-12-12).

`#print axioms` at the pin (`Axioms.lean`, which also type-checks `example : type_of% @ReaderC.reading_cor1_2`):

```
'CorC.localized_open' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'CorC.sameDN_of_sameDtoN' depends on axioms: [propext, Classical.choice, Quot.sound]
'CorC.coord_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CorC.closure_C_reading_cor1_2' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

**Control (`SorryWalk.lean`):** a walk over every constant reachable from `closure_C_reading_cor1_2` (types and
values, theorems included) lists the constants whose own term mentions `sorryAx`: only
`OAI.ScalarConductivity.main_nonuniqueness`, the frozen challenge's `sorry` that the replay replaces with OpenAI's
proof. Positive twin in the same file: a planted `theorem ctlSorry : 1 = 2 := sorry` is found (a first version of the
walk read theorem values with `value?`, which returns nothing for theorems in Lean 4.34, and found nothing, not even
the planted one; fixed with `allowOpaque := true`). That file is a check, not a manifest module.

## Files (manifest order, after `Closure.ConductivityCorA2`)

| file | module | content |
|---|---|---|
| `CorC.lean` | `Closure.ConductivityCorC` | `localized_open`: 1827Z's gluing (second half of `CorA.closure_A_reading_cor_1_2`, proof unchanged) for any **open** `Ω`, exposing `Measurable (γ ε)` and `γ ε x = 1` at every point off the balls |
| `CorC2.lean` | `Closure.ConductivityCorC2` | reader C's notions from reader A's on any open `Ω`: coordinate weak gradient → directional (`isWeakGrad_of_C`), uniqueness of `L²` weak gradients (`coord_ae_eq`, Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), C's `H¹₀` → A's (`isH10_A_of_C`), C's weak solutions (tested on test functions) → A's (tested on `H¹₀`, by an `L²` limit; `γ g ∈ L²` since `γ` is bounded), **`sameDN_of_sameDtoN`**, and **`closure_C_reading_cor1_2`** (injectivity of `ε ↦ γ ε` from the positive-measure clause) |
| `Axioms.lean`, `SorryWalk.lean` | (check files) | axioms and the sorry-source walk with its planted control |

## Notes on fidelity

* Nothing about Ω beyond `IsOpen` (the first clause of reader C's `IsLipschitzDomain`) is used; boundedness,
  connectedness and the Lipschitz graph condition are not needed.
* Reader C's constants are existential per domain (`∃ c C, 0 < c ∧ c ≤ C`); the proof gives the frozen theorem's
  `c < C`, the same for every domain.
* Reader C's `IsBoundedConductivity` asks `Measurable γ` on all of ℝ³ (reader A only `AEStronglyMeasurable` on Ω),
  which is why `localized_open` exposes measurability rather than reusing reader A's closure as a black box.
