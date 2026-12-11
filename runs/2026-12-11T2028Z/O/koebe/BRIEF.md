# O100 closure round: writer brief (run 2026-12-11T2028Z, auditor)

Target O, family O100 (OpenAI's 6 October 2026 release, `github.com/openai/math` at 3344da59): Koebe's
circle-domain conjecture and "removable boundary ⇒ conformally rigid". Three blind readers (run
2026-12-02T0828Z) stated the two papers' Theorem 1.1 in Lean; this round proves each reading from OpenAI's
frozen statements (`ComparatorChallenges/KoebeCircleDomains.lean`, theorems `OAI.Problem047.koebe_circle_domain`
and `OAI.Problem047.removability_implies_rigidity`). The assembly `Koebe.lean` already derives all nine reading
claims from four bridge files; each writer fills ONE bridge file, replacing every `sorry`.

## Files (all in `runs/2026-12-11T2028Z/O/koebe/`)

- `KoebeIface.lean` (module `Closure.KoebeIface`): shared definitions `KoebeClosure.HolAtF`, `KoebeClosure.DiskForm`. Do not edit.
- `KoebeW1.lean` (module `Closure.KoebeW1`): `deriv_ne_zero_of_injOn` — injective holomorphic ⇒ nonzero derivative. Mathlib only.
- `KoebeW2.lean` (module `Closure.KoebeW2`): disks, Möbius maps, circle domains (frozen ↔ `DiskForm` ↔ each reader).
- `KoebeW3.lean` (module `Closure.KoebeW3`): `conformalEquivalence_of_holAtF` — a bijection of open `U` onto open `V`, holomorphic in the frozen charts at every point of `U`, is a frozen `IsConformalEquivalence` (nonzero derivative via W1's theorem, which you may use as stated; inverse `g` conformal on `V`, e.g. `g := Function.invFunOn f U`).
- `KoebeW4.lean` (module `Closure.KoebeW4`): readers' holomorphy/conformality ↔ the frozen charts.
- `Koebe.lean` (module `Closure.Koebe`): the assembly. Do not edit.
- Frozen challenge: `/home/claude/ext/oai/lean/ComparatorChallenges/KoebeCircleDomains.lean`. Readings (namespaces `ReaderA`, `ReaderB`, `ReaderC`): `runs/2026-12-02T0828Z/O/koebe/closure/Readings.lean`.

## Rules

- Do not change any theorem statement, name or argument of your file, nor any other file. Add helper lemmas
  freely, but ONLY inside `namespace KoebeClosure.W<n>` (your writer number), so the four files import together.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque` tricks. `#print axioms` of every stated
  theorem must show only `propext`, `Classical.choice`, `Quot.sound`.
- The binding check is OpenAI's own pin (Lean v4.34.1, Mathlib d13f23b). Elaborate your file there with

      /home/claude/ext/kcheck.sh runs/2026-12-11T2028Z/O/koebe/KoebeW<n>.lean

  (about 25 s; it puts the prebuilt challenge, readings, `Closure.KoebeIface` and the STUB versions of W1–W4 in
  `/home/claude/ext/kbpin_ref` on the path; read-only, shared, never write there). It prints errors and warnings;
  put `#print axioms` lines at the end of your file while working and remove them when done. A tool call stops at
  two minutes. The machine has 2 cores and 7 GB shared by four writers: run one Lean process at a time, never
  `lake build`, never a Mathlib build.
- Mathlib at the pin may lack lemmas newer Mathlib has; search the pin's sources under
  `/home/claude/ext/pin_oai/.lake/packages/mathlib/Mathlib` (grep), not memory.
- `autoImplicit` is false at the pin.
- Report at the end: done or not, each stated theorem's `#print axioms` output at the pin, line count, and any
  statement you believe is false (with the reason; do not weaken it).

## Notes per writer

- **W1.** Suggested route: `DifferentiableOn.analyticAt` on the open set; if `deriv f z = 0`, `g := f - f z` has finite
  `analyticOrderAt` (else `f` is constant near `z`, contradicting injectivity) `n ≥ 2`, so `g = (· - z)^n • h`
  with `h z ≠ 0`; a holomorphic `n`-th root `q` of `h` near `z` (`q w = c * exp (log (h w / h z) / n)`, `c^n = h z`);
  `ψ w := (w - z) * q w` has `ψ z = 0`, `ψ' z = q z ≠ 0`, so `ψ` maps every neighbourhood of `z` onto a
  neighbourhood of `0` (`HasStrictDerivAt.map_nhds_eq`); pick small `w ≠ 0` and `ω` a primitive `n`-th root of unity:
  preimages of `w` and `ω w` are distinct points of `U` where `f` takes the same value.
- **W2.** `IsRoundClosedDisk K` = image of the closed unit disk (in `OnePoint ℂ`) under the `GL (Fin 2) ℂ` action
  (`OnePoint.smul_some_eq_ite`, `OnePoint.smul_infty_eq_ite` in `Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean`;
  check them at the pin). → : case `g 1 0 = 0` (affine: a disk); else the pole `-g 1 1 / g 1 0` is outside, inside
  or on the unit circle (disk / exterior with `∞` / half-plane with `∞`). ← : exhibit matrices (`z ↦ r z + c`;
  `z ↦ c + r / z`; a Cayley-type map onto the half-plane). The readers' disks: A (`IsClosedRoundDisk`, uses
  `(z * conj u).re`), B (`innerDisk`, `outerDisk`, `halfPlane`), C (`ofC`, complement of `ofC (ball c r)`). Möbius:
  A's `mobius a b c d` and C's `mob a b c d` with `a d - b c ≠ 0` are the action of `!![a, b; c, d]`. Circle domains:
  frozen `∀ p ∈ Uᶜ, (∃ q, connectedComponentIn Uᶜ p = {q}) ∨ IsRoundClosedDisk (connectedComponentIn Uᶜ p)`
  against each reader's (C's `IsDomain` adds `Nonempty`, implied by `IsConnected`).
- **W3.** The heart: for `p ∈ U`, the local expression `φ_p z = chart (f p) (f (chartSymm p z))` is holomorphic on a
  neighbourhood of `chart p p` (from `HolAtF` at nearby points through the chart change `z ↦ z⁻¹`, holomorphic away
  from 0), injective there (f injective on `U`, the charts injective on their domains), so W1 gives a nonzero derivative.
  For the inverse at `q = f p`: `f` maps neighbourhoods of `p` onto neighbourhoods of `q` (strict derivative ≠ 0 in
  charts), which gives continuity of the inverse at `q`, then `HasDerivAt.of_local_left_inverse`.
- **W4.** Readers' charts: A's `chartAt'`/`coord`, B's `invChart`/`coord` (equal to the frozen `chartSymm`/`chart` as
  functions: check), C's `chartAt`/`coordOf`. B's `HolAt` and C's `IsConformalAt` do not state continuity: derive it
  from differentiability of the local expression and the chart-domain condition (B) or the eventual equality with a
  finite point (C). Frozen `IsConformalAt` gives `ContinuousAt` and `HasDerivAt … d (chart p p)` with `d ≠ 0`.
