# Closure writer brief 3: O171 Gross–Kuz'min, frozen ⇒ readers A and C (run 2026-12-16T0827Z)

Goal: one Lean file `runs/2026-12-16T0827Z/O/gk/GKAC.lean` (module `Closure.PadicGKAC`) proving

```lean
theorem gross_kuzmin_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicA.reading_gross_kuzmin
theorem gross_kuzmin_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicC.reading_gross_kuzmin
```

(and, if they come cheaply, the converses `gross_kuzmin_of_A`, `gross_kuzmin_of_C`), standard axioms only.
Imports allowed: `Mathlib`, `Readings.PadicA`, `Readings.PadicC`, `ComparatorChallenges.PadicLogarithms`,
`Closure.PadicLogBridge`, `Closure.PadicGKConverse`, `Closure.PadicGKForward`, OpenAI's
`OAI.NumberTheory.Transcendence.Arith.Place.{Defs,Value,Padic}` (never OpenAI's `PadicLogarithms.Log.*`: they clash).
All prebuilt in `/home/claude/w7`.

Already proved for reader B (read both files first; reuse every lemma): `runs/2026-12-16T0827Z/O/gk/GKConverse.lean`
(frozen sum = B's `localNormLog`, p-units `(Algebra.adjoin (𝓞 F) {(p:F)⁻¹})ˣ` ↔ B's valuation `IsPUnit`, the
injective map `L`) and `GKForward.lean` (rationality `localNormLog_rat`, `log_prod`, `ofHom_eq_iff_induces`,
`gross_kuzmin_closes_B`). Readers: `runs/2026-12-16T0427Z/O/padic/A/reading.lean` and `.../C/reading.lean`; the
log bridges for A's `logp` and C's `IsPadicLog` functions are in `runs/2026-12-16T0427Z/O/padic/closure/LogBridge.lean`
(`logA_eq_log`; reader C's functions agree with `PadicComplex.log` off 0: find the lemma). Notes on what differs:
`runs/2026-12-16T0427Z/O/padic/closure/RegulatorsWIP.lean`:
* A's p-units: `∃ n, IsIntegral (p^n u) ∧ IsIntegral (p^n u⁻¹)` style (read A's `IsPUnit`); C's `pUnitSet`.
* A's and C's places above p may be classes of embeddings under equal norms (`placeSetoid`) rather than
  `HeightOneSpectrum` primes: build the bijection with `PrimeAbove F p` (every prime above p is induced by some
  embedding into ℂ_p: OpenAI's `PPlace` machinery, `extensionEquiv` gives nonempty fibers; two embeddings induce the
  same prime iff their norms agree on F) and transport sums (`∑` / `∑ᶠ`) and spans along it.
* A's local norm: `logp (localNorm …)` with `localNorm` a product over embeddings (= sum of logs by `log_prod`,
  factors nonzero for u ≠ 0); note A's p-units are elements `{u : F // …}`, so u = 0 must be excluded by A's
  definition (check). C: `finprod`, same.
* A's and C's right-hand side: vectors with every entry in `range algebraMap` and sum 0: the same set as B's.

Compile each attempt: `cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh
/home/claude/w7 Closure.PadicGKAC <absolute path>`; end with `#print axioms` of each theorem. Namespace
`TargetO.PadicGK`. If a reading turns out not to follow (e.g. a reader's definition differs in a way that makes
the claim false or vacuous), stop on that reader and prove the defect if you can (a Lean counterexample), saying
why. Budget about 90 minutes; if unfinished, leave the file compiling with `sorry` only in named lemmas and say
exactly what remains. Do not git commit. Reply: file path, compile result, axioms lines, what remains.
