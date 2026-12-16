# Closure writer brief 2: O171 Gross–Kuz'min, frozen ⇒ reader B (run 2026-12-16T0827Z)

Goal: one Lean file `runs/2026-12-16T0827Z/O/gk/GKForward.lean` (module `Closure.PadicGKForward`) proving

```lean
theorem gross_kuzmin_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicB.reading_gross_kuzmin
```

standard axioms only. Imports allowed: `Mathlib`, `Readings.PadicB`, `ComparatorChallenges.PadicLogarithms`,
`Closure.PadicLogBridge`, `Closure.PadicGKConverse` (the converse, done: reuse its lemmas: `frozen_sum_eq`, the
p-unit identification, the injective map `L`), and OpenAI's place modules
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`, `.Value`, `.Padic` (they do not clash with the challenge's names;
OpenAI's `PadicLogarithms.Log.*` modules DO clash: copy any proof you need from them instead of importing). All
oleans are prebuilt in `/home/claude/w7`.

The missing piece is rationality: for u ≠ 0 in F and v above p,
`∑_{σ : F →+* ℂ_p inducing v} log σ(u) ∈ range (algebraMap ℚ_[p] ℂ_[p])`, where `log` is the challenge's
`PadicComplex.log` (equal to reader B's `logp`, `TargetO.PadicLog.logB_eq_log p`). OpenAI's own proof (read it):
`/home/claude/ext/oai/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Consequences/GrossKuzmin.lean` lines
33-43 (`NormLog.sum_fiber`): the local norm `Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u)` is, by
`Algebra.norm_eq_prod_embeddings` and `PPlace.extensionEquiv` (`Arith/Place/Padic.lean` ~185-200), the product of
σ(u) over the fiber of `PPlace.ofHom p`; then log of a product of nonzero elements is the sum of logs
(`log_prod`: in `LogBridge.lean` or OpenAI's `Log/Basic.lean`, copy it if needed) and log of a ℚ_p element is
`algebraMap (Padic.log ·)` (`log_algebraMap`, copy from OpenAI's `Log/*.lean` against the challenge's `log` if the
bridge lacks it). You also need: the fiber `{σ | PPlace.ofHom p σ = w}` equals `{σ | Induces σ v}` when w and v are
the same prime (compare `PPlace.abv_ofHom` with the condition ‖σ a‖ < 1 ↔ a ∈ v; `FinPlace.abv_lt_one_iff`).

Then: every frozen `logNorm u` satisfies its epsilon spec, so `L (logNorm u) = localNormLog u` for every p-unit;
B's span = `L` (frozen span) = `L {x | ∑ x = 0}` = `{algebraMap ∘ z | ∑ z = 0}`.

Compile: `cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh /home/claude/w7
Closure.PadicGKForward <absolute path>`; end the file with `#print axioms TargetO.PadicGK.gross_kuzmin_closes_B`.
Work in `namespace TargetO.PadicGK`. If a step is false as stated, stop and say which and why. Budget about 90
minutes; if unfinished, leave the file compiling with `sorry` only in named lemmas and say exactly what remains.
Do not git commit. Reply: file path, compile result, axioms line, what remains.
