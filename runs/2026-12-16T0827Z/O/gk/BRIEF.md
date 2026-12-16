# Closure writer brief: O171 Gross–Kuz'min, reader B ⇒ frozen (run 2026-12-16T0827Z)

Goal: one Lean file `runs/2026-12-16T0827Z/O/gk/GKConverse.lean` (module `Closure.PadicGKConverse`) proving

```lean
theorem gross_kuzmin_of_B (hr : type_of% @ReaderPadicB.reading_gross_kuzmin) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog
```

with standard axioms only (no `sorry`, `axiom`, `native_decide`). Imports: `Mathlib`, `Readings.PadicB`,
`ComparatorChallenges.PadicLogarithms`, `Closure.PadicLogBridge` (prebuilt oleans in `/home/claude/w7`).

Sources (read them): frozen statement `/home/claude/ext/oai/lean/ComparatorChallenges/PadicLogarithms.lean` lines
84-110; reader B `runs/2026-12-16T0427Z/O/padic/B/reading.lean` (`Induces`, `IsPUnit`, `SpPlaces`, `localNormLog`,
`reading_gross_kuzmin`); `runs/2026-12-16T0427Z/O/padic/closure/LogBridge.lean` (`TargetO.PadicLog.logB_eq_log`:
reader B's `logp p = PadicComplex.log`; check the namespace there); stub notes
`runs/2026-12-16T0427Z/O/padic/closure/RegulatorsWIP.lean`. You may read OpenAI's library under
`/home/claude/ext/oai/lean/OAI` for ideas (e.g. p-unit lemmas) but the file may import only the modules above.

Plan (the converse needs no rationality theorem: B's span equality forces every vector into ℚ_p):
1. Places: `SpPlaces p F` and `PrimeAbove F p` are the same subtype; B's `Induces σ v` is the frozen condition with
   the iff flipped. Frozen `∑ᶠ σ, if cond then log (σ u) else 0` = B's `localNormLog` (finite sum over the finite
   type `F →+* ℂ_[p]`; `logp = PadicComplex.log`).
2. For a B-p-unit u, `localNormLog u` lies in B's span, so it equals `algebraMap ∘ z_u` with `∑ᶠ z_u = 0`; then the
   frozen `logNorm u` (an `epsilon`) satisfies its spec and, `algebraMap ℚ_[p] ℂ_[p]` being injective, equals `z_u`.
3. p-units: `u ∈ (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ` (as elements of F) iff B's `IsPUnit u` (valuation 1 at every
   v with p ∉ v). (⇒) elements of the adjoin have valuation ≤ 1 at such v (p is a unit there), apply to u and u⁻¹.
   (⇐) for large n, p^n u and p^n u⁻¹ have valuation ≤ 1 at every v (at v | p use v(p) < 1), hence lie in 𝓞 F
   (search Mathlib for `mem_integers_of_valuation_le_one` or the `HeightOneSpectrum` integrality criterion), so
   u = p^{-n}·(p^n u) ∈ adjoin, same for u⁻¹.
4. Conclude: the injective ℚ_p-linear map `x ↦ algebraMap ∘ x` sends the frozen span onto B's span, which is
   `{algebraMap ∘ z | ∑ z = 0}`; so x is in the frozen span iff ∑ᶠ x = 0.

Compile: `cd /home/claude/formalization && flock /tmp/pinlean.lock scripts/external/mk_module.sh /home/claude/w7
Closure.PadicGKConverse <absolute path of your file>` (prints errors, exit code and axioms; add
`#print axioms TargetO.PadicGK.gross_kuzmin_of_B` at the end; each compile takes minutes, use a timeout ≥ 20 min).
Wait until `/home/claude/w7/Closure/PadicLogBridge.olean` exists before the first compile (it is being built).
Work in `namespace TargetO.PadicGK`. If a step turns out false as stated, stop and say which and why. Time budget:
about 75 minutes; if not finished, leave the file compiling with `sorry` only in named lemmas and say exactly what
remains. Do not git commit. Reply: file path, compile result, axioms line, and what remains if anything.
