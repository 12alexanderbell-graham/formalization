# O62 referee: reader C's Corollary 1.3, universes (run 2026-12-19T1827Z)

Referee: a fresh Sonnet subagent, shown only `REFEREE_IN.md` (the source's abstract, Theorem 1.2 and Corollary 1.3 verbatim; reader C's reading and comment block verbatim; how Lean elaborates the universes of `reading_cor_1_3`; the corrected form C' = `reading_cor_1_3.{u, u}`). Its reply, verbatim:

1. Reader C's Corollary is not a faithful reading, because the two universes decouple. In the source, C is one absolute constant that works for every complex Hilbert space. The Corollary then applies that same C to any H, so hypothesis and conclusion range over the same class of spaces. Reader C's comment 3 says the same: "K, H, A are all in one universe u". As Lean elaborates it, though, `hC : UniformCommutatorConst.{u_1} C` and the conclusion at `Type u_2` are independent. Three cases follow:
   - u_1 = u_2: the claim matches the source.
   - u_1 < u_2: the hypothesis only says the estimate holds for small spaces, yet the conclusion is claimed for larger H. That is strictly more than the source claims. It is an unproved transfer of the commutator estimate across universes that the source never asserts. Since the theorem is universally quantified over both levels, it includes these instances.
   - u_1 > u_2: the hypothesis is stronger and the conclusion weaker than the source's, so the claim is less.

   The elaborated statement is therefore not the same as the source's. It is stronger in some instances and weaker in others, and it contradicts the reader's own stated intent.

2. C' (`hC : UniformCommutatorConst.{u} C`, conclusion over `Type u`) is faithful. I checked the supporting definitions against the source.
   - `IsUnitalVN` is the bicommutant characterisation P'' = P with 1 ∈ P. This is the standard von Neumann algebra definition, and the "1 ∈ P" part is automatic for a `StarSubalgebra`.
   - `gP` is the supremum of ‖Ya − aY‖ over a ∈ P with ‖a‖ ≤ 1, as in the source. The set is nonempty and bounded by 2‖Y‖, so `sSup` takes no junk value.
   - `diagAmp`, `matAct` and `opNormH` implement Y^(h), the action of M_h(P), and the ℓ² operator norm on K^h. The commutator is Y^(h)X − XY^(h), as in the source.
   - `alphaM` is the supremum of ‖(1−e)Te‖ over self-adjoint idempotents e in the commutant of M, as in the source.
   - `Metric.infDist T M ≤ 2 * C * alphaM M T` matches dist(T, M) ≤ 2C α_M(T).
   - Taking C as a hypothesis satisfying `UniformCommutatorConst` is equivalent in strength to "the constant from Theorem 1.2". A negative or zero C cannot satisfy the hypothesis, so no sign condition is needed.

   I found no remaining defect. Restricting to one universe is the usual way to formalize "every Hilbert space" and is not a defect.

3. C: defect; C': faithful

Orchestrator's notes (not the referee's): (a) "a zero C cannot satisfy the hypothesis" is not quite right (C = 0 would satisfy it if every g_P-weighted commutator vanished, which fails on B(ℂ²)); it does not affect the verdict, since the closure takes C as given. (b) The corrected reading C' is closed outright by `TargetO.KadisonBCCor.closure_C_cor_1_3 : type_of% @ReaderC.reading_cor_1_3.{u, u}` (`runs/2026-12-17T0427Z/O/kadison/ClosureBC.lean`, module `Closure.KadisonBCCor` on line O-kadison), replayed in 49978223473 (PASSED: match, standard axioms, nanoda, leanchecker 4/4), a run created after the module was added.
