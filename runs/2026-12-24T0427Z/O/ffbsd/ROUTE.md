# O176 FunctionFieldBSD: route after run 2026-12-24T0427Z

Continues `runs/2026-12-24T0227Z/O/ffbsd/ROUTE.md`. **Reader B's Ш claim is closed at universe 0**
(`curve/ShaB.lean`, `FFBSDShaB.reading_ffbsd_sha_B`, standard axioms; local coverage: `UNIVERSE-SPECIALIZED`).
Pieces P3, P4 (general part, i, ii, iii) all built; none is a named bridge any more.

Open, by size of what a DONE needs:

1. **CI**: coverage-only 51518183349 (O-ffbsd-b, all modules, at 172cfb83): expect `COVERAGE 0/3` with
   `UNIVERSE-SPECIALIZED FFBSDShaB.reading_ffbsd_sha_B` on `reading_ffbsd_sha`, every module standard axioms.
2. **Universe**: reader B states `CurveData.{u}`; OpenAI's `Base.k : Type`. Same open point as Tate reader B and
   ShaAV reader A (STATE step 3). A route: reader B's claim at universe `u` from universe 0 needs a change of universe
   for schemes (`ULift` of rings, `Spec` of `ULift`), not in Mathlib at the pin (`mathlib_concept.py universe Scheme`
   first).
3. **Reader A and reader C** of the Ш claim: reader A quantifies over an abstract `FunctionField Fq K` (needs a smooth
   projective curve model of `K`: not in Mathlib at the pin; search OpenAI's library with
   `ilean_decls.py <art> '.' '(?i)model|curveOf|ofFunctionField'` first); reader C's Ш was judged a DEFECT by the referee
   (K̄ instead of K^sep, brief-caused, run 0827Z).
4. **Rank and leading-term claims** (all readers): the L-function link (LIBRARY piece 1 of
   `runs/2026-12-23T0827Z/O/ffbsd/library/LIBRARY.md`: OpenAI's étale `H¹(A_{K̄_v}, ℚ_ℓ)` against the readers'
   `Hom(T_ℓ A, ℚ_ℓ)`), then regulator, Tamagawa, `ω`. The largest open piece of the row.

Reusable from this run for any outside library over function fields: `FFBSDCompl.theta` (Mathlib's completion of a
Dedekind domain's fraction field at a height-one prime into `AdicCompletion`), `FFBSDCurve.isProjective_of_isProper_of_isQuasiProjective`,
`FFBSDLStalk.act_val`/`EY`/`land` (any `AGp` over any field), `FFBSDLand.exists_conj`.

Searches done after the final records (`ilean_decls.py` on the O-ffbsd-b build of 51478651845, 05:45Z), for the next run:
`'(?i)(ofFunctionField|curveOf|smoothModel|modelOf|FunctionField.*(curve|model|Base))'` finds no construction of a curve
model from a function field in OpenAI's library (only `Base` and its places): reader A's Ш closure would need it built
(or a route through `Base` that avoids it). For piece 4: `Et.cohomQ` (`Deep.Et.Adic:613`), `Et.finite_cohomQ`
(`Deep.Et.FiniteCell:203`) and `Modularity.TateModule` (`Modularity.EC.Tate:21`, elliptic curves only) are the starting
points; read `Et.cohomQ` and look for its comparison with torsion points before sizing the link.
