# O83 flat-jet corollary: closure plan (run 2026-12-18T0027Z)

Readings committed alone (52e1e0bb): A (Opus) `ReaderA.reading_flatJet`, B (Sonnet) `ReaderB.readingFlatJet`
(+ `readingTheoremA`), C (Haiku) `ReaderC.reading_cor_flat_jet` (+ `reading_theoremA`, `reading_abstract_first_sentence`).
All three read the corollary as one existence theorem: a C^∞ positive definite metric on (-1,1)² with no C^∞
isometric immersion of any open U ∋ 0, U ⊆ square, and every partial derivative of every order of g_ij − δ_ij zero
at 0. Differences: ∂^α is `iteratedFDeriv` on coordinate directions (A: α : Fin 2 → ℕ; C: ℕ × ℕ) or iterated
one-variable `deriv` of slices (B); A and C add injectivity of dF to the immersion (implied by positive
definiteness, so their non-immersion clause is weaker, B's stronger); A and C state the embedding clause too.

Reader defect, a Lean fact: C's `reading_abstract_first_sentence` drops the abstract's "yet no neighbourhood …
admits a smooth isometric immersion" and is satisfied by the Euclidean metric (`referee/CTrivial.lean`,
`C_abstract_trivial`, standard axioms). A and B read the abstract as the corollary.

The frozen `exists_local_metric_without_local_immersion` is existential in g and says nothing about the jet, so
the closure uses OpenAI's own construction (allowed: kernel-checked outside proofs may be imported; only the
closure's type must equal the reading's). Pieces OpenAI's library already proves (pin 3344da5, all under
`OAI/Geometry/IsometricImmersion/`):
- `counterexampleMetric = assembledPatchMetric initialAssemblyMetric selectedPatchTensor`
  = `warpedMetric (prescribedFactor initialCurvature) + assembledPatchTensor selectedPatchTensor`
  (`Assembly/FinalMetric.lean`, `Metrics/PatchTensorRestriction.lean:16`, `Assembly/InitialAssemblyMetric.lean:14`,
  `Curvature/PrescribedCurvature.lean:106`, `Metrics/WarpedMetric.lean:15`: diag(1, f²)).
- `counterexampleMetric_smoothPositive` (on `square`), `counterexampleMetric_no_local_isometric_immersion`
  (`IsometricOn` with `fderiv`, any open U ⊆ square ∋ 0, F : Coord → Ambient): Theorem A in fderiv form.
- `assembledPatchTensor_all_jets_zero_at_origin` (needs `selectedPatchTensor_small`): every iteratedFDeriv of the
  tensor at 0 is 0.
- `initialCurvature_all_jets_zero` (`Curvature/InitialCurvature.lean:67`): K₀ flat at 0.
- `prescribedFactor_initial` (f(0,y) = 1, ∂_X f(0,y) = 0), `prescribedFactor_secondPartial` (∂_X² f = −K f on the
  square), smoothness via `prescribedCurvatureMetric_smoothPositiveOn`.

To write (estimate 500-900 lines, at OpenAI's pin; `PIN=/home/claude/pin_oai` style env from `pin_env.sh`):
1. Jet lemma: f smooth near 0, f(0,y) = 1, ∂_X f(0,y) = 0, ∂_X² f = −K f near 0, K flat at 0 ⇒ every
   iteratedFDeriv of f − 1 at 0 is 0. Route: ‖Dⁿ(K f)(0)‖ ≤ Σ C·‖Dⁱ K(0)‖·‖Dⁿ⁻ⁱ f(0)‖ = 0
   (`norm_iteratedFDeriv_mul_le`), so every jet of ∂_X² f vanishes at 0; with the two initial lines, induct on the
   number of X-directions in a coordinate direction tuple (symmetry of iteratedFDeriv of a C^∞ map). Then f² − 1.
2. Bridges: `Coord = Fin 2 → ℝ` ↔ the readers' `ℝ × ℝ` (a linear isometric-enough equivalence; inner products of
   fderivs transport through it), `IsometricOn`'s `v ⬝ᵥ (g p *ᵥ w)` ↔ the readers' components g_ij, positive
   definiteness ↔ the readers' quadratic form, B's iterated slice `deriv` ↔ iteratedFDeriv on coordinate
   directions (or prove B's directly from smoothness: slice derivatives of a function flat at 0 … needs the jet in
   a neighbourhood of the slice only at 0, so go through iteratedFDeriv).
3. Closures `A_flat`, `B_flat`, `C_flat` of type `type_of% @Reader?.…`, compiled at the pin, `#print axioms`
   (standard three, no `sorry` from the challenge since OpenAI's proofs are imported, not the challenge),
   manifest line on O-isometric (solution module must import the library modules used), replay.
