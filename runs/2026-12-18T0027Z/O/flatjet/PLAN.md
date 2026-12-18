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

## Started (run 2026-12-18T0027Z)
- `closure/FlatMul.lean` (general tool `TargetO.FlatJet.flat_mul`, compiled at OpenAI's pin, standard axioms): K flat at x,
  f smooth on an open s ∋ x ⇒ every iteratedFDeriv of K·f at x is 0 (Leibniz bound `norm_iteratedFDerivWithin_mul_le`).
- `closure/LineZero.lean` (general tool `TargetO.FlatJet.line_zero`, at the pin, standard axioms): g smooth on open s ∋ 0, g(t v) = 0 for t near 0 ⇒ Dⁿg(0)(v,…,v) = 0 (cases a ∈ {0, 1} of step (iii) below).
- Route for the jet lemma, with u = f − 1 (u = ∂₀u = 0 on the line X = 0, ∂₀²u = −K(u+1) on the square):
  (i) direction in the last slot: `iteratedFDeriv_succ_apply_right` + `ContinuousLinearMap.iteratedFDeriv_comp_left`
  (evaluation at v) give Dⁿ⁺¹h(x)(m, v) = Dⁿ(y ↦ fderiv h y v)(x)(m); (ii) symmetry of a C^∞ map's iterated derivative
  (`ContDiffWithinAt.iteratedFDerivWithin_comp_perm` at the pin) moves every e₀ to the end, so it suffices to show
  D^{a+b}u(0)(e₁^b, e₀^a) = 0; (iii) a ≥ 2: equals D^{a+b−2}(∂₀∂₀u)(0)(…), and ∂₀∂₀u = −K(u+1) near 0
  (`Filter.EventuallyEq.iteratedFDeriv`), flat by `flat_mul`; a ∈ {0, 1}: D^b g(0)(e₁^b) = iteratedDeriv b (t ↦ g(t e₁)) 0
  (`ContinuousLinearMap.iteratedFDeriv_comp_right` with t ↦ t e₁, `iteratedDeriv_eq_iteratedFDeriv`), and t ↦ g(t e₁)
  is 0 near 0 for g = u, ∂₀u; (iv) a multilinear map zero on all basis tuples is zero (`Basis.ext_multilinear`).
  Then f² − 1 = u(u + 2): flat by `flat_mul`.

**Gap found for step (ii) (run 2026-12-18T0027Z):** Mathlib at OpenAI's pin (d13f23b) has symmetry of the n-th
iterated derivative only for analytic maps (`ContDiffAt.iteratedFDeriv_comp_perm` needs `ContDiffAt 𝕜 ω`) and for
order 2 (`ContDiffAt.isSymmSndFDerivAt`, `minSmoothness ℝ 2 = 2`); OpenAI's library has no general version (grep
`comp_perm` in `OAI/`: none). Either prove symmetry of Dⁿ for C^∞ maps over ℝ by induction from second-order
symmetry (adjacent transpositions generate the symmetric group; estimate 150-300 lines; a general tool), or avoid it:
order the directions so that every e₀ is innermost via `iteratedFDeriv_succ_apply_right` repeatedly, which forces
the claim D^{a+b}u(0)(e₁^b, e₀^a) = 0 only for tuples already in that order, then still needs (iv) on arbitrary
tuples, which needs symmetry anyway. Plan on writing the symmetry tool first.
