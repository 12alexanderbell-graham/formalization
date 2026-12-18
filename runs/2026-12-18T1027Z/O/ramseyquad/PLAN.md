# O21 quadratic-independence claim: frozen statement read after the readings were committed (run 2026-12-18T1027Z)

Readings A (Opus), B (Sonnet), C (Haiku) committed alone (e32e2b91). All three agree: a nonempty `Finset` A in
`EuclideanSpace ℝ (Fin d)`, any d, spherical (centre, radius, R = 0 allowed), with the evaluation functionals
`p ↦ p(a)` on `MvPolynomial.restrictTotalDegree (Fin d) ℝ 2` linearly independent over ℝ (indexed by the points of A),
is Ramsey (A and C include nonemptiness in `IsRamsey`/as hypothesis; B states the Ramsey body on the coerced `Set`).
`closure/Readings.lean` concatenates them (code unchanged).

Frozen (`lib_probe.sh -p` on the O-ramsey-quad build of 50287357849):

    OAI.EuclideanRamsey.spherical_quadraticIndependent_ramsey_all : ∀ {s d} (a : Fin s → Space d),
      Function.Injective a → affineSpan ℝ (Set.range a) = ⊤ → (∃ c r, ∀ i, dist (a i) c = r) →
      LinearIndependent (Coeff a) (fun i q => augmented a i q.1 * augmented a i q.2) → Ramsey a

Differences a closure must bridge (no disagreement among readers; all are reader ⇒ frozen directions):
1. **Affine span.** The frozen theorem needs full affine span; the readings allow any A. Bridge: carry A by an affine
   isometry onto a full-span representative in ℝ^k (k = affine dimension), Ramsey pulls back along a map preserving
   distances on A (`body_transfer`, `runs/2026-12-18T1027Z/O/ramsey/CircleAC.lean`), sphericity is preserved (the centre
   projects to the span), and ℝ-independence of evaluation on degree ≤ 2 polynomials is preserved (pullback of a degree
   ≤ 2 polynomial along an affine map has degree ≤ 2, and the restriction map is onto).
2. **Field.** The frozen independence is over the coordinate field `Coeff a` ⊆ ℝ; ℝ-independence of vectors with
   entries in F implies F-independence (an F-relation is an ℝ-relation).
3. **Functionals vs vectors.** The frozen family is the vector of products of augmented coordinates over all ordered
   pairs (α, β) of `Option (Fin d)` (or `Fin (d+1)`: read `augmented`); the readers' family is evaluation functionals.
   A relation ∑ cᵢ (augmented products of aᵢ) = 0 gives ∑ cᵢ evalᵢ = 0 on every monomial of degree ≤ 2, hence on the
   submodule (it is spanned by monomials of degree ≤ 2: `restrictTotalDegree` basis).
Size estimate: 2 and 3 about 100 lines; 1 several hundred (or fewer if the readings' d is first reduced by a
`LinearIsometryEquiv` from the affine span's direction, as `CircleAC.lean` does for a plane). Line O-ramsey-quad has
no closure yet; add `Readings.RamseyQuad=runs/2026-12-18T1027Z/O/ramseyquad/closure/Readings.lean` with the closure.
