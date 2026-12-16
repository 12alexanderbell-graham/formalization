# Blind reading brief, round 9: target O, family 382 (curve periods: irrationality exponent, polynomial and simultaneous approximation, the subspace theorem with curve-period coefficients) (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T1227Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`CurvePeriod`, `PiPolynomial`, `PiApproximation`, `Subspace`, `Transcendence` outside Mathlib). Read only this brief
and `sources/excerpts.tex` in this folder (verbatim excerpts of OpenAI's index and scope document; its first lines
name the files, sha256 prefixes and line ranges; the links in it point to files you must not open). The claims are
the fourth paragraph of the scope section ("Let $F$ be the field generated ...") and the five table rows under it
that name these results. You may read Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of
OpenAI's pin) for names of general notions (`algebraicClosure`, `IntermediateField.adjoin`, `Algebra.Smooth`,
`KaehlerDifferential` (`Ω[A⁄R]`), `Module.rankAtStalk`, `intervalIntegral`, `deriv`, `ContDiffOn`, `Path`,
`Irrational`, `Transcendental`, `Polynomial.supNorm`, `NumberField.InfinitePlace`, `IsDedekindDomain.HeightOneSpectrum`,
`PadicAlgCl`, `Submodule`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T1227Z/O/curveperiods/<your letter>/reading.lean`,
inside `namespace ReaderCurve<your letter>` (`ReaderCurveA`, `ReaderCurveB`, `ReaderCurveC`), with every definition
the claims need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_irrationality_exponent`: every irrational real element of F has irrationality exponent two.
2. `reading_polynomial_approximation`: for a transcendental real x in F and every d ≥ 1, the minimum of |P(x)| over
   nonzero integer polynomials of degree at most d and coefficient height at most H is H^{-d+o(1)} as H → ∞.
3. `reading_simultaneous_approximation`: for a transcendental real x in F and every d ≥ 1, the least simultaneous
   error in approximating qx, …, qx^d by integers with 1 ≤ q ≤ H is H^{-1/d+o(1)}.
4. `reading_subspace_integer`: the subspace theorem for integer vectors, with the linear forms at the infinite place
   having coefficients in F and the linear forms at the selected finitely many primes having algebraic coefficients.
5. `reading_subspace_projective`: the subspace theorem for projective points over a number field, with coefficients in
   F at the infinite places and algebraic coefficients at the selected finite places.

Definitions you must fix and justify:
- ℚ̄ inside ℂ (`algebraicClosure ℚ ℂ` or `{z | IsAlgebraic ℚ z}`: say why the same set).
- "smooth affine curve over ℚ̄" (as a ℚ̄-algebra smooth of relative dimension one, or as a zero set in ℂⁿ of
  polynomials with ℚ̄ coefficients with a Jacobian condition, or otherwise: say which, and why it is the same class of
  curves, including disconnected ones and curves with several components or punctures); a "path" on it (continuous,
  piecewise C¹ or smooth: say which and whether the choice changes F); "algebraic endpoints" (the endpoints are
  ℚ̄-points of the curve).
- "iterated integrals along paths": the forms integrated (algebraic one-forms on the curve, e.g. finite sums f dg with
  f, g regular functions), the iterated integral of a word of forms (the order convention, and the empty word = 1),
  and "the field generated over ℚ̄" (`IntermediateField.adjoin`). Say whether your F could be larger or smaller than
  the source's and why not.
- irrationality exponent (a supremum of exponents with infinitely many good rational approximations: say over which
  set, coprime or not, with which junk value of the supremum, and why the claim cannot become easier through it).
- coefficient height (maximum absolute value of the coefficients), "minimum" (is it attained? is the set nonempty?),
  "least simultaneous error" (minimum over q of the maximum over the d coordinates of the distance to the nearest
  integer, or something else), and o(1) (lower and upper bounds with every ε > 0 for all large H, or an `IsLittleO`
  of logarithms: say why your form is the sentence's; H real or natural).
- the subspace theorem in each form: what the linear forms are (linearly independent, how many, coefficients in which
  field at which place), the absolute values at the finite places (the p-adic absolute value on ℂ_p or `PadicAlgCl p`,
  normalized how), the product inequality and its exponent (ε > 0, the height or the norm of the point), the
  conclusion (finitely many proper subspaces, over ℚ or K, containing every solution), and for number fields the
  normalization of the absolute values (local degrees over [K:ℚ]) and of the height. Say which standard statement
  (Schmidt, Schlickewei, Evertse) your reading follows and why it is the one the sentence names.

For each choice say whether it could make the claim easier than the source means and why it does not. Do not
weaken a claim to make it provable; these are statements, not proofs.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source. No `opaque`, no `axiom`: every notion is a definition.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes). Reply with the file path and one line per
theorem.
