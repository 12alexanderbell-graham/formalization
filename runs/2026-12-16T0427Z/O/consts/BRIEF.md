# Blind reading brief, round 3: target O, family 382 (classical constants: e^β and π, e+π and eπ, e^e, 2^e, odd zeta values, polynomial approximation at π) (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0427Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`ExpPi`, `ExpExp`, `ExponentialPowers`, `ZetaValues`, `PiPolynomial`, `PiApproximation`, `Schanuel`, `Transcendence`
outside Mathlib). Read only this brief and `sources/excerpts.tex` in this folder (verbatim excerpts; its first lines
name the files, sha256 prefixes and line ranges). You may read Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`,
the Mathlib of OpenAI's pin) for names of general notions (`Transcendental`, `AlgebraicIndependent`, `IsAlgebraic`,
`Irrational`, `riemannZeta`, `Real.exp`, `Complex.exp`, `Real.rpow`, `Polynomial.natDegree`, `Polynomial.coeff`,
`Asymptotics.IsLittleO`, `Filter.atTop`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0427Z/O/consts/<your letter>/reading.lean`,
inside `namespace ReaderConst<your letter>` (`ReaderConstA`, `ReaderConstB`, `ReaderConstC`), with every definition
the claims need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_exp_pi`: for every nonzero algebraic number β, the numbers e^β and π are algebraically independent
   (say over which field, and in which field β lives: ℂ or ℝ; "algebraic" over ℚ).
2. `reading_e_add_pi_e_mul_pi`: e+π and eπ are algebraically independent (over which field: say).
3. `reading_exp_exp`: e^e is transcendental (over ℚ).
4. `reading_two_pow_e`: 2^e is transcendental.
5. `reading_power_products`: every nontrivial integer-power product of e^e and 2^e is transcendental (say what
   "nontrivial integer-power product" is: exponents in ℤ, which pairs count as trivial).
6. `reading_zeta_odd_irrational`: every odd zeta value from ζ(3) onward is irrational.
7. `reading_zeta_three_transcendental`: ζ(3) is transcendental.
8. `reading_pi_polynomial`: the scope section's sentence on the minimum of |P(x)| over nonzero integer polynomials of
   degree at most d ≥ 1 and coefficient height at most H, for x = π: it is H^{-d+o(1)} (state, for every d ≥ 1,
   what "is H^{-d+o(1)}" means as H → ∞, with H real or natural: say which and why it does not matter).
9. `reading_pi_simultaneous`: the scope section's next sentence for x = π: the least simultaneous error in
   approximating qπ, …, qπ^d by integers with 1 ≤ q ≤ H is H^{-1/d+o(1)}.

Definitions you must fix and justify: e (`Real.exp 1`) and the powers e^β (complex β: `Complex.exp`), e^e, 2^e
(`Real.rpow` or `Complex.cpow`: say why the value is the intended one); algebraic independence of two numbers over a
field (`AlgebraicIndependent` on a pair, or "no nonzero polynomial in two variables vanishes": say which and why
equivalent); ζ at odd integers (Mathlib's `riemannZeta` at a natural cast, or the series Σ n^{-s}); "height" of an
integer polynomial (maximum absolute value of the coefficients); the minimum over a finite or infinite set (is the set
finite? is the minimum attained? a junk value of `sInf`/`iInf` on an empty or unbounded set must not make the claim
easier); "distance to the nearest integer" and "least simultaneous error" (minimum over q of the maximum over the d
coordinates, or something else: say which the sentence means); o(1) (both directions: a lower and an upper bound with
every ε > 0 for all large H, or `IsLittleO` of logarithms; say why your form is the sentence's). For each choice say
whether it could make the claim easier than the source means and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes; if `/home/claude/pin` is not ready yet
(no `.lake/packages/mathlib/.lake/build`), wait a few minutes and retry). Reply with the file path and one line per
theorem.
