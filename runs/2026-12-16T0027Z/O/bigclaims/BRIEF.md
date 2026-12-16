# Blind reading brief: target O, families 382–385 (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not Mathlib's own statements of these conjectures (do not open or use
`Mathlib/NumberTheory/FLT/`, Mathlib's `RiemannHypothesis`, `FermatLastTheorem` or `FermatLastTheoremFor`
definitions, or any file whose name contains `Schanuel`, `abc`, `Beal`). Read only this brief and
`sources/excerpts.tex` in this folder (verbatim excerpts; its first lines name the files, sha256 prefixes and line
ranges). You may read Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for
names of general notions (number fields, ideals and their norms, `riemannZeta`, `DirichletCharacter`,
`DirichletCharacter.IsPrimitive`, `LSeries`, `AlgebraicIndependent`, `IntermediateField.adjoin`,
`Algebra.trdeg`/`IsTranscendenceBasis`, `Complex.exp`, `Nat.Coprime`, `Nat.primeFactors`, `MeromorphicAt`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0027Z/O/bigclaims/<your letter>/reading.lean`,
inside `namespace ReaderBig<your letter>` (`ReaderBigA`, `ReaderBigB`, `ReaderBigC`), with every definition the claims
need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_beal`: Beal's conjecture as the Beal paper's Theorem `thm:beal` states it (positive integers x, y, z;
   integer exponents i, j, k ≥ 3; some prime divides all three).
2. `reading_flt`: Fermat's Last Theorem as family 385's index paragraph and scope section state it ("x^n + y^n = z^n
   has no positive integer solutions for any integer n ≥ 3"). Write it yourself; do not use Mathlib's definition.
3. `reading_abc_uniform`: the abc conjecture in the form "for every real ε > 0 there is K_ε with
   c ≤ K_ε · rad(abc)^{1+ε} for all coprime positive integers a, b, c with a + b = c" (abc paper, introduction;
   family 383). Define `rad` yourself.
4. `reading_abc_finite`: the form "for every real ε > 0 only finitely many such triples have c > rad(abc)^{1+ε}"
   (the standard equivalent form; write it, it need not be in the excerpt literally).
5. `reading_abc_quality`: "for every real ε > 0 only finitely many such triples have quality
   log c / log rad(abc) > 1 + ε".
6. `reading_abc_explicit`: Main Theorem `thm:abc` of the abc paper, the explicit bound
   c ≤ max{tow₆(10¹⁵N), rad(abc)^{1+ε}} with N = 1 + ⌈1/ε⌉, tow₀(t) = t, tow_{j+1}(t) = 2^{tow_j(t)}.
7. `reading_schanuel`: Theorem `sc` of the Schanuel paper: for every m and z ∈ ℂ^m,
   trdeg_ℚ ℚ(z₁,…,z_m, e^{z₁},…,e^{z_m}) ≥ rk_ℚ z (dimension of the ℚ-span of the entries).
8. `reading_schanuel_classical`: the form in the Schanuel paper's abstract and family 382's index paragraph: if
   z₁,…,z_m are linearly independent over ℚ, then at least m of z₁,…,z_m, e^{z₁},…,e^{z_m} are algebraically
   independent over ℚ.
9. `reading_e_pi`: e and π are algebraically independent (over ℚ).
10. `reading_erh`: Theorem `r:main` of the ERH paper: for every number field K, every zero of ζ_K(s) in the strip
    0 < Re s < 1 lies on Re s = 1/2. ζ_K is the function given for Re s > 1 by the sum over nonzero integral ideals
    of N𝔞^{-s} "extended meromorphically to the plane". You must say in Lean what "ζ_K(s)" means at a point of the
    critical strip, where the series diverges. Read Mathlib for what exists; if Mathlib has no continuation of ζ_K,
    choose how to state the claim (e.g. quantify over every meromorphic function on ℂ that agrees with the series
    on Re s > 1, or assert existence of one with the property, or another form) and say why your choice neither
    weakens nor trivializes the claim (watch junk values: Mathlib's `LSeries` and `tsum` are 0 where the series
    does not converge; a function only analytic on part of the plane is not unique; "zero" of a meromorphic
    function at a pole; K's universe and how "every number field" is quantified).
11. `reading_rh`: the classical Riemann hypothesis, the case K = ℚ ("every zero of ζ(s) in the strip 0 < Re s < 1
    has real part 1/2"), using Mathlib's `riemannZeta` (say what Mathlib's value means where the Dirichlet series
    diverges and at s = 1).
12. `reading_grh`: the generalized Riemann hypothesis for primitive Dirichlet characters (family 384's scope
    section; "the same holds for Dirichlet L-functions"): for every primitive Dirichlet character χ, every zero of
    L(χ, s) in 0 < Re s < 1 has real part 1/2. Say which L-function object you use and its value off the region
    of convergence; say how you treat the trivial character (modulus 1) and its pole at s = 1.

Definitions you must fix and justify: rad (rad 1 = 1), coprimality (pairwise or gcd of the triple; equivalent here?),
the real power `rad^{1+ε}` (ℝ, `Real.rpow`), the quality (what if rad = 1), "finitely many triples" (as a `Set` of
triples), transcendence degree (which Mathlib notion; cardinal-valued or ℕ-valued; what happens when it is infinite),
rk_ℚ z (`Module.finrank ℚ (Submodule.span ℚ (Set.range z))`?), number field (which typeclasses; universe), the
nonzero integral ideals and their absolute norm, the continuation of ζ_K, "zero in the strip". For each choice, say
whether it could make the claim easier than the source means (junk values: ℕ subtraction, x/0 = 0, `Real.log 0`,
`rpow` of 0, `tsum` of a non-summable family, a cardinal `trdeg` that is 0 by convention, `finrank` of an infinite
dimensional space being 0) and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes; if `/home/claude/pin` is not ready yet
(no `.lake/packages/mathlib/.lake/build`), wait a few minutes and retry). Reply with the file path, one line per
theorem, and one line each saying how ζ_K, the transcendence degree and rad are built.
