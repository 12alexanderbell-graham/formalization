# Blind reading brief, round 2: target O, family 382 (odd zeta values, multiple zeta values, four exponentials, logarithms) (OpenAI release updates of 2026-12-12 and 2026-12-14, rev d8a83e95f)

Committed before any reader runs (run 2026-12-16T0027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.

You have NOT seen, and must not look for, any Lean formalization of these claims: not in this repository, not in
OpenAI's release (`/home/claude/ext/` is off limits), not in any earlier reading of this repository (`runs/` other
than your own folder is off limits), not any existing Lean statement of these claims (no file whose name contains
`MultipleZeta`, `MZV`, `Hoffman`, `Zagier`, `FourExp`, `Schanuel`; Mathlib's `riemannZeta` itself may be used). Read only this brief and
`sources/excerpts.tex` in this folder (verbatim excerpts; its first lines name the files, sha256 prefixes and line
ranges). You may read Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for
names of general notions (number fields, ideals and their norms, `riemannZeta`, `DirichletCharacter`,
`DirichletCharacter.IsPrimitive`, `LSeries`, `AlgebraicIndependent`, `IntermediateField.adjoin`,
`Algebra.trdeg`/`IsTranscendenceBasis`, `Complex.exp`, `Nat.Coprime`, `Nat.primeFactors`, `MeromorphicAt`, …). No web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-16T0027Z/O/zeta/<your letter>/reading.lean`,
inside `namespace ReaderZeta<your letter>` (`ReaderZetaA`, `ReaderZetaB`, `ReaderZetaC`), with every definition the claims
need written by you from the source and from the standard meaning of the words, and each claim as
`theorem … : … := sorry`, as literally as possible:

1. `reading_pi_oddzeta`: Theorem `thm:headline`: π, ζ(3), ζ(5), ζ(7), … (all odd values from 3 on, as one infinite
   family) are algebraically independent over the algebraic numbers (say which field "the algebraic numbers" is in ℂ
   or ℝ and how algebraic independence over it is stated).
2. `reading_pi_oddzeta_rat`: the same over ℚ.
3. `reading_hoffman_basis`: Theorem `thm:hoffman` for E = ℚ and for E = the algebraic numbers: multiple zeta values
   ζ(n₁,…,n_r) as the excerpt defines them (admissible indices, the excerpt's ordering 0 < m₁ < ⋯ < m_r with n_r ≥ 2;
   empty index value 1); the family indexed by all words in {2, 3} (empty word included) is a basis of the E-span of
   all multiple zeta values (state "the E-algebra of multiple zeta values" as you judge best and say why).
4. `reading_hoffman_weight`: in each weight w, the Hoffman values of weight w are a basis of the E-span of all
   multiple zeta values of weight w (E = ℚ and E = algebraic numbers).
5. `reading_zagier`: Zagier's dimension formula over ℚ: d_w = dim_ℚ span{ζ(u) : u admissible of weight w} satisfies
   Σ d_w t^w = 1/(1 − t² − t³) (state it as a recurrence with initial values, or as coefficients, and say why
   equivalent).
6. `reading_four_exp`: Corollary `four`, second paragraph, first sentence: if each pair x₁, x₂ and y₁, y₂ in ℂ is
   linearly independent over ℚ, some e^{x_i y_j} is transcendental (over ℚ).
7. `reading_strong_four_exp`: the corollary's last sentence (Q̄-independence, the Q̄-span of 1 and all logarithms of
   algebraic numbers; say what "a logarithm of an algebraic number" is in ℂ).
8. `reading_logs_indep`: the corollary's first sentence (rationally independent logarithms of nonzero algebraic
   numbers are algebraically independent; over which field: read family 382's scope section).
9. `reading_pi_log_primes`: π and the real logarithms of all primes are algebraically independent.

Definitions you must fix and justify: the field of algebraic numbers inside ℂ (or ℝ) and algebraic independence over
it for an infinite family; ζ at odd integers (Mathlib's `riemannZeta` at a natural cast, or the series); multiple zeta
values (convergence; junk values of `tsum` on a non-summable family: only admissible indices may be summed), weight,
words in {2,3} as lists; "basis of the E-span" (`Basis`, or `LinearIndependent` plus span equality); d_w as `finrank`
(finite-dimensional? say why `finrank` of an infinite-dimensional space being 0 cannot make the claim easier);
"transcendental"; "logarithm of a nonzero algebraic number" (any complex logarithm, not only the principal one?).
For each choice say whether it could make the claim easier than the source means and why it does not.

In a comment block below the code: every ambiguity and your choice, and anything the source leaves open. Check names
and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock /tmp/pinlean.lock lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 15 minutes; if `/home/claude/pin` is not ready yet
(no `.lake/packages/mathlib/.lake/build`), wait a few minutes and retry). Reply with the file path, one line per
theorem, and one line each saying how the algebraic numbers, the multiple zeta values and d_w are built.
