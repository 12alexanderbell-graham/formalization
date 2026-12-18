# Blind reading brief: target O, family O21 (OpenAI release, "A classification of finite Euclidean Ramsey configurations"): the quadratic-independence sufficient condition

Committed before any reader runs (run 2026-12-18T1027Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
Why: the family's 12 earlier readings (Classification and consequences (i)-(iii), run 2026-11-27T0628Z) are all closed
on CI; one claim of the same excerpt was never read: the sentence "Another sufficient condition is that evaluation at
the points of a spherical set gives independent functionals on the space of quadratic polynomials" (lines 109-111).

You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release). Read only this brief and `sources/introduction_lines1-116.tex` in this folder (verbatim TeX lines
1-116 of the paper's introduction; the earlier copy is `runs/2026-11-27T0628Z/O/ramsey/sources/`). `\R` is the reals.
No other file of this repository except Mathlib's source (`/home/claude/ext/pin/.lake/packages/mathlib`, the Mathlib
of OpenAI's pin) for names; no web.

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-18T1027Z/O/ramseyquad/<your letter>/reading.lean`,
inside `namespace ReaderQ<your letter>` (`ReaderQA`, `ReaderQB`, `ReaderQC`), with every definition the claim needs
written by you from the source (Ramsey from lines 3-8; spherical; "the space of quadratic polynomials" on ℝ^d;
"evaluation at the points gives independent functionals"), and the claim as `theorem reading_quadratic : … := sorry`,
as literally as possible:

1. Lines 109-111: every finite (nonempty?) spherical set A ⊂ ℝ^d such that the evaluation functionals at the points of A
   are linearly independent on the space of real polynomials of degree at most two in d variables is Ramsey.

Say in comments which space "quadratic polynomials" means (degree ≤ 2, or homogeneous of degree 2; real coefficients;
as `MvPolynomial (Fin d) ℝ` with `totalDegree ≤ 2`, as a `Submodule`, or another model, and why), what "independent
functionals" means (linear independence of the family of evaluation maps restricted to that space), whether the set is
given as a `Set`, a `Finset` or an injective enumeration `Fin s → ℝ^d`, which Euclidean space you use
(`EuclideanSpace ℝ (Fin d)`), whether you require nonemptiness or d ≥ 1, and the Ramsey definition (colourings
`ℝ^D → Fin r`, congruent copies as maps preserving every pairwise distance on A). Lines 111-112 say this applies to
every nonempty set of at most five points on a circle: do not formalize that consequence (it is already read); you may
note whether your statement makes it a special case.

In a comment block below the code: every ambiguity and your choice. Avoid junk values (ℕ subtraction, division by
zero, `sSup` of empty or unbounded sets, `Set.ncard` of infinite sets: say what each returns in the bad case).
Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/ext/pin && export PATH=$HOME/.elan/bin:$PATH && timeout 900 lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorem). Reply with the file path, one line per theorem, and one line on how the
quadratic polynomial space and independence are modelled.
