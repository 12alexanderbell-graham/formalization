# Blind reading brief: target O, family 222 "Perceptron free energies" (OpenAI release, "The free energy of the spherical random perceptron")

Committed before any reader runs (run 2026-12-09T1228Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX lines 24-95 of the
paper: abstract, introduction, Theorem 1.1 `thm:main`; its first line names the file, sha256 prefix and line range).
Macros: `\E` is expectation, `\R` the reals, `\U` the set of trial functions defined in the text, `\mathbb P` above an
arrow is convergence in probability. No other file of this repository except Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names; no web.

This is probability and statistical physics: the spherical perceptron with M_N = ⌊αN⌋ standard Gaussian patterns,
bounded continuous single-pattern potential φ, pressure p_N, and a variational formula with a Brownian stochastic
control term V_f(m) and a spherical entropy S(m). Write ONE Lean 4 file, `import Mathlib` only, at
`runs/2026-12-09T1228Z/O/perceptron/<your letter>/reading.lean`, inside `namespace ReaderP<your letter>`
(`ReaderPA`, `ReaderPB`, `ReaderPC`), with every definition the claim needs written by you from the source, and the
claim as `theorem reading_main : … := sorry`, as literally as possible:

1. Theorem `thm:main`: for every α, β > 0 and every φ ∈ C_b(ℝ; ℝ), E p_N converges as N → ∞ to
   inf_{m ∈ 𝒰} {α V_{βφ}(m) + S(m)} =: 𝒫(α, β, φ), and p_N → 𝒫(α, β, φ) in probability. Say whether your statement
   asserts that 𝒫 is finite (a real number) and why.

Definitions you must fix and justify from the source: S_N and the uniform probability measure σ_N on it; the law of
the patterns; H_N; p_N (and what it is for N = 0 or when ⌊αN⌋ = 0); the class 𝒰 (nondecreasing measurable
m : [0,1] → [0,1]); D_m(t); the entropy S(m) as a nonnegative extended integral with 1/0 = +∞ (say how you avoid
truncated subtraction or junk values, and what S(m) is when the integrand is not integrable); the control value
V_f(m): standard Brownian motion with its usual filtration, progressively measurable real controls of finite expected
displayed cost, the supremum (say what your supremum returns on an empty or unbounded set, and whether the set can be
empty); "Trials of infinite entropy have value +∞" (how the infimum treats them, and the type the infimum lives in);
convergence in expectation and in probability. **Mathlib has Brownian motion only partially: decide how to model
"standard Brownian motion with its usual filtration"** (for instance a probability space with a process you require
to be a standard Brownian motion, or a construction), say in the comments exactly what you built or assumed, whether
the claim could change with another choice, and never assume what the theorem asserts.

In a comment block below the code: every ambiguity and your choice (the sphere radius √N and the normalization of
σ_N, Gaussian variance, ⌊αN⌋, the sign convention of p_N, the filtration (augmented? right-continuous?), the class of
controls, the cost "finite expected displayed cost", how +∞ and the infimum interact, whether the limit is over all
N or N ≥ 1). Avoid junk values (ℕ subtraction, division by zero, `sSup`/`sInf` of possibly empty or unbounded sets,
`ENNReal` truncated subtraction, `Real.log 0`, integrals of non-integrable functions, which Mathlib sets to 0: say
what each returns in the bad case). Parenthesize every integral, `∫⁻`, `⨆` or `⨅` that is followed by `+` or `-`
terms: their body extends to the right past `+` and `-`. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && lake env lean -DautoImplicit=false <absolute path of your file>`
(`sorry` only in the claim theorems; use a timeout of at least 10 minutes). Reply with the file path, one line per
theorem, and one line saying how Brownian motion, V_f and S are built.
