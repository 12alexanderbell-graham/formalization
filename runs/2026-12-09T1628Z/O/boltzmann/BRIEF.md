# Blind reading brief: target O, family 363 "Nonuniqueness for the periodic hard-sphere Boltzmann equation" (OpenAI release)

Committed before any reader runs (run 2026-12-09T1628Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX: the abstract,
paper.tex lines 8-17; the introduction up to and including the theorem labelled `thm:main`, sections/01-introduction.tex
lines 1-75; and section 2 up to the end of the definition labelled `def:admissible` and the paragraph after it,
sections/02-framework.tex lines 1-96; its first line names the files, sha256 prefixes and line ranges). Macros: `\T` is
the torus 𝕋, `\R` the reals, `\dd` the differential d, `\ind` an indicator, `\D` is D_t = ∂_t + v·∇_x. No other
file of this repository except Mathlib's source (`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's
pin) for names; no web.

This is kinetic theory: the hard-sphere Boltzmann equation on 𝕋³ × ℝ³ with the collision operator Q = Q⁺ − Q⁻ in the
paper's normalization, renormalized ("admissible", entropy-class) global solutions in the sense of DiPerna–Lions as
the paper defines them, and a nonuniqueness theorem. Write ONE Lean 4 file, `import Mathlib` only, at
`runs/2026-12-09T1628Z/O/boltzmann/<your letter>/reading.lean`, inside `namespace ReaderBz<your letter>`
(`ReaderBzA`, `ReaderBzB`, `ReaderBzC`), with every definition the claim needs written by you from the source, and the
claim as `theorem reading_main : … := sorry`, as literally as possible:

1. The theorem labelled `thm:main`: there is a nonnegative F₀ on 𝕋³ × ℝ³ with bounded velocity support and
   ∫ F₀(1 + |v|² + |log F₀|) < ∞ for which the equation has two distinct global admissible solutions (in the sense of
   `def:admissible`) with initial datum F₀; on some common initial interval both are strongly continuous in L¹ and
   their collision gains and losses are integrable in space-time-velocity.

Definitions you must fix and justify from the source: the torus and its measure (volume one), the phase space Ω and
its measure; the collision geometry a, v', v'_* and the measure on S² ("ordinary area measure"); Q⁺, Q⁻ = F ν_F, ν_F;
M, G = F/M; ℋ_M and 𝒟 (the integrand's "lower-semicontinuous extended value when a factor vanishes", 0|log 0| = 0);
what a density F(t, x, v) is (a function? an L¹-valued map of time? measurability in which variables?); every clause
of `def:admissible`: (i) weak continuity in L¹ "against every bounded measurable test", F(0) = F₀, the bounds on bounded
intervals; (ii) the integrability of Q^±/(1 + G) and the renormalized weak formulation for every admissible β and every
smooth test φ periodic in x and compactly supported in [0, ∞) × ℝ³_v; (iii) local mass conservation (distributional,
with the initial density), conservation of total momentum, the energy inequality and the entropy inequality for every
t ≥ 0. Also: "distinct" (as what objects: almost everywhere? at some time?), "strongly continuous in L¹ on some common
initial interval", "collision gains and losses integrable in space-time-velocity" on that interval.

In a comment block below the code: every ambiguity and your choice (how functions on 𝕋³ are represented: periodic
functions on ℝ³ or functions on `AddCircle`/a quotient; how the velocity integrals inside Q are made sense of pointwise
or a.e.; which integrals are Lebesgue (`∫⁻`, ℝ≥0∞) and which Bochner; how the extended-valued 𝒟 and ℋ_M are
represented; the class of β and φ; whether time is ℝ≥0 or ℝ). Avoid junk values (ℕ subtraction, division by zero
(note G = F/M with M > 0), `Real.log 0` (say how F log F is handled where F = 0), Bochner integrals of non-integrable
or non-measurable functions, which Mathlib sets to 0, `ENNReal` truncated subtraction, `toReal` of ∞: say what each
returns in the bad case and why it cannot make your statement easier). Parenthesize every integral, `∫⁻`, `⨆` or `⨅`
that is followed by `+` or `-` terms: their body extends to the right past `+` and `-`. Check names and arities in
Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; use a timeout of at least 10
minutes). Reply with the file path, one line per theorem, and one line saying how the torus, the solution F, Q^± and
the admissibility clauses are built.
