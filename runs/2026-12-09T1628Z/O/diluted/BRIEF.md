# Blind reading brief: target O, family 221 "The Mézard–Parisi formula for diluted spin glasses" (OpenAI release)

Committed before any reader runs (run 2026-12-09T1628Z). Readers A (Opus), B (Sonnet), C (Haiku), each alone.
You have NOT seen, and must not look for, any Lean formalization of this claim (not in this repository, not in
OpenAI's release). Read only this brief and `sources/excerpts.tex` in this folder (verbatim TeX: the abstract,
main.tex lines 54-61, and the whole of section 2 "The model and the variational principle", sections/model.tex
lines 1-140, which ends with the theorem labelled `main:theorem`; its first line names the files, sha256 prefixes and line
ranges). Macros: `\E` expectation, `\P` probability, `\R` the reals, `\Pois` Poisson, `\cB` is 𝓑 (the functional
B_r), `\mathscr F_d` a σ-field, `\eps` ε. No other file of this repository except Mathlib's source
(`/home/claude/pin/.lake/packages/mathlib`, the Mathlib of OpenAI's pin) for names; no web.

This is the statistical physics of diluted spin glasses: an even-arity p-spin Ising model with a Poisson(αN) number
of random interactions θ_k on uniformly chosen spin tuples and random external fields h_i, its pressure
F_N = (1/N) E log Z_N, and the Panchenko–Talagrand hierarchical cavity functional 𝓑_r(ζ, m) built from nested
laws ζ ∈ 𝓜_{r+1} and conditional power means T_d. Write ONE Lean 4 file, `import Mathlib` only, at
`runs/2026-12-09T1628Z/O/diluted/<your letter>/reading.lean`, inside `namespace ReaderD<your letter>`
(`ReaderDA`, `ReaderDB`, `ReaderDC`), with every definition the claim needs written by you from the source, and the
claim as `theorem reading_main : … := sorry`, as literally as possible:

1. Theorem `main:theorem`: under the hypotheses labelled `model:integrability` through `model:positivity`, the thermodynamic
   limit of F_N exists and lim_{N→∞} F_N = inf_{r ≥ 0} Φ_r. Say whether your statement asserts that the limit and
   the infimum are finite real numbers, and why.

Definitions you must fix and justify from the source:
- The model data: p, α, the random interaction θ on {−1,1}^p, the field h, B(θ) = max_s |θ(s)|; how you represent
  "a random real function θ", "a real random variable h" and their laws; the hypotheses `model:integrability`, `model:factorization`, `model:positivity`, including what
  "there exists a representation e^θ = a(1 + b ∏ f_ℓ(s_ℓ))" quantifies over (where a, b, f live, and what is
  independent of what), the a.s. strict bound, and "E[(−b)^n] ≥ 0 interpreted as finite real expectations".
- H_N, Z_N and F_N: M_N ~ Poisson(αN), the independent uniform indices i_{ℓ,k} ∈ [N] sampled with replacement, the
  independent copies θ_k and h_i; what F_N is for N = 0 (if your statement needs it).
- q_x, C_θ, U_θ (`model:edge`, `model:site-message`); 𝓜_1 = 𝓟(ℝ), 𝓜_{j+1} = 𝓟(𝓜_j) with the weak topology and its Borel σ-field; the
  sampling chain (`model:chain`) for each message label; the labels used in V_s and V_e; k ~ Poisson(αp); V_s and V_e
  (`model:vs`, `model:ve`); the σ-fields 𝓕_d and the operators T_d (`model:power-means`), "only auxiliary messages are integrated"; 𝓑_r and
  Φ_r (`model:functional`), over which ζ and which m (0 < m_1 < … < m_r < 1); the r = 0 convention.
- inf_{r≥0} Φ_r and each Φ_r: say what your infimum returns on an empty or unbounded-below set, whether either can
  happen here, and why.

In a comment block below the code: every ambiguity and your choice (the sign convention of H_N and of the pressure,
Poisson parameter, indices with replacement, the joint law of θ with its representation, the type of the
hierarchy levels and their measurable structure, the order in which the T_d nest and which exponent is outermost,
what is held fixed in each conditional expectation, finiteness of 𝓑_r (`model:trial-bounds`), the convergence notion and whether the
limit is over all N or N ≥ 1). Avoid junk values (ℕ subtraction, division by zero, `sSup`/`sInf`/`⨅` of possibly
empty or unbounded sets, `ENNReal` truncated subtraction, `Real.log 0`, Bochner integrals of non-integrable or
non-measurable functions, which Mathlib sets to 0, `rpow` of negative bases: say what each returns in the bad case).
Parenthesize every integral, `∫⁻`, `⨆` or `⨅` that is followed by `+` or `-` terms: their body extends to the right
past `+` and `-`. Check names and arities in Mathlib's source.

Check the file compiles: `cd /home/claude/pin && export PATH=$HOME/.elan/bin:$PATH && flock <lockfile> lake env lean -DautoImplicit=false <absolute path of your file>`
(`<lockfile>` is given in your task message; `sorry` only in the claim theorems; use a timeout of at least 10
minutes). Reply with the file path, one line per theorem, and one line saying how the hierarchy 𝓜_j, the
operators T_d and F_N are built.
