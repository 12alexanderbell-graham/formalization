# Blind reading brief: target O, O115 "Thompson's group F is nonamenable", O116 "A smooth three-torus diffeomorphism with simple Lebesgue spectrum" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, both families. You have NOT
seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `thompson/sources/thompson.tex` (sha256 prefix e6659fb0735aa00e); `torus/sources/torus.tex`
(dd17ef6640d2a4e9). All paths are under /home/claude/formalization/runs/2026-12-02T1628Z/O/. Each excerpt's first line
names the lines it copies. Do not list directories (no `ls`, no `find`), do not use wildcards or globs in any path,
do not open or print anything else in the repository (not even its configuration files) or under /tmp or
/home/claude/oai; no web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names:
search it with the Grep tool (a Bash `grep` may be refused). \cite, \Cref, \eqref, \ref, \label are references.
Macros: \R, \Z, \N, \C are ℝ, ℤ, ℕ, ℂ; \T is ℝ/ℤ; \ee(t) is exp(2πit); \1 an indicator.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T1628Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the two words `thompson`, `torus` (create the directory with `mkdir -p` of that exact path). One
Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every definition
written by you from the source (Mathlib's notions may be used where they say what the text says), and the claims as
`theorem reading… : … := sorry`, as literally as possible:
- O115 (thompson): Thompson's group F exactly as the first paragraph defines it (increasing piecewise linear
  homeomorphisms of [0, 1] with finitely many pieces, dyadic rational breakpoints, slopes in 2^ℤ; say how you write
  "piecewise linear with finitely many pieces" and the dyadic conditions, e.g. a finite list of breakpoints and
  slopes, or a predicate on functions ℝ → ℝ or on homeomorphisms of `Set.Icc 0 1`), with composition as the
  multiplication (hg = h ∘ g) and the group structure (say whether you build a `Group` instance on a subtype or a
  `Subgroup` of a Mathlib group such as `Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1` or `Equiv.Perm`); amenability of a
  discrete group as the text defines it (a linear functional on bounded real functions with M(1) = 1, positivity and
  left invariance M(g ↦ φ(hg)) = M(φ); say how you write ℓ^∞(G; ℝ), e.g. `BoundedContinuousFunction` on the
  discrete group or a subspace of `G → ℝ`, and say whether Mathlib has amenability and whether it matches); the
  Følner condition as a separate `def`. State as separate theorems: the main Theorem (F is not amenable), the
  abstract's sentences (Geoghegan's conjecture as a `def … : Prop` and that it holds), the negation of the Følner
  condition for F if you read the text as implying it, and that the forward Følner implication the text uses holds
  for every group (a theorem of the literature, state it as you read it).
- O116 (torus): 𝕋³ = (ℝ/ℤ)³ with normalized Lebesgue (Haar) measure μ; C^∞ diffeomorphisms of 𝕋³ (say how you write
  smoothness on the torus: Mathlib's `AddCircle`, `UnitAddTorus`, manifolds and `ContMDiff`, or periodic smooth maps
  of ℝ³ commuting with ℤ³-translations up to ℤ³; say which and why it means "C^∞ diffeomorphism of 𝕋³");
  volume-preserving; L²₀(𝕋³, μ) (complex square-integrable functions of integral zero; `MeasureTheory.Lp`); "real
  function f ∈ L²₀"; the orbit {f ∘ Tⁿ : n ∈ ℤ} as an orthonormal basis of L²₀ (say how: `Orthonormal` plus dense
  span, or `HilbertBasis`, inside the closed subspace of mean-zero functions; how Tⁿ for negative n is formed);
  ergodicity; the Koopman operator U_T g = g ∘ T on L²₀ and "unitarily equivalent to multiplication by w on
  L²(S¹, m)" (state it as you can: a unitary/linear isometric equivalence of L²₀ with L² of the circle conjugating
  U_T to multiplication by the coordinate). State as separate theorems: the Theorem's first sentence (existence of
  T and f with the orthonormal-basis property), "Consequently T is ergodic", the unitary-equivalence sentence, and
  the abstract's second sentence.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, ⊤/⊥ in extended quantities,
cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of non-differentiable maps
(0 then), almost-everywhere equality hidden by `Lp` classes) and say how. Write no decimals or fractions in a
`/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH &&
lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a
time). Reply with the two paths and a one-line summary each; do not commit.
