# Blind reading brief: target O, O135 "Bounded recovery for modular spectral averages", O136 "A counterexample to integer-degree harmonic dimension comparison", O137 "A counterexample to the Monge ansatz for the three-marginal Coulomb cost" (OpenAI release; scope documents 290, 361, 373)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `bicentral/sources/bicentral.tex` (sha256 prefix 6de5724c86589aee); `harmonicdim/sources/harmonicdim.tex`
(7b8dc8d759086ad6); `coulomb/sources/coulomb.tex` (b829fffac4ec817e). All paths are under
/home/claude/formalization/runs/2026-12-03T0628Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0628Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `bicentral`, `harmonicdim`, `coulomb` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O135 (bicentral): a von Neumann algebra M acting on a complex Hilbert space H with a faithful normal state φ, given
  in standard form by a unit vector ξ that is cyclic and separating for M (say how you write cyclic, separating,
  faithful, normal, and whether you take φ(a) = ⟨aξ, ξ⟩); the modular operator Δ and D = log Δ, U_t = e^{itD}, the
  modular conjugation J (Mathlib has no unbounded self-adjoint operators or Tomita–Takesaki theory: say exactly how you
  represent D and its functional calculus f(D) for bounded continuous f, and how you characterize Δ and J from M and ξ,
  e.g. through the closed Tomita operator S(aξ) = a*ξ = JΔ^{1/2}aξ as the excerpt says); σ_t(a) = U_t a U_{−t}; the
  centralizer M_φ (fixed points of σ) and the hypothesis M_φ = ℂ1; "D-spectral support of a vector in a closed
  interval" (say how, e.g. f(D)h = 0 for every bounded continuous f vanishing on the interval); the mean m (the excerpt:
  a free ultrafilter ω on ℕ, μ_k uniform on [−k, k], m_t f(t) = lim_{k→ω} ∫ f dμ_k; say how you avoid a junk limit and
  a junk integral of a non-integrable function); lim sup over n. State as separate theorems: the bounded recovery
  theorem (rec:bounded, every quantifier as printed: the subsequence, the bound C_* < ∞, η > 0, every j, the band of
  width 4δ_{n_j}); the spectral intertwining rigidity theorem (thm:rigidity) if you can write a continuous
  φ-preserving action and the predual norm ‖φw − e^s wφ‖ (else say you cannot and why); Theorem 1.1 (type III₁ factor
  with separable predual: BC(M, φ) = ℂ1) if you can define type III₁ and the bicentralizer from the excerpt (else say
  you cannot and why).
- O136 (harmonicdim): a smooth Riemannian metric g on ℝⁿ (Mathlib has no Riemannian distance or Ricci tensor in
  coordinates: write the metric as a smooth field of positive definite symmetric matrices in the one global chart and
  define the Christoffel symbols, the Ricci tensor (with the convention in which the round sphere has positive Ricci),
  Ric ≥ 0, the Laplace–Beltrami operator, the Riemannian distance d_g as an infimum of lengths of curves (say which
  curves and how you avoid junk values), completeness (as a metric space for d_g, or by another equivalent you name),
  the Riemannian volume of the d_g-ball, ω_n, the asymptotic volume ratio and "0 < lim < 1" (say whether the limit is
  required to exist), "Euclidean near the origin"); the space ℋ_k of harmonic functions of growth at most k
  (|u(x)| ≤ C_u (1 + d_g(o, x))^k for every x, base point o = 0), its real dimension h_k (say how you write
  "dimension greater than N": e.g. N + 1 linearly independent elements, and whether ℋ_k could be infinite
  dimensional), and the Euclidean count (eq:euclidean-comparator) as printed. State as separate theorems: Theorem
  thm:main (∃ even n ≥ 8, k ≥ 2, g with every listed property); the sentence "the choices n = 16 and k = 50000 are
  permitted" (the same with those values); the abstract's sentence as printed; and (eq:euclidean-comparator) for
  Euclidean space if you can (else say so).
- O137 (coulomb): the Coulomb cost on (ℝ³)³ with c = +∞ on coincident coordinates (say in which type: ℝ≥0∞ or ℝ, and
  how +∞ is kept); Borel probability measures μ on ℝ³ and the couplings Π(μ, μ, μ); E_*(μ) as an infimum (say in
  which type and how an empty or infinite infimum is handled); Monge plans by Borel maps T₂, T₃ with (T_i)_#μ = μ (say
  how you write measurability and the pushforward); μ = ρ dx with ρ ≥ 0, ∫ρ = 1, ρ ∈ C_c^∞, √ρ ∈ C_c^∞. State as
  separate theorems: Theorem thm:main (∃ ρ with every property: E_* finite, attained by a coupling, every preserving
  Borel pair has cost strictly greater, the cost possibly infinite); Proposition prop:equal-infima (the Monge infimum
  equals E_*, every pair strictly greater, and "pairs with finite cost approach it": say exactly how you write that);
  the abstract's two sentences; and Theorem thm:riesz (every integer d ≥ 2 and real s > 0, the cost c_s).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard`, `Module.finrank` are 0 then),
`deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `limUnder`/`lim` of
non-convergent filters, `Classical.choose` of an unproved existence, `iSup` of a set not bounded above in ℝ) and say
how. Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization
&& export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few
minutes per compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not
commit.
