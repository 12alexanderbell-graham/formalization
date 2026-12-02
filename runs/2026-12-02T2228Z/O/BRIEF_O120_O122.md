# Blind reading brief: target O, O120 "Subpolynomial query complexity for well-conditioned log-concave sampling", O121 "The affine Bernstein theorem in dimensions three through nine", O122 "The sharp factor-of-IID threshold for the free Ising model on regular trees" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `logconcave/sources/logconcave.tex` (sha256 prefix 5ace4e5409d21015); `affine/sources/affine.tex`
(73e46c3dfda784e3); `ising/sources/ising.tex` (b691251695bc19db). All paths are under
/home/claude/formalization/runs/2026-12-02T2228Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \citet, \Cref, \eqref, \ref, \label are references. Macros: \R is ℝ; \E, \P expectation and
probability; \TV total variation; \Aut the automorphism group; \cof, \tr cofactor and trace.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T2228Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `logconcave`, `affine`, `ising` (create the directory with `mkdir -p` of that exact
path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O120 (logconcave): the class 𝒱_d of C² potentials on ℝ^d (`EuclideanSpace ℝ (Fin d)`) with V(0) = 0, ∇V(0) = 0
  and I ⪯ ∇²V(x) ⪯ 2I for every x (say how you write the Hessian and the Loewner order); the target law π_V with
  density e^{−V}/Z_V (say why Z_V is finite and positive, or assume nothing you cannot justify); the exact first-order
  oracle and an algorithm that makes at most q queries on EVERY execution, adaptive, randomized, measurable, with
  unrestricted computation between queries, whose only information about V is the oracle responses (say exactly how
  you model it: e.g. a fixed probability space of random seeds, query maps from the seed and past responses, an output
  map; and how "at most q queries on every execution" and "only through the oracle" enter); the TV distance
  sup_B |μ(B) − η(B)| over measurable B; Q(d) as the smallest such q (say how you write "smallest", and what happens
  if no q works, avoiding a junk value); γ_*. State as separate theorems: the upper bound (∀ ε > 0, ∃ C_ε < ∞,
  ∀ d ≥ 2, Q(d) ≤ C_ε d^ε), the lower bound (∃ c > 0, d₀, ∀ d ≥ d₀, Q(d) ≥ c log d), the sentence "the lower bound
  applies to arbitrary randomized adaptive first-order algorithms" if you read more into it than the lower bound,
  and "γ_* = 0" both as the infimum form and as the limsup form of the definition.
- O121 (affine): Ω ⊆ ℝⁿ nonempty, open, convex; u ∈ C^∞(Ω) with positive-definite Hessian (say whether you use
  `ContDiffOn ℝ ⊤`, `ContDiffOn ℝ ∞` or `ω`, and why); U^{ij} = det(D²u)(D²u)⁻¹_{ij} and w = (det D²u)^{−(n+1)/(n+2)}
  (a real power of a positive number); the affine maximal equation U^{ij} w_{ij} = 0 on Ω; completeness of the graph
  for the induced Euclidean metric g_{ij} = δ_{ij} + u_i u_j (say exactly how you write it: e.g. the graph with the
  intrinsic length metric of curves, or every Cauchy sequence for that metric converges, or every finite-length
  divergent curve leaves no compact set; say which and why, and avoid writing the extrinsic Euclidean distance unless
  you argue it is the same notion). State as separate theorems: Theorem's conclusion for 3 ≤ n ≤ 9 (Ω = ℝⁿ and
  u = ½xᵀAx + b·x + c with A symmetric positive definite), the "In particular" sentence (the graph is an invertible
  affine image of the standard elliptic paraboloid; say what you take as the standard paraboloid and as "affine
  image"), and the abstract's second sentence (immersed hypersurfaces) only as a comment if you cannot state it.
- O122 (ising): the infinite d-regular tree T_d for d ≥ 3 (say how you build it: e.g. reduced words in a free product
  of d copies of ℤ/2, or a `SimpleGraph` that is a tree with every degree d; say why it is the d-regular tree), its
  automorphism group, the free zero-field Ising law μ_{d,β} on {−1, 1}^𝒱 (say whether you define it by the broadcast
  description or by its finite connected marginals, and why the measure exists), labels U uniform on [0, 1]^𝒱 i.i.d.
  (product measure), the action (gx)_v = x_{g⁻¹v}, a factor of IID: the law of Φ(U) for measurable
  Φ : [0, 1]^𝒱 → {−1, 1}^𝒱 with Φ(gU) = gΦ(U) almost surely for EACH fixed g (the null set may depend on g). State
  as separate theorems: Theorem's equivalence for every d ≥ 3, β ≥ 0 (factor of IID ↔ tanh β ≤ (d − 1)^{−1/2}), its
  positive implication alone, its last sentence (in that range there is a factor commuting with every automorphism on
  every label input, Φ(gx) = gΦ(x) for all x and g), and the abstract's "the strict converse is known" as the
  converse implication.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of
non-differentiable maps (0 then), Bochner integrals of non-integrable functions (0 then), almost-everywhere equality
hidden by `Lp` classes, `Matrix.det` of a non-invertible matrix in a real power) and say how. Write no decimals or
fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
