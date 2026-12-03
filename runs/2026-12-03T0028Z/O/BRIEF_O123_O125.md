# Blind reading brief: target O, O123 "Hyperbolicity cones without semidefinite lifts", O124 "Bounded-degree coboundary expanders", O125 "Joint metric and connection recovery from one boundary patch" (OpenAI release; scope documents 095, 177, 365)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `hyperbolic/sources/hyperbolic.tex` (sha256 prefix 0495ed9c2a0a3464); `coboundary/sources/coboundary.tex`
(67a27c56951e0f12); `conductivity/sources/conductivity.tex` (84eeb7a683e49b05). All paths are under
/home/claude/formalization/runs/2026-12-03T0028Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \citet, \cref, \Cref, \eqref, \ref, \label are references. Macros: \R is ℝ; \Sym^N the real
symmetric N×N matrices; \adj the adjugate; \tr the trace; \F is 𝔽₂; \dist distance; \eps ε; \dd the integration d;
\ip the duality pairing; \abs absolute value or Lebesgue measure of a set; \Div divergence.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0028Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `hyperbolic`, `coboundary`, `conductivity` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says), and
the claims as `theorem reading… : … := sorry`, as literally as possible:
- O123 (hyperbolic): hyperbolicity of a homogeneous polynomial p of degree d ≥ 1 on ℝ^m with respect to e (p(e) ≠ 0,
  every root of t ↦ p(te − x) real for every x; say how you write the polynomial: `MvPolynomial`, or a function with a
  homogeneity and polynomiality property, and how "every root is real" is stated, e.g. the univariate polynomial
  splits over ℝ); the closed hyperbolicity cone Λ₊(p, e) (all roots ≥ 0); a spectrahedral cone {x : Σ xᵢAᵢ ⪰ 0} with
  real symmetric Aᵢ of some finite size N ≥ 1 (positive semidefinite as `Matrix.PosSemidef`); the explicit b, Q(y),
  Φ_y and p(X, Z, y) = det((det X) Z − Φ_y(adj X)) on Sym⁴ × Sym⁴ × ℝ³ (say how you coordinatize the 23-dimensional
  space, or state everything on the product of the two symmetric-matrix spaces and ℝ³). State as separate theorems:
  Theorem 1.1's four parts (p homogeneous of degree 20; hyperbolic w.r.t. e = (I₄, I₄, 0); p(e) = 1; the cone is not
  spectrahedral: for every N ≥ 1 and every real LINEAR map L to Sym^N, K ≠ {L ⪰ 0}), Corollary 1.2 (q = p / det X
  extends to a homogeneous polynomial of degree 16, hyperbolic w.r.t. e, q(e) = 1, same cone, not spectrahedral), and
  the abstract's sentence (a degree-16 polynomial in 23 real variables whose hyperbolicity cone has no representation
  by a finite homogeneous real symmetric linear matrix inequality) as you read it.
- O124 (coboundary): a finite pure s-dimensional simplicial complex (say how you build it: Mathlib has
  `Geometry.SimplicialComplex` for geometric ones; an abstract complex as a down-closed finite family of nonempty
  finsets of a vertex type is acceptable; say which and why), its faces Y(i), the weights w_i, the norm ‖f‖_{Y,i},
  cochains over 𝔽₂ (`ZMod 2`), the coboundary δ_i, B^i = im δ_{i−1} with B⁰ the constants, dist_{Y,i}(f, A) as a
  minimum over the subspace, connectedness, "every vertex belongs to at most D faces of dimension d", |X_m(0)| → ∞.
  State as separate theorems: Theorem 1.1 for every d ≥ 3 (the order of quantifiers: D, ε, and the sequence X_m exist
  for each d; the constants independent of m, i, f), and the abstract's last sentence (bounded-degree 𝔽₂ coboundary
  expanders exist in every positive dimension) as you read it — say what you take "coboundary expander" to mean if
  you state it for dimensions 1 and 2.
- O125 (conductivity): B(0, 3) ⊂ ℝ³; scalar conductivities γ ∈ L^∞ with c ≤ γ ≤ C a.e.; the weak Dirichlet problem
  (u ∈ H¹ with trace f, ∫ γ ∇u · ∇φ = 0 for φ ∈ H¹₀) and the full Dirichlet-to-Neumann operator Λ_γ : H^{1/2}(∂Ω) →
  H^{−1/2}(∂Ω) by the weak pairing. Mathlib has no Sobolev trace spaces: say exactly how you state "Λ_{γ₀} = Λ_{γ₁}"
  without them (for example: for every pair of functions u₀, u₁ on the ball weak solutions for γ₀, γ₁ with the same
  boundary values in a sense you define, the energy pairings with every common extension agree; or: the same
  Dirichlet energy forms on the space of H¹ functions modulo H¹₀, stated with weak derivatives as Mathlib can
  express them; say why your form is equivalent to the paper's or what it loses). "Equal 1 in a neighbourhood of the
  boundary", |{γ₀ ≠ γ₁}| > 0 (Lebesgue measure). State as separate theorems: Theorem 1.1 (all four items), the
  sentence "the assertion quantified over every n ≥ 3 is false", and Corollary 1.2 (any bounded connected Lipschitz
  domain in ℝ³, any finite family of pairwise disjoint balls compactly inside, 2^m pairwise distinct conductivities
  indexed by {0,1}^m with the same bounds, equal to 1 off the balls, same D-to-N operators, distinct ones differing on
  a set of positive measure) as literally as you can; say what you do with "Lipschitz domain".
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of
non-differentiable maps (0 then), Bochner integrals of non-integrable functions (0 then), almost-everywhere equality
hidden by `Lp` classes, `Matrix.det` of a non-invertible matrix in a real power, division of polynomials) and say how.
Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization &&
export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes
per compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
