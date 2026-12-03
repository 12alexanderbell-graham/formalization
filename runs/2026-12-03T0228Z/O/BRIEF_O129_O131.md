# Blind reading brief: target O, O129 "Combinatorial invariance of Kazhdan–Lusztig polynomials", O130 "Cannon's conjecture", O131 "Polynomial-time scheduling on three identical machines" (OpenAI release; scope documents 168, 246, 124)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `klinvariance/sources/klinvariance.tex` (sha256 prefix c18cc38f6e8c1b01); `cannon/sources/cannon.tex`
(dc6995fb6d774c26); `threemachine/sources/threemachine.tex` (49cd045cd07ee372). All paths are under
/home/claude/formalization/runs/2026-12-03T0228Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \citep, \Cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear (\RR, \ZZ, \HH, \Sphere, \Isom in cannon.tex).

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0228Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `klinvariance`, `cannon`, `threemachine` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says), and
the claims as `theorem reading… : … := sorry`, as literally as possible:
- O129 (klinvariance): a Coxeter system (W, S) (Mathlib has `CoxeterSystem`/`CoxeterMatrix`: say whether you use them
  and whether "arbitrary" Coxeter systems, including infinite ones and infinite S, are covered by your choice), the
  length function, Bruhat order (Mathlib may not have it: define it, e.g. as the transitive closure of x < t x for
  reflections t with ℓ(x) < ℓ(t x), or by the subword property, and say which), the interval [u, b] as a poset, an
  isomorphism of interval posets (an order isomorphism, no labels), the equal-parameter Kazhdan–Lusztig polynomial
  P_{u,b} ∈ ℤ[q] (the excerpt gives the normalization: P_{x,x} = 1, deg P_{x,y} < d(x,y)/2 for x < y, zero when
  x ≰ y, the R-polynomial recursion and the reciprocity identity; say how you define P: as the unique family satisfying
  these, by an existence-and-uniqueness predicate, or otherwise, and how you avoid a junk value if uniqueness or
  existence were not proved). State as separate theorems: Theorem 1.1 (isomorphic intervals, possibly in two different
  Coxeter systems, have equal P), and Corollary (cor:all-subintervals: P on every subinterval and the R-polynomials).
- O130 (cannon): a hyperbolic group (a finitely generated group whose Cayley graph for a finite generating set has
  uniformly thin geodesic triangles; say how you write it: Mathlib may have Gromov hyperbolic metric spaces or not, say
  what you use), its Gromov boundary ∂G with the visual topology (if Mathlib has none, define it, e.g. as asymptotic
  classes of geodesic rays in the Cayley graph or via the Gromov product, and say what is lost), "homeomorphic to the
  two-sphere" (Mathlib's `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`), hyperbolic three-space H³ and its isometry
  group (say which model: the upper half-space, the hyperboloid, or the unit ball with its metric, or an abstract
  CAT(−1)/curvature definition, and whether you define the metric yourself), proper and cocompact actions as the
  excerpt defines them, finite kernel. State as separate theorems: Theorem 1.1, Corollary cor:torsion-free (a closed
  hyperbolic three-manifold with fundamental group G: say how you write manifold, closed, hyperbolic, fundamental group,
  or that you state it through the free proper cocompact action), and Corollary cor:virtual-structure if you can write
  its notions (surface group semidirect ℤ, virtual first Betti number, virtually compact special, residually finite;
  write what you can and say what you cannot).
- O131 (threemachine): the decision problem as the excerpt states it (a DAG on {1, …, n} given explicitly, an integer
  T with 1 ≤ T ≤ n, τ : V → {1, …, T} with each value taken at most three times and τ(u) < τ(v) on edges); a feasible
  schedule and its makespan; "minimum makespan"; "a uniform deterministic algorithm" running in O((L + 2)^150020) steps
  on a deterministic multitape Turing machine, where L is the total binary input length (Mathlib has `Turing` machines,
  `Computability`, `TM2`, `Primrec`, `Nat.Partrec` and polynomial-time notions such as `Turing.TM2ComputableInPolyTime`:
  say exactly which you use, how you encode the input (the graph, n, T) as a binary string or list, how you count
  steps, how "constructs a schedule" and "decides feasibility" and "returns a schedule" are expressed, and what is lost
  if you use a polynomial-time class instead of the explicit bound). State as separate theorems: Theorem 1.1's
  optimization part (an algorithm that outputs a feasible schedule of minimum makespan), its decision part (decides
  feasibility for every deadline and returns a schedule when feasible), and the running-time bound; and the
  introduction's "resolves the polynomial-time side": the decision problem is in P. Say also whether a statement with a
  merely computable (not time-bounded) algorithm would be trivially true (finite search) and make sure yours is not.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of
non-differentiable maps, Bochner integrals of non-integrable functions, `Polynomial.natDegree` of 0 (0 then),
`Classical.choose` of an unproved existence, division of polynomials) and say how. Write no decimals or fractions in a
`/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH &&
lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a
time). Reply with the three paths and a one-line summary each; do not commit.
