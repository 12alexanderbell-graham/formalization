# Blind reading brief: target O, O153 "The metric k-median approximation threshold and recovery", O154 "Approximate counting and entropy of perfect matchings" (OpenAI release; scope documents 125, 113)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, both families. You have NOT
seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `kmedian/sources/threshold.tex` (sha256 prefix 74a38d6f148ad958); `kmedian/sources/recovery.tex`
(d51f5988b297f64d); `matchings/sources/fpras.tex` (8fc1a8ea50ac45c1); `matchings/sources/entropy.tex`
(c1fa4dbd276b0473). All paths are under /home/claude/formalization/runs/2026-12-04T0428Z/O/. Each excerpt's first line
names the lines it copies. Do not list directories (no `ls`, no `find`), do not use wildcards or globs in any path, do
not open or print anything else in the repository (not even its configuration files) or under /tmp or /home/claude/ext;
no web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the
Grep tool (a Bash `grep` may be refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined
in the excerpts where they appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-04T0428Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the two words `kmedian`, `matchings` (create the directory with `mkdir -p` of that exact path). One
Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every definition
written by you from the source (Mathlib's notions may be used where they say what the text says), and the claims as
`theorem reading… : … := sorry`, as literally as possible.

Computation model (both families). The claims are about algorithms and running time. State them with Mathlib's Turing
machines: search Mathlib (`Mathlib/Computability/TuringMachine/Computable.lean`) for `FinTM2`,
`Turing.TM2ComputableInPolyTime` and `Turing.TM2OutputsInTime`, and read their definitions. Choose and write down your
own encoding of every input and output as a list over a finite alphabet (say why it is the "binary encoding" the text
means: rationals and integers in binary, a graph by its vertex count and its edges or pair multiplicities; say how n is
encoded when the text allows a compact binary vertex count), say whether you require every stack alphabet of the
machine to be finite (Mathlib's `FinTM2` requires only the input stack's alphabet to be a `Fintype`; say why your
choice matches "an algorithm" of the text), and say how "polynomial in the input length" (and, where printed, in
ε⁻¹ and log δ⁻¹) is expressed. For a family of algorithms indexed by a fixed parameter ("for every fixed ε > 0 there is
an algorithm"; "the polynomial may depend on ε") keep the quantifier order of the text. A randomized algorithm: say how
you model it, e.g. a deterministic polynomial-time machine reading the input and a string of fair coin bits whose
length is a fixed polynomial of the input length, the probability of an event being the fraction of coin strings for
which it holds; say whether "always" (every coin string) and the worst-case running time on every execution are
captured. "If P ≠ NP": define the classes P and NP yourself in the same machine model (languages over `Bool`,
polynomial-time deciders and polynomial-time verifiers with polynomially bounded certificates), say why your
definitions are the standard ones, and state the hypothesis as `P ≠ NP` of your definitions.

- O153 (kmedian), two papers; keep each paper's instance model separate where they differ.
  From `threshold.tex`: an instance (a finite rational metric on the points carrying clients J and candidate
  facilities F, J and F given as sets of points that may share points or not; say how a point can be both a client
  and a facility and whether distinct points may be at distance zero, and why your choice is what "a common metric
  space" and "finite rational metric" mean); d(j,S), cost(S) for nonempty S ⊆ F; OPT_k as the minimum over
  1 ≤ |S| ≤ k (say why the minimum exists: 1 ≤ k ≤ |F|); the empty-client instance (cost zero). Theorem thm:main
  (for every fixed ε > 0, one deterministic algorithm, input the binary-encoded instance with 1 ≤ k ≤ |F|, output a
  set S ⊆ F with |S| ≤ k, say how S is output and whether the text's S may be empty (the threshold paper's d(j,S) is
  defined only for nonempty S), cost(S) ≤ (1 + 2/e + ε)·OPT_k with e = exp 1, polynomial running time in the binary
  encoding length). Corollary cor:threshold (if P ≠ NP, the infimum of the set of real α ≥ 1 (or all real α: say
  which, and why it does not change the infimum) such that some deterministic polynomial-time algorithm returns
  feasible sets of cost at most α·OPT_k on every instance, equals 1 + 2/e; state it with `sInf` only after saying why
  the set is nonempty and bounded below, or state it as "1 + 2/e is a lower bound of the set and every larger real
  exceeds some member"; the remark after it says the infimum need not be attained: do not state attainment).
  The hardness sentences before the corollary (Max-k-Coverage, Feige) are the paper's proof route, not claims to state.
  From `recovery.tex`: its instance model (clients D and facilities F separately, sharing locations allowed;
  N = |D| + |F|); Theorem ref:recovery (normalized representation: D and F disjoint index sets, distances between
  distinct indices positive integers bounded by a fixed polynomial in N; fixed ε > 0, 0 < L₀ < ∞, a fixed rational
  0 < μ ≤ min{1/4, ε/12}; the hypothesis is existential over a comparison solution O with |O| = h, cost P > 0, a
  partition into good and bad centers, the nearest-center clusters C_i with the fixed tie-breaking (say how), and
  distinct proxies φ_i ∈ S for the good centers, satisfying ref:proxy-hypothesis with m ≤ L₀ log N (natural log;
  say how), and the algorithm is given S, μ, L₀ and ζ ∈ (0,1) but not O; conclusion: always |Ŝ| ≤ h and Ŝ ⊆ F,
  cost(Ŝ) ≤ (1 + 2/e + ε)P with probability at least 1 − ζ, time polynomial in N and log(1/ζ) for the fixed
  parameters; keep the order: the algorithm is chosen before S and O); Theorem main:theorem (one absolute σ > 0
  quantified first; for every fixed a > 0 a randomized polynomial-time algorithm that always returns S ⊆ F, |S| ≤ k,
  with Pr{cost(S) ≤ (2 − σ)opt_k} ≥ 1 − (|D|+|F|+2)^(−a); and the sentence "the same algorithm can be chosen to
  satisfy E cost(S) ≤ (2 − σ)opt_k" as part of the same existential or as its own theorem (say which and why); running
  time polynomial in the bit length of the rational metric input, degree depending on the fixed constants).
- O154 (matchings), two papers.
  From `fpras.tex`: a finite simple undirected graph G (Mathlib's `SimpleGraph` on `Fin n` is one choice; say how it is
  encoded as input), Z(G) the number of perfect matchings (as edge sets), Theorem thm:main (one uniform randomized
  algorithm; inputs G and rationals 0 < ε < 1, 0 < δ < 1/2; output a nonnegative rational Ẑ;
  Pr[(1−ε)Z ≤ Ẑ ≤ (1+ε)Z] ≥ 1 − δ; Ẑ = 0 on every execution when Z(G) = 0; worst-case running time on every execution
  polynomial in the input encoding length, ε⁻¹ and log δ⁻¹: say how you write a bound polynomial in three quantities,
  one of them a logarithm of a rational, without junk values; say how ε and δ are encoded).
  From `entropy.tex`: a finite loopless multigraph with labelled parallel edges (vertex type, edge type, each edge
  with two distinct endpoints; say how), perfect matchings M (sets of edges covering every vertex exactly once),
  N(G) = |𝓜(G)|, the polytope P(G) = conv{1_M} ⊆ ℝ^{E} (Mathlib's `convexHull`), the entropy Ent(p) of a law on
  𝓜(G) with 0 log 0 = 0 (say whether you use `Real.negMulLog` and why `Real.log 0 = 0` gives the convention),
  H(x) as a maximum over laws with mean x (the text says the maximum is attained by compactness: either prove nothing
  and define H as a supremum, saying why the set is nonempty and bounded above for x ∈ P(G) and that the supremum is
  the text's maximum, or state attainment as its own theorem), F(x), B(x) (eq intro:FB). Claims: Theorem ent:main
  (loopless multigraph on 2m ≥ 2 vertices with at least one perfect matching, every x ∈ P(G),
  F(x) − (2 − 2/m)B(x) ≤ H(x) ≤ F(x), real division); the nonlinear inequality of Corollary cons:legacy-defect,
  equation cons:legacy-nonlinear (F(x) − H(x) ≤ 8m(1 − e^{−F(x)/m}) for x ∈ P(G), |V| = 2m > 0; state the middle
  min{F, 3m} bound too, or only the outer inequality, and say which); Theorem thm:main of this paper (deterministic
  approximate counting: input n and nonnegative binary integer multiplicities k_{ij} of unordered pairs of distinct
  vertices (omitted pairs zero), N(G) = Σ over pairings M of the vertex set of Π k_{ij}; one uniform deterministic
  algorithm returning an integer A ≥ 0 with N(G)/512^n ≤ A ≤ N(G); running time and output length polynomial in the
  input bit length; "in particular A = 0 exactly when N(G) = 0" as a consequence or a clause; the compact input
  (binary n and a list of positive pair records): say whether your encoding is that one, the full multiplicity table,
  or both as separate theorems); Proposition c:prop-loops (singleton loops: loop multiplicities ℓ_i, N_loop the sum
  over all j of matchings with j loops covering every vertex once by a loop or an ordinary pair; a nonnegative rational
  A_loop with N_loop/2^{18n} ≤ A_loop ≤ N_loop, zero exactly when N_loop = 0, polynomial time and output length,
  including the compact input; n odd allowed); Lemma ex:lem-expansion-face (v a vertex of degree three in a loopless
  multigraph G with a perfect matching, its three incident labelled edges e_i = vu_i, the u_i not necessarily
  distinct (a pair of parallel edges at v is allowed); G' with the triangle t₁t₂t₃ and f_i opposite t_i; Q_T the set
  of y ∈ P(G') with y(δ(T)) = 1; claims: Q_T is a face of P(G') (Mathlib's `IsExposed` or `IsExtreme`, or your own
  definition of a face of a polytope: say which and why it is the text's), the map x ↦ x' (old coordinates kept,
  y_{f_i} = y_{e_i}) is an affine isomorphism from P(G) onto Q_T (an affine map, injective, image exactly Q_T),
  the uniform-1/3 statement, and the minimal-face statement (the minimal face F_x, the smallest face containing x, is
  carried onto the minimal face at x'); say how you define the minimal face so that it exists).
  The other sentences of the introduction (consequences, history, the face-dimension bound 3m − 2, the
  e^{−2(m−1)}k^m count) are not claims to state.

In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ, `tsum` of a non-summable family, `ContDiff ℝ ⊤`
for C^∞ (write `ContDiff ℝ ∞`; in this Mathlib `⊤` means analytic), `Finset.min'`/`List.minimum` defaults, `min` over
an empty set) and say how. When a claim says the objects with a property are exactly some list (an iff, a
classification, 'no further cases'), state both sides over the same admissible objects: the right side must carry
every condition the left side's definition imposes, or the reading is false at that edge. Parenthesize every integral,
`∫⁻`, `⨆` or `⨅` that is followed by `+` or `-` terms: their body extends to the right past `+` and `-` (sums `∑` and
products `∏` stop there). Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles:
`cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the
reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the two paths and a
one-line summary each; do not commit.
