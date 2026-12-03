# Blind reading brief: target O, O144 "Talagrand's expectation thresholds and discrete convexity", O145 "Critical percolation (cubic lattice; quasi-transitive graphs)", O146 "Endpoint gradient bound for the centered disk maximal operator" (OpenAI release; scope documents 175, 213, 085)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `talagrand/sources/threshold.tex` (sha256 prefix 00fc5c6ef46e1d73); `talagrand/sources/convexity.tex`
(04c365d1efaf321d); `percolation/sources/cubic.tex` (69c776e2b5a6611b); `percolation/sources/quasitransitive.tex`
(67655562e70c4635); `diskmax/sources/diskmax.tex` (94eaadee098dda99). All paths are under
/home/claude/formalization/runs/2026-12-03T1228Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T1228Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `talagrand`, `percolation`, `diskmax` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O144 (talagrand), two papers. From `threshold.tex`: ⟨G⟩, c_p, ⟨g⟩, w(g,p), p-small, q(F), q_f(F) as printed (the
  maxima: say how you avoid sSup/sSup-of-empty junk, e.g. state the theorem through the feasible sets themselves, or
  prove-free definitions with the feasibility predicate; p^0 = 1 including p = 0), "nonempty proper increasing family"
  (say what proper means); Theorem thm:main; the sentence after it (every fractional cover of cost ≤ 1/2 at r gives an
  integral cover of cost ≤ 1/2 at r/(25·512⁴)); Corollary cor:two-unions. From `convexity.tex`: μ_p, E_k(D), covers,
  c_ρ, p-small as printed there; Theorem thm:main (k = 2^75); the positive-selector consequence if you can state it;
  Corollary cor:two-union; the abstract's sentence. Say how you model 2^X / 2^[N] (e.g. `Finset (Finset (Fin N))` or
  `Set (Finset X)` over a `Fintype X`).
- O145 (percolation), two papers. From `cubic.tex`: nearest-neighbour Bernoulli bond and site percolation on ℤ³ (the
  product measure on {open, closed}^edges or ^vertices: say how you build it, e.g. `Measure.pi`/`Measure.infinitePi`
  of Bernoulli measures over a countable index type), open paths (site: every vertex open, endpoints included; paths
  of zero edges as printed), the open cluster of the origin, "infinite open cluster", p_c as printed (an `sInf` over
  [0,1]: say why the set is nonempty or how you avoid the junk value), θ(p); Theorem thm:main (bond and site as
  separate theorems) and the continuity consequence stated after it. From `quasitransitive.tex`: Bernoulli bond
  percolation on a graph G (simple graph, or multigraph if you think the text requires it: say which), the cluster C_x,
  p_c(G) as printed, quasi-transitive (finitely many orbits of the automorphism group on vertices), locally finite,
  connected, infinite; Theorem thm:main (both the "no infinite cluster" form and the "|C_x| = ∞ has probability 0 for
  every x" form, as separate theorems); Theorem thm:joint-gluing (countable graph, independent edge probabilities
  p_e ∈ [0,1], parallel edges allowed); Corollary cor:lattices (every d ≥ 2, Z^d nearest-neighbour). Say how you
  handle measurability of the events.
- O146 (diskmax): the centered disk maximal function Mf on ℝ² (Euclidean disks, open, every radius r > 0; the
  supremum may be +∞: say how you avoid `iSup` junk on ℝ, e.g. in ENNReal or `EReal`), W^{1,1}(ℝ²) (the inhomogeneous
  Sobolev space: f and its weak first derivatives integrable; say how you write weak derivatives, e.g. by integration
  against `C_c^∞` test functions), W^{1,1}_loc, |∇g| (Euclidean norm of the weak gradient); Theorem thm:main (every
  part: Mf locally integrable, Mf ∈ W^{1,1}_loc, the bound with one absolute constant C, the derivatives represented by
  globally integrable functions); A_t, S_{a,b} and Proposition prop:finite-band (g ∈ C_c^∞ real, 0 < a ≤ b with b/a a
  power of two including one); Corollary cor:bv-input if you can state it (if not, say why); the abstract's sentences.
  Smoothness is `ContDiff ℝ ∞` (`open scoped ContDiff`): in this Mathlib `ContDiff ℝ ⊤` means ANALYTIC, not C^∞.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ, `tsum` of a non-summable family, `ContDiff ℝ ⊤`
for C^∞) and say how. Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles:
`cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the
reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the three paths and a
one-line summary each; do not commit.
