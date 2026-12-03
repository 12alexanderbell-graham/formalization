# Blind reading brief: target O, O132 "Amenability, unitarizability" (Dixmier's problem), O133 "Sharp one-dimensional Lieb–Thirring constants", O134 "Bounded-distortion L1 embeddings of planar and bounded-treewidth graphs" (OpenAI release; scope documents 251, 262, 089)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `dixmier/sources/dixmier.tex` (sha256 prefix 69459aca33e01629); `liebthirring/sources/liebthirring.tex`
(4c9a4936eb66b92d); `planarl1/sources/planar.tex` (0720c7c77477e87e); `planarl1/sources/treewidth.tex`
(ee19eccbf57dcdad). All paths are under /home/claude/formalization/runs/2026-12-03T0428Z/O/. Each excerpt's first line
names the lines it copies. Do not list directories (no `ls`, no `find`), do not use wildcards or globs in any path, do
not open or print anything else in the repository (not even its configuration files) or under /tmp or /home/claude/ext;
no web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the
Grep tool (a Bash `grep` may be refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined
in the excerpts where they appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0428Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `dixmier`, `liebthirring`, `planarl1` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O132 (dixmier): a discrete group; ℓ^∞(G) and an invariant mean as the excerpt defines it (positive linear functional,
  m(1) = 1, left-invariant under (L_g f)(x) = f(g⁻¹x)); a representation π : G → GL(H) on a complex Hilbert space
  (say how you write "bounded invertible operators" and the group homomorphism); uniformly bounded, |π| = sup ‖π(g)‖;
  unitarizable representation (similar to a unitary one: say how you write "unitary" and the similarity); unitarizable
  group (every uniformly bounded representation on every complex Hilbert space: say how you quantify over Hilbert
  spaces in Lean, which universes, and what is lost); separable Hilbert space. State as separate theorems: amenable ⇒
  unitarizable, unitarizable ⇒ amenable, the iff, the 1 + ε witness for every nonamenable group, and the separable
  witness for countable nonamenable groups (with the bound the excerpt gives).
- O133 (liebthirring): the Schrödinger operator H_{−W} through its quadratic form on H¹(ℝ) (Mathlib has no Sobolev
  space H¹(ℝ): define what you need, e.g. L² functions with an L² weak derivative, and say how), its negative
  eigenvalues counted with multiplicity and the moment Tr(H_{−W})_−^γ (the excerpt allows it to be infinite: say how you
  write an infinite sum over possibly infinitely many eigenvalues, e.g. in `ℝ≥0∞`, and how you avoid needing the
  spectral theorem, e.g. via eigenfunctions of the form), the class 0 ≤ W ∈ L^{γ+1/2}(ℝ) and ∫ W^{γ+1/2}, the
  semiclassical constant L^{cl}_{γ,1} (both printed forms), the optimal constant L_{γ,1} as the excerpt's supremum,
  the one-bound-state constant L^{(1)}_{γ,1} ("the optimal constant when only the lowest eigenvalue is retained"), and
  the equality potential. State as separate theorems: the inequality (eq:main) for every 1/2 < γ < 3/2 and every such W;
  "the constant is optimal" (L_{γ,1} equals the right-hand constant); "and equals L^{(1)}_{γ,1}"; equality attained by
  W(x) = (r+1) sech²(rx) (say exactly what "attained" means for you); the equality of the two printed forms of
  L^{cl}_{γ,1}; and the abstract's sentence ("the optimal constant is the one-bound-state constant", "with all
  negative eigenvalues included"). Say whether your class of W makes the form well defined (is ∫ W|v|² finite?).
- O134 (planarl1): a finite connected undirected graph with strictly positive real edge lengths and its shortest-path
  metric (say how you avoid junk values of an infimum over walks or paths); planarity (Mathlib has no planar graphs:
  define it, e.g. by a drawing in ℝ² with arcs, or by Kuratowski/Wagner minors, and say which and why it is the
  usual notion); a real L₁ space over some measure space (Mathlib's `MeasureTheory.Lp … 1 μ`) and a map with
  d ≤ ‖f(x) − f(y)‖₁ ≤ C d; tree decompositions and bags of size at most k (bag cardinality, not width, as the
  treewidth excerpt says). State as separate theorems: the planar theorem (one finite C ≥ 1 for every finite connected
  planar graph and every positive edge length), the bounded-treewidth theorem (for every k ≥ 2 a C_k ≥ 1, every finite
  connected graph with such a decomposition, every ℓ : E → (0, ∞)), the remark that the target can be taken
  finite-dimensional ℓ₁ (as a theorem), and the excluded-planar-minor consequence if you can write minors (else say
  you cannot).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of
non-differentiable maps, Bochner integrals of non-integrable functions, `Polynomial.natDegree` of 0,
`Classical.choose` of an unproved existence, `iSup` of a set not bounded above in ℝ) and say how. Write no decimals or
fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
