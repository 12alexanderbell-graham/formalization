# Blind reading brief: target O, O141 "The entropy photon-number inequality", O142 "Global smoothness for relativistic Vlasov–Maxwell", O143 "A three-manifold without conjugate points or nonpositive curvature" (OpenAI release; scope documents 273, 362, 358)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `epni/sources/epni.tex` (sha256 prefix ba43c9b3d2441cb7); `vlasov/sources/vlasov.tex` (ba8401bc3895a7cc);
`conjpoints/sources/conjpoints.tex` (e52083da1c120277). All paths are under
/home/claude/formalization/runs/2026-12-03T0828Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0828Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `epni`, `vlasov`, `conjpoints` (create the directory with `mkdir -p` of that exact
path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O141 (epni): n bosonic modes (say how you model the Hilbert space: e.g. ℓ²(ℕⁿ) with the number basis, or the n-fold
  tensor power of ℓ²(ℕ)), annihilation operators (unbounded: say on which domain and how you avoid junk values), states
  (positive trace-class operators of trace one: say how you write trace class), mean energy Tr ρ Σ a†a < ∞ (say how an
  unbounded number operator meets a trace: e.g. Σ over the number basis of the diagonal, in ENNReal or with
  summability), von Neumann entropy S(ρ) = −Tr ρ log ρ (through eigenvalues; say how you handle infinite entropy and
  0 log 0), g and g⁻¹ as printed, the beam splitter c_j = √η a_j + √(1−η) b_j acting on ρ_A ⊗ ρ_B and the reduced state
  ρ_C (say how you define the passive unitary or its action and the partial trace). State as separate theorems:
  Theorem thm:epni; Corollary cor:thermal-attenuator (the bound and the exact minimum, attained by the thermal input);
  and the abstract's sentences, including the broadcast capacity region if you can state it (if not, say why).
- O142 (vlasov): the relativistic Vlasov–Maxwell system eq:rvm (one species, physical constants as printed),
  admissible smooth data eq:data (every condition as printed: compact support of f₀, finite energy, bounded derivatives
  of all orders, the divergence constraints), a classical solution on [0, T] and a global one (say exactly which
  regularity, in which variables, and whether at t = 0 one-sided derivatives are meant), uniqueness (in which class).
  State as separate theorems: Theorem thm:global (existence, uniqueness, C^∞ regularity on every [0, T], compact
  phase-space support on [0, T], constraints for all time); and the abstract's sentences. Smoothness is
  `ContDiff ℝ ∞` or `ContDiffOn ℝ ∞` (`open scoped ContDiff`): in this Mathlib `ContDiff ℝ ⊤` means ANALYTIC, not C^∞.
- O143 (conjpoints): a closed connected orientable smooth three-manifold (Mathlib's `ModelWithCorners`, `IsManifold`,
  `CompactSpace`, `ConnectedSpace`, `BoundarylessManifold`; say how you write orientable), a C^∞ Riemannian metric,
  geodesics and Jacobi fields or the exponential map, "without conjugate points", sectional curvature ≤ 0 everywhere
  (Mathlib has no Levi-Civita connection or curvature: define what you need, e.g. in charts, and say why it is the
  usual notion and chart-independent, or state it as a hypothesis-free definition through a chosen formula). State as
  separate theorems: Theorem thm:main; the stronger obstruction sentences after it (no proper cocompact isometric
  action of π₁(M) on a nonempty proper CAT(0) space; no locally CAT(0) length metric inducing the topology) if you can
  state them (if not, say why); the sentence on focal points if the excerpt defines it; and the abstract's sentence.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ, `tsum` of a non-summable family, `ContDiff ℝ ⊤`
for C^∞) and say how. Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles:
`cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the
reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the three paths and a
one-line summary each; do not commit.
