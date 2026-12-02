# Blind reading brief: target O, O106 "Counterexamples to Auslander–Reiten and Tachikawa", O107 "Mutually unbiased bases in dimension six", O108 "Counterexamples to Ryser's covering conjecture" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `ar/sources/auslander.tex` (sha256 prefix d06804b593687549); `ar/sources/tachikawa.tex`
(a28abcd0c673ec56); `mub/sources/maximum.tex` (bff79910c5139a9e); `mub/sources/fourier.tex` (211bdafc32fdd0ab);
`ryser/sources/covering.tex` (a47b1b20feb5980f); `ryser/sources/balanced.tex` (13cb93330cec7886). All paths are
under /home/claude/formalization/runs/2026-12-02T1228Z/O/. Each excerpt's first line names the lines it copies.
Do not list directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print
anything else in the repository (not even its configuration files) or under /tmp or /home/claude/ext; no web.
You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with the
Grep tool (a Bash `grep` may be refused). \cite, \Cref, \eqref, \ref, \label are references. Macros: \C, \T, \Z,
\F are ℂ, the unit circle {z : |z| = 1}, ℤ, a finite field 𝔽; \kk is k.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T1228Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `ar`, `mub`, `ryser` (create the directory with `mkdir -p` of that exact
path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and
the claims as `theorem reading… : … := sorry`, as literally as possible:
- O106 (ar; two papers): the field k = 𝔽₂(q, H₁, H₂) with q, H₁, H₂ algebraically independent (say how you build
  it in Lean); finite-dimensional k-algebras and finite-dimensional left modules; Ext groups (say whether you use
  Mathlib's `Ext` in an abelian category such as `ModuleCat`, or something else, and how "= 0" is written);
  projective modules; Gorenstein-projective modules as the text defines them (a doubly infinite exact complex of
  finite projectives, exact after Hom(−, R), the module a cokernel in it); the radical, Λ/rad Λ ≃ k⁸, rad(Λ)⁴ ≠ 0;
  "these conclusions persist after every field extension of k" (say how you extend scalars of the algebra and the
  module); symmetric algebras (A ≃ DA as A-bimodules). State as separate theorems: the Auslander–Reiten paper's
  Theorem 1.1 (every sentence; the persistence sentence separately as well as together), its sentence on the
  generator formulation (Z ⊕ Λ), and the conjectures' failure as stated ("both conjectures fail for Artin
  algebras", over an algebraically closed field of characteristic two: say how you state it); the Tachikawa paper's
  Theorem 1.1, the sentence after it (Ext(M, M ⊕ A) = 0), and the abstract's last sentence as far as it applies to
  Theorem 1.1. State the Auslander–Reiten conjecture and Tachikawa's second conjecture themselves as `def … : Prop`
  and the refutations as `¬ …`.
- O107 (mub; two papers): complex Hadamard matrices of order six (|H_ij| = 1, H*H = 6I); g_H(a) for balanced
  a ∈ ℤ⁶ (say how you handle the balancing condition and negative exponents); α; coordinate permutations πα (say
  which action you use); Hadamard equivalence as the text defines it; ω and the cubic matrix T of eq:cubic-matrix;
  the Fourier vanishing Theorem; mutually unbiased orthonormal bases of ℂ⁶ with ⟨u, v⟩ = Σ conj(u_j) v_j; N(d) as
  "the largest number of pairwise mutually unbiased orthonormal bases" (say how you avoid junk values of a maximum or
  supremum); the No-complete-family Theorem; "N(6) ≤ 5"; the maximum paper's Theorem (state its mathematical
  content: no four pairwise mutually unbiased orthonormal bases in ℂ⁶, and N(6) = 3) and the abstract's first
  sentence; each as a separate theorem.
- O108 (ryser; two papers): finite hypergraphs, r-partite r-uniform hypergraphs with disjoint parts V₁ … V_r (say
  whether parts may be empty and whether isolated vertices are allowed), vertex covers, τ(H), ν(H) (say how you
  avoid junk values of the minimum and maximum), intersecting; Ryser's covering conjecture (eq:ryser) as a
  `def … : Prop` for all r ≥ 2 and its intersecting case; the covering paper's Theorem 1.1 (s₀, n₀(s) ≥ 3, odd n,
  q = s^n) and its "In particular"; the balanced paper's Theorem 1.1 (every sentence, including |V_i| = q + 1 and
  "every vertex belongs to an edge") and its "Since ν(H) = 1, this gives counterexamples"; each paper's corollary on
  monochromatic tree covers (r-edge-colorings of finite simple complete graphs, monochromatic trees with singletons
  allowed, the minimum number covering the vertices: say how you avoid junk values; the "connected monochromatic
  subgraphs" and "maximal monochromatic components" variants), each as a separate theorem.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, limits that need not exist (`limUnder`), ⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an
empty set (it is 0), cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then)) and say how. Write no
decimals or fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export
PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per
compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
