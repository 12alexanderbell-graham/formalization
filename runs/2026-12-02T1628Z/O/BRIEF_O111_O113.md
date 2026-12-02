# Blind reading brief: target O, O111 "Triangular-lattice universal optimality and the planar Cohn–Elkies certificate", O112 "Symplectic ball packing in higher dimensions", O113 "PPT maps whose composition is not entanglement breaking" (OpenAI release)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families.
You have NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and
no others: this brief; `lattice/sources/atomic.tex` (sha256 prefix 380b44397474e129); `lattice/sources/packing.tex`
(91aac791110923e1); `symplectic/sources/packing.tex` (fd63826ad1287070); `ppt/sources/ppt.tex` (f4bf9d1c0b3fa6fe).
All paths are under /home/claude/formalization/runs/2026-12-02T1628Z/O/. Each excerpt's first line names the lines
it copies. Do not list directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or
print anything else in the repository (not even its configuration files) or under /tmp or /home/claude/oai; no
web. You may read Mathlib's source (/home/claude/formalization/.lake/packages/mathlib) for names: search it with
the Grep tool (a Bash `grep` may be refused). \cite, \Cref, \eqref, \ref, \label are references. Macros: \R, \RR,
\C, \CC, \Z, \ZZ, \N, \NN are ℝ, ℂ, ℤ, ℕ; \vol is Lebesgue measure; \Int is the interior; \Mat{d} is the d × d
complex matrices M_d(ℂ); \tr is the trace; \T is transpose.

Write each file at exactly /home/claude/formalization/runs/2026-12-02T1628Z/O/<family>/<your letter>/reading.lean,
where <family> is one of the three words `lattice`, `symplectic`, `ppt` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`,
with every definition written by you from the source (Mathlib's notions may be used where they say what the text
says), and the claims as `theorem reading… : … := sorry`, as literally as possible:
- O111 (lattice; two papers): the triangular lattice A of covolume one exactly as the atomic paper writes it
  (b = √3/2, the factor b^{-1/2}); B_R; locally finite subsets of ℝ²; "centered disk density one" (N_R/(πR²) → 1;
  say how you count N_R and why it is finite); completely monotone g on (0, ∞) (smooth, every derivative's sign;
  say how you write the j-th derivative on an open set); the lower energy per particle E_g as a liminf over ordered
  pairs of distinct points, in the extended nonnegative reals (say how you avoid junk: division by N_R = 0, liminf
  of a sequence that is not bounded, `ℝ` values of a divergent lattice series; `ENNReal` or `EReal` with `liminf`
  along `atTop`); the lattice energy as a sum over A \ {0} in the extended reals. State as separate theorems: the
  atomic paper's Theorem (Universal energy minimum: both the inequality and "= E_g(A)", the latter as a statement
  about the lattice itself if you read it so); its Theorem (Sharp Gaussian minorants): for every α > 0 a real radial
  Schwartz f with f ≤ k_α, f̂ ≥ 0, f = k_α on A \ {0}, f̂ = 0 on A* \ {0} (use the paper's Fourier convention; say
  which Mathlib transform you use (`SchwartzMap`, `Real.fourierIntegral`/`FourierTransform`, `𝓕`) and why its
  convention is the paper's; the dual lattice A* as the text defines it; "radial"); its abstract's first sentence.
  From the packing paper: its Theorem (Sharp Fourier certificate: the four conditions, real radial Schwartz), the
  abstract's first sentence ("the two-point Fourier bound attains the optimal density π/(2√3)": state what you can,
  e.g. that the Cohn–Elkies bound vol B(0, 1/2) f(0)/f̂(0) of some admissible f equals π/(2√3)), and the rescaled
  witness g with g(0) = ĝ(0) = 1, ĝ ≥ 0, g ≤ 0 for |x| ≥ (2/√3)^{1/2} as a separate theorem. You need not
  formalize the upper covered-area density or the 20-by-20 blocks.
- O112 (symplectic; one paper): the standard symplectic form ω₀ on ℂⁿ (or ℝ^{2n} with coordinates (x, y)), the
  closed ball B^{2n}(R) of capacity R (π Σ |z_j|² ≤ R), its interior, a symplectic embedding of a closed ball
  ("defined on an open neighborhood of it": say how you write it — a smooth (C^∞) map on an open set U ⊇ the ball,
  injective, with derivative preserving ω₀ at every point of U, e.g. Dfᵀ J Df = J; whether you ask the
  derivative to be invertible or the map to be an open embedding, and why), a symplectic embedding of a finite
  disjoint union (one embedding per ball, images of the closed balls pairwise disjoint and inside the open target
  ball; say whether the neighborhoods' images must be disjoint too, and what the text says). State as separate
  theorems: the Theorem (both directions, every quantifier: integers n ≥ 3, k ≥ 1, positive reals R, R_1, …, R_k),
  the "only if" direction alone, the abstract's sentence, and "for one ball the pairwise condition is vacuous" if
  you can. Say how you index the k balls (`Fin k`) and the pairwise condition (i ≠ j or i < j).
- O113 (ppt; one paper): M_d(ℂ) as `Matrix (Fin d) (Fin d) ℂ`; complex-linear maps M_a → M_b; complete positivity
  (id_k ⊗ F preserves positive semidefinite matrices for every k ≥ 1; say how you write id_k ⊗ F on
  M_k ⊗ M_a, e.g. on block matrices indexed by `Fin k × Fin a`); the coordinate transpose T_b; PPT (F and T_b ∘ F
  both CP; no trace condition); the input-first Choi matrix J(F) = Σ E_ij ⊗ F(E_ij) (say how you write ⊗, e.g.
  `Matrix.kronecker`, and its index order); separable (a finite sum of positive product matrices) and entangled;
  "the range contains no nonzero product vector"; entanglement breaking (as the text defines it, and the Choi
  criterion as a separate statement if you wish); trace-preserving; density operator. State as separate theorems:
  Theorem main-pair (existence of PPT Φ₁, Φ₂ : M_10 → M_10 with Z = J(Φ₂ ∘ Φ₁) nonzero, no nonzero product vector in
  its range, and "in particular" Φ₂ ∘ Φ₁ not entanglement breaking), Theorem main-channel (a trace-preserving PPT
  Θ : M_21 → M_21 with Θ ∘ Θ not entanglement breaking), the negation of the "unrestricted two-map PPT-composition
  conjecture" as you read it from the text (state the conjecture as a `def … : Prop` too), and from Theorem
  main-state only its first sentence's state-level part (an entangled density operator on ℂ¹⁰ ⊗ ℂ¹⁰ whose range
  contains no nonzero product vector); do not formalize K_D or the protocols.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf/iSup/iInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of
negative bases, limits that need not exist (`limUnder`), ⊤/⊥ in extended quantities, `Nat.find`/`sInf` on ℕ of an
empty set (it is 0), cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`iteratedDeriv`
of non-differentiable functions (0 then)) and say how. Write no decimals or fractions in a `/-! -/` module doc.
Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean
<file>` (`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a time). Reply
with the three paths and a one-line summary each; do not commit.
