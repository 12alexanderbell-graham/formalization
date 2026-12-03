# Blind reading brief: target O, O147 "Radial continuum phase transitions (divergent core; algebraic decay)", O148 "Entropy-rate dimension formula for self-similar measures on the line", O149 "Parity is not in QAC0 (product-projection localization; regular trajectories)" (OpenAI release; scope documents 228, 148, 274)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `radial/sources/singularity.tex` (sha256 prefix 471ffdf3ddc28d5f); `radial/sources/algebraic.tex`
(8fffb4a1a7edc64a); `selfsimilar/sources/selfsimilar.tex` (351aa0eba79bb282); `qacparity/sources/localization.tex`
(3ed0afee023756d5); `qacparity/sources/trajectories.tex` (f9bcfe099408d086). All paths are under
/home/claude/formalization/runs/2026-12-03T1828Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T1828Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `radial`, `selfsimilar`, `qacparity` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O147 (radial), two papers; keep each paper's definitions separate (different cubes, different potential classes).
  From `singularity.tex`: admissible potential Φ(x) = φ(|x|) on ℝ³ (Borel measurable, Φ(0) = +∞, φ finite and locally
  bounded on (0,∞), conditions (i)-(iv); say how you represent the value +∞ at the origin and e^{-β∞} = 0, e.g. a real
  φ on (0,∞) and a Boltzmann factor that is 0 on configurations with coincident points, or `EReal`), U_N^Φ (stability
  (iv) for every N and every configuration in ℝ³), Λ_L = [-L/2,L/2]³, Z_{Λ,N}^Φ(β) with the 1/N! and Lebesgue measure on
  (ℝ³)^N, Z_{Λ,0} = 1 (say whether you take it in ENNReal with `lintegral` or in ℝ, and how you avoid `Real.log` of 0
  and `ENNReal.toReal` of ⊤), f_Φ(β,ρ) "when the limit exists" (L → ∞ through the reals, ⌊ρL³⌋ as `Nat.floor`; state
  existence and finiteness as `Tendsto … atTop (𝓝 v)` with v : ℝ, never through `limUnder`/`lim`), D_β^- and D_β^+ of
  β ↦ f_Φ(β,ρ) (the theorem asserts finite one-sided derivatives: state them with their values, e.g. `HasDerivWithinAt`
  on `Iic`/`Ici`, never `derivWithin` alone, which is 0 where no derivative exists), φ(r) = o(r^{-3}) as r → ∞
  (`Asymptotics.IsLittleO atTop`; write r^{-3} as `(r ^ 3)⁻¹` or say how you use `Real.rpow`); Theorem thm:main (one
  potential, one nonempty open interval I ⊂ (0,∞), one β_c ∈ (1/2,3/2) common to every ρ ∈ I; the limit exists and is
  finite for every β > 0 and every ρ > 0, not only for ρ ∈ I). From `algebraic.tex`: M_L and the packing constant p
  (M_L is a maximum: avoid `sSup` of a set of naturals not known to be bounded, e.g. with `IsGreatest`; p as the limit
  of M_L/L³ through the reals) and Lemma f:packing as its own theorem (if you state thm:main through a predicate "p is
  the packing limit", say why it is not vacuous); stability as printed (every N, every configuration in ℝ³, not only in
  the cube); Λ_L = [0,L]³ here; U^φ, Z^φ_{L,N}, f(β,ρ) as printed; Theorem thm:main (φ : [0,∞) → ℝ bounded and
  continuous: say how you model the domain, e.g. a function on ℝ continuous and bounded on `Ici 0`, or `C(Ici 0, ℝ)`;
  finite B, C > 0; |φ(r)| ≤ C r^{-3-1/32} for r ≥ 1 with `Real.rpow` at a positive base; I open, centered at 5p/3,
  contained in (0,∞); one β_c ∈ [7/8,9/8] common to every ρ ∈ I; for every ρ ∈ I the limit exists and is finite for
  every β > 0; finite one-sided derivatives with f'_- > f'_+), its last sentence (f(·,ρ) is not differentiable at β_c,
  as a separate theorem), and the fixed-density case ρ = 5p/3 as a separate theorem (one potential with the printed
  bounds, one β_c ∈ [7/8,9/8], the strict jump at density 5p/3). Both papers' derivatives are with respect to inverse
  temperature β at fixed density.
- O148 (selfsimilar), from `selfsimilar.tex`: a finite nonempty indexed family φ_i(x) = r_i x + t_i with 0 < |r_i| < 1
  (repeated maps allowed: index by a `Fintype` with `Nonempty`, not by a set of maps; ratios may be negative and
  unequal), a strictly positive probability vector p, the self-similar measure μ_{Φ,p} (the unique Borel probability
  measure with μ = Σ p_i (φ_i)_*μ: either construct it, e.g. as the law of the coding limit under a product measure,
  or take any probability measure satisfying the identity and also state existence and uniqueness as a separate
  theorem, so that the main statements are not vacuous), words w and φ_w, p_w, exact overlaps (equality of complete
  affine maps, slope and translation, for distinct words of the same positive length) and "no exact overlaps", G_n and
  P(G_n = g) (the law on maps, not on words), Shannon entropy with logarithms in base two and 0 log 0 = 0, h_RW (printed
  both as a limit and as an infimum over n ≥ 1: avoid H(G_0)/0 = 0 and `iInf` over an index set that includes n = 0;
  say which form you define and state the other as a separate theorem if you can), χ in the same base, H(p), the lower
  Hausdorff dimension of a measure (inf of dim_H E over Borel E ⊆ ℝ with ν(E) > 0: Mathlib's `dimH` is `ℝ≥0∞`-valued;
  say where you take the infimum and why the set is nonempty), and min{1, ·} in one type (say how you cast h/χ);
  Theorem thm:main; Corollary cor:no-overlaps; Corollary cor:homogeneous (m ≥ 2, common ratio λ ∈ (0,1), log(1/λ) in
  base two); the attractor K_Φ (the set of all coding limits, or the unique nonempty compact set with K = ⋃ φ_i(K): say
  which, and avoid `Classical.choose` of an unproved existence), the similarity dimension s_* (the unique s ≥ 0 with
  Σ|r_i|^s = 1, zero for one symbol; define it through the equation, not a choice function) and Corollary cor:set.
  Lemma lem:overlap-lengths explains the same-length convention; you need not state it.
- O149 (qacparity), two papers; keep each paper's gate set and size bound separate. From `localization.tex`: PARITY on
  {0,1}^n; N qubits with the start state |x⟩ ⊗ |0⟩^{⊗(N-n)} (index the qubits as n inputs plus ancillas rather than
  subtracting in ℕ, or carry n ≤ N), arbitrary one-qubit unitaries, Toffoli gates with any number of controls and one
  target (say whether you allow zero controls), parallel layers with pairwise disjoint supports, depth (at most d
  layers), one designated output qubit measured in the computational basis, the success probability on x (the
  Born-rule probability that the measured output equals PARITY(x), whatever the other registers hold; the input need
  not be preserved), counts M, product projections, the spectral projections [M ≥ r] and [M = 0] (a count's summands
  are commuting projections, so you may define these combinatorially as sums over subsets of S: say how), the class
  𝒰_d(N) in the normal form (L_dR_d)⋯(L_1R_1)L_0 (identity layers allowed), the operator norm on (ℂ²)^{⊗N} (Mathlib's
  `Matrix` has no default norm: use the L2 operator norm, e.g. `Matrix.Norms.L2Operator` or `Matrix.toEuclideanCLM`,
  never the entrywise or `linfty` norm); Theorem thm:parity (integer d ≥ 0, real c ≥ 1, 0 < ε ≤ 1/2; "for all
  sufficiently large n" as ∃ n₀, ∀ n ≥ n₀, with the circuit quantified after n and the bad input x after the circuit;
  at most n^c total qubits with `Real.rpow` of a natural cast); the sentence after it (ε = 1/6, success threshold 2/3)
  as a separate theorem; Theorem thm:localization (integer d ≥ 0, reals 0 ≤ s < t, N^t and exp(-N^s) as real powers,
  the threshold on N depending only on d, s, t, uniform in U, M, D). From `trajectories.tex`: its circuit model
  (generalized Toffoli with t ≥ 1 distinct controls and a distinct target; start state |x⟩|0⟩^{⊗a}; the output qubit
  may be an input qubit); Theorem thm:parity (positive integers d, k, C; n₀ depending only on d, k, C, ε; at most
  C(n+1)^k total qubits; an input on which the probability is strictly less than 1/2+ε); its specialization ε = 1/6
  (strictly below 2/3) as a separate theorem. Say how you embed a one-qubit or Toffoli gate into the 2^N-dimensional
  space (the qubit order of the tensor product) and how a layer acts (a product of its gates).
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ, `tsum` of a non-summable family, `ContDiff ℝ ⊤`
for C^∞) and say how. When a claim says the objects with a property are exactly some list (an iff, a classification,
'no further cases'), state both sides over the same admissible objects: the right side must carry every condition the
left side's definition imposes (measurability, periodicity, finiteness, the model's admissibility), or the reading is
false at that edge. Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles:
`cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the
reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the three paths and a
one-line summary each; do not commit.
