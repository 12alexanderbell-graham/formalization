# O157 referee (hostile attack on the frozen statement), run 2026-12-09T0828Z

Opus subagent; read only the frozen `ComparatorChallenges/Heisenberg.lean`, `sources/excerpts.tex` and Mathlib
definitions; no web, no reviews. Its report, condensed by the orchestrator (every point below is the referee's):

**Verdict: no way found in which the frozen statement is weaker than, or different from, the paper's Theorem 1.1.**

- Hilbert space ℓ²(Site d →₀ Fin(ℓ+1)) is the incomplete tensor product at the all-down vector; the algebra is the
  norm closure of the *-algebra of all matrix units, isometrically the UHF algebra (finite-dimensional simple local
  algebras act injectively, hence isometrically). States are all states of the C*-algebra, not only normal ones.
- Spin operators, S = ℓ/2, S^± coefficients, S^x, S^y: as in the paper.
- Hamiltonian: ℓ¹-distance-1 edges, `WellOrderingRel` is a strict total order so each unordered edge is counted once;
  sign and coupling those of the ferromagnet.
- **The one load-bearing point:** if `NormedSpace.exp` on the subtype `QuasiLocal` took a junk value (0), the
  dynamics would be identically 0, `DynamicsConverges` would hold trivially, `IsKMS` would hold with F ≡ 0 for every
  state, and the all-up product state (translation invariant, ⟨S^z⟩ = S) would satisfy the whole statement with no
  physics. This route is closed by the audit's Lean lemma `ClosureH.coe_exp` (subtype exp = exp in B(H),
  `closure/HStates.lean`).
- `dynamics` (limUnder) is the true limit because `DynamicsConverges` is a conjunct (a burden on the prover, true for
  bounded finite-range interactions, not a loophole).
- `State`: continuous, normalized, ω(A*A) real ≥ 0: exactly a state.
- KMS: Bratteli–Robinson Definition 5.3.1; checked against finite-volume Gibbs states, it corresponds to e^{−βH} with
  the ferromagnetic H. KMS states at β ≠ 0 on a simple algebra are faithful, so product states are excluded.
- Translation: conjugation by the relabelling unitary for `Equiv.addLeft x`, the lattice shift; quantified over all x.
- Magnetization ℓ/8 = S/4, Re with Im = 0; quantifiers ∀d≥3 ∀ℓ≥1 ∃β₀>0 ∀β≥β₀: as in the paper.
- Trivial witnesses tried: all-up/all-down product states, tracial states, normal states of the reference
  representation, zero dynamics, junk limUnder/exp. Only junk exp works, and it is excluded in Lean.

**Residual doubt (mathematical physics, not formalization):** whether "a translation-invariant KMS state with
⟨S_0^z⟩ ≥ S/4 at zero field" is the classical formulation of the open problem (m* = lim_{h↓0} lim_Λ ⟨S^z_0⟩ > 0,
or long-range order). The referee's chain: translation-invariant KMS ⇒ equilibrium state (Araki) ⇒ tangent functional
to the pressure ⇒ right h-derivative of the pressure ≥ S/4 ⇒ m* ≥ S/4; also non-uniqueness of KMS states via an
SU(2)-rotated state. A specialist should confirm the chain. Extremality is not claimed by paper or Lean.
