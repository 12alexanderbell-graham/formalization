# Prover task (run 2026-12-03T1428Z, target O, family O141 `epni`): orthogonality of the frozen beam-splitter coefficients

Goal: prove in Lean 4 (Mathlib) the column orthonormality of OpenAI's frozen one-mode beam-splitter coefficient
`OAI.EntropyPhotonNumber.oneModeBeamCoefficient` (file
`/home/claude/ext/oai/lean/ComparatorChallenges/EntropyPhotonNumber.lean`, read it; do not edit it), and then, if time
allows, the named bridge `OutputFiniteEnergy` of `runs/2026-12-03T0828Z/O/epni/closure/Closure.lean` (line ~415).

## Statement 1 (main target)

```lean
theorem oneMode_orthonormal (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
      oneModeBeamCoefficient η k (N - k) a (N - a) * oneModeBeamCoefficient η k (N - k) b (N - b)
    = if a = b then 1 else 0
```

(Equivalently with the output index summed: the matrix `U_N(k, a) = oneModeBeamCoefficient η k (N-k) a (N-a)`,
`k, a ∈ {0..N}`, is real orthogonal. It is the spin-N/2 representation of the rotation
`c = √η a + √(1-η) b`, `d = -√(1-η) a + √η b`.) Also state and prove the row version (`∑ a` instead of `∑ k`) if
it falls out (for a square real matrix, `UᵀU = 1` gives `UUᵀ = 1`: `Matrix.mul_eq_one_comm`).

## Proof plan (suggested; any correct proof is fine)

Write s = √η, u = √(1-η), s² + u² = 1. By definition
`oneModeBeamCoefficient η k e a b = √(k! e! / (a! b!)) · B(k,e,a,b)` when `k+e = a+b`, where `B(k,e,a,b)` is the
coefficient of `c^k d^e` in `(s c − u d)^a (u c + s d)^b` (check the frozen double sum is exactly that coefficient;
note the frozen formula's sign convention: `(-√(1-η))^(a-p)` and `√(1-η)^q`).

Route A (Fischer / apolar product). For homogeneous polynomials of degree N in c, d, put
⟨p, q⟩ = Σ_{k+e=N} k! e! p_{k,e} q_{k,e}. Claim: ⟨L1^a L2^b, L1^{a'} L2^{b'}⟩ = a! b! δ_{aa'} for L1 = s c − u d,
L2 = u c + s d (orthogonal change of variables). Then orthonormality is immediate (the √ factors). One proof of the
claim: ⟨p, q⟩ = (p(∂_c, ∂_d) q)(0); with D1 = s∂_c − u∂_d, D2 = u∂_c + s∂_d one has D1 L1 = 1, D1 L2 = 0,
D2 L1 = 0, D2 L2 = 1, so D1^a D2^b (L1^{a'} L2^{b'}) at 0 is a! b! δ. (Mathlib: `MvPolynomial.pderiv`, or work in
`Polynomial (Polynomial ℝ)`.)

Route B (ladder recursion, by induction on N). The coefficients satisfy, from L1^{a+1} L2^b = L1 · (L1^a L2^b),
`√(a+1) β(k,e,a+1,b) = s √k β(k−1,e,a,b) − u √e β(k,e−1,a,b)` and the analogous one for b with L2 = u c + s d.
The vectors ψ_{a,b} = Σ β(k,e,a,b)|k,e⟩ are then (A1†)^a (A2†)^b |0⟩ / √(a!b!) with A1† = s c† − u d†,
A2† = u c† + s d†, and [A1, A1†] = 1, [A1, A2†] = 0 give orthonormality by induction. Finite vectors indexed by
`Fin (N+1)` or functions ℕ → ℝ with finite support are enough.

Route C (closed-form identity). If a direct combinatorial identity is shorter in Lean (Vandermonde-type sums over
`Finset.range`, `Finset.sum_comm`, `Nat.choose` identities), use it.

Before choosing, spend ten minutes testing numerically (python, exact `sympy` rationals with η = 1/4, 9/25 so that
the square roots are rational) that Statement 1 holds as written, including the factorial normalisation of the frozen
definition; if it fails, stop and report the failing case (that would be a finding about the frozen statement).

## Statement 2 (if Statement 1 is done and time remains)

`OutputFiniteEnergy` (from the run 0828Z closure; copy the definition):

```lean
∀ (n : ℕ) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → ∀ (SA SB SC : State n),
  FiniteEnergy SA → FiniteEnergy SB → IsBeamSplitterOutput η SA SB SC → FiniteEnergy SC
```

Plan: diagonal of ρC is `Σ_e outputBlock η ρA ρB k k e` (HasSum, from `IsBeamSplitterOutput`). Each
`outputBlock η ρA ρB k k e` has nonnegative real part (it is ⟨v, (ρA ⊗ ρB) v⟩ for the finite real vector
v_a = beamCoefficient η k e (splitLeft a) (splitRight a); positivity of ρA ⊗ ρB on finite combinations is the Schur
product theorem: Mathlib `Matrix.PosSemidef` and Kronecker products, or a direct argument from `IsPositive` applied to
finite sums of `numberKet`s). Number conservation (`totalNumber k + totalNumber e = Σ_j (k j + e j)` constant on a
sector) plus the per-mode orthonormality (Statement 1, applied mode by mode in the product `beamCoefficient`) gives
Σ_{(k,e) in a sector} outputBlock(k,k,e) = Σ_{a in the sector} ρA(a,a) ρB(m−a,m−a), hence for any finite set of k
the partial sums of `totalNumber k * (entry ρC k k).re` are at most `E_A + E_B` (the two energies; trace one for the
other factor). Nonnegative terms with bounded partial sums are summable (`summable_of_sum_le`).

If Statement 2 does not close, state the remaining step as a named `Prop` (e.g. `OutputBlockNonneg`,
`SectorSum`) and prove `OutputFiniteEnergy` modulo it, so the next run can attack exactly that.

## Files and compile

Write your Lean in `runs/2026-12-03T1428Z/O/epni/ortho/Ortho.lean` (Statement 1) and, for Statement 2,
`runs/2026-12-03T1428Z/O/epni/ortho/OutputEnergy.lean` (it may import the closure module `Closure.Epni`; see below).
First line: `import ComparatorChallenges.EntropyPhotonNumber` (plus `import Closure.Epni` for Statement 2 if you use
its definitions). Use `namespace EpniOrtho`, `open OAI.EntropyPhotonNumber`.

Compile one file (about 20 s per run; the challenge and readings are already built in `.lake/cl_epni`):

    cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
    LEAN_PATH=$(cat /tmp/claude-0/-home-claude-formalization/c2ad22b9-661e-5ad9-a2b4-fae1dbf3c775/scratchpad/lp.txt) \
      lean -DautoImplicit=false runs/2026-12-03T1428Z/O/epni/ortho/Ortho.lean

To import `Closure.Epni`, first build it once into your own folder:

    mkdir -p .lake/cl_ortho/Closure && cp runs/2026-12-03T0828Z/O/epni/closure/Closure.lean .lake/cl_ortho/Closure/Epni.lean
    LEAN_PATH=$(cat .../lp.txt) lean -DautoImplicit=false .lake/cl_ortho/Closure/Epni.lean -o .lake/cl_ortho/Closure/Epni.olean
    # then compile with LEAN_PATH=$(cat .../lp.txt):/home/claude/formalization/.lake/cl_ortho

Rules: no `sorry`, `axiom`, `native_decide` in the final files (`#print axioms` on each main theorem must show only
`propext`, `Classical.choice`, `Quot.sound`). The machine has two cores and 7 GB shared with another Lean user: run one
`lean` process at a time, never `lake build`. Do not commit or push; do not edit files outside
`runs/2026-12-03T1428Z/O/epni/ortho/` and `.lake/cl_ortho/`. Search Mathlib with the Grep tool
(`/home/claude/formalization/.lake/packages/mathlib/Mathlib`), not Bash grep. Smoothness, if it ever comes up, is
`ContDiff ℝ ∞`. Prefer long-standing lemma names (the replay later compiles at an older Mathlib, Lean 4.34.1):
avoid names Lean reports as deprecated where an older spelling works, or use `first | exact <new> | exact <old>`.

Time box: about 90 minutes. Reply with: what is proved (theorem names, file), the `#print axioms` output, what is open
and the exact missing fact, and the compile command that passes.
