# O157 closure tasks (run 2026-12-09T0828Z)

Frozen statement: `/home/claude/oai/lean/ComparatorChallenges/Heisenberg.lean` (OpenAI pin 3344da5; namespace
`OAI.Heisenberg`; read it in full first). Readings: `Readings.lean` in this folder (module `Readings.Heisenberg`;
namespaces `ReaderHA`, `ReaderHB`, `ReaderHC`). Every closure module compiles at OpenAI's pin (Lean 4.34.1, Mathlib
d13f23b, `-DautoImplicit=false`), imports only `Mathlib`, `ComparatorChallenges.Heisenberg`, `Readings.Heisenberg`
and earlier closure modules, uses standard axioms only, and has no `sorry`. A module must not apply the frozen
theorem `OAI.Heisenberg.spontaneous_magnetization` (statements about it are written as implications between
propositions).

Compile (cold, binding locally): 
`cd /home/claude/formalization && PIN=/home/claude/pin scripts/external/compile_closure.sh /home/claude/oai/lean <your scratch dir> Readings.Heisenberg=runs/2026-12-09T0828Z/O/heisenberg/closure/Readings.lean Heisenberg [Closure.X=path ...] -- <your file>`
(about 4-6 minutes per cold run; run it in the background with nohup and poll, a tool call stops at 10 minutes).
Warm checks (3-30 s): `scripts/external/lean_warm/lsp.py` and `chk.sh` (read their headers). The `leanpath` file is
`<your scratch dir>:$(cd /home/claude/pin && lake env printenv LEAN_PATH)` after one cold compile has put the
challenge and readings .olean files in your scratch dir. Use your OWN scratch dir. Stop your warm server when done.
The machine has 2 cores and 7 GB shared by up to three workers: never more than one warm server per worker.

## HBasic.lean (module Closure.HBasic), namespace `ClosureH`
Frozen-side algebra, generic in `d ℓ : ℕ`:
- `matrixUnit_apply (x a b v c) : matrixUnit d ℓ x a b v c = if c x = a then v (c.update x b) else 0`
- `star_matrixUnit : star (matrixUnit d ℓ x a b) = matrixUnit d ℓ x b a`
- `matrixUnit_mul_same : matrixUnit d ℓ x a b * matrixUnit d ℓ x c e = if b = c then matrixUnit d ℓ x a e else 0`
- `matrixUnit_commute : x ≠ y → Commute (matrixUnit d ℓ x a b) (matrixUnit d ℓ y c e)`
- `sum_matrixUnit_diag : ∑ a, matrixUnit d ℓ x a a = 1`
- `def siteOp (x) (M : Matrix (Level ℓ) (Level ℓ) ℂ) : SpinOperator d ℓ := ∑ i, ∑ j, M i j • matrixUnit d ℓ x i j`,
  with `siteOp_mul : siteOp x M * siteOp x N = siteOp x (M * N)`, `siteOp_commute : x ≠ y → Commute (siteOp x M) (siteOp y N)`,
  `star_siteOp : star (siteOp x M) = siteOp x Mᴴ`, `siteOp_mem : siteOp x M ∈ quasiLocalAlgebra d ℓ`
- the frozen spin operators as `siteOp` of explicit matrices: with
  `zMat ℓ := Matrix.diagonal (fun k => (magneticLevel ℓ k : ℂ))`,
  `pMat ℓ : Matrix _ _ ℂ := fun i j => if (i : ℕ) = (j : ℕ) + 1 then (Real.sqrt ((ℓ / 2 : ℝ) * (ℓ / 2 + 1) - magneticLevel ℓ j * (magneticLevel ℓ j + 1)) : ℂ) else 0`,
  prove `(spinZ d ℓ x : SpinOperator d ℓ) = siteOp x (zMat ℓ)`, `(spinPlus d ℓ x : _) = siteOp x (pMat ℓ)`,
  `(spinMinus d ℓ x : _) = siteOp x (pMat ℓ)ᴴ`, `(spinX d ℓ x : _) = siteOp x ((1/2 : ℂ) • (pMat ℓ + (pMat ℓ)ᴴ))`,
  `(spinY d ℓ x : _) = siteOp x ((1 / (2 * Complex.I)) • (pMat ℓ - (pMat ℓ)ᴴ))`
- `translation_coe (x A) : ((translation d ℓ x A : QuasiLocal d ℓ) : SpinOperator d ℓ) = operatorRelabel d ℓ (Equiv.addLeft x) (A : SpinOperator d ℓ)`
  and `operatorRelabel_siteOp : operatorRelabel d ℓ e (siteOp x M) = siteOp (e x) M`.
- `quasiLocal_eq_siteOps : quasiLocalAlgebra d ℓ = (StarAlgebra.adjoin ℂ (Set.range fun p : Site d × Matrix (Level ℓ) (Level ℓ) ℂ => siteOp p.1 p.2)).topologicalClosure`

## HEdges.lean (module Closure.HEdges), namespace `ClosureH`
Pure combinatorics, for `M` an `AddCommMonoid`, `f : Site d → Site d → M` with `hf : ∀ x y, f x y = f y x`:
- `sum_volumeEdges_eq_B : ∑ e ∈ volumeEdges Λ, f e.1 e.2 = ∑ x ∈ Λ, ∑ i : Fin d, if x + Pi.single i 1 ∈ Λ then f x (x + Pi.single i 1) else 0`
- `sum_volumeEdges_eq_A : ∑ e ∈ volumeEdges Λ, f e.1 e.2 = ∑ e ∈ ReaderHA.edges Λ, f (Quot.out e).1 (Quot.out e).2`
- `sum_volumeEdges_eq_C : ∑ e ∈ volumeEdges Λ, f e.1 e.2 = ∑ p ∈ ReaderHC.edgeSet Λ, f p.1 p.2`
- `box_eq_A : ReaderHA.box d n = box d n`, `box_eq_B : ReaderHB.box d n = box d n`, `box_eq_C : ReaderHC.box d n = box d n` (as Finsets)

## HStates.lean (module Closure.HStates), namespace `ClosureH`
Analysis on `QuasiLocal d ℓ` (a closed star subalgebra of the C*-algebra `SpinOperator d ℓ`), `open scoped ComplexOrder`:
- `coe_exp (A : QuasiLocal d ℓ) : ((NormedSpace.exp A : QuasiLocal d ℓ) : SpinOperator d ℓ) = NormedSpace.exp (A : SpinOperator d ℓ)`
- `coe_finiteDynamics : (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ) = NormedSpace.exp ((Complex.I * t) • (hamiltonian d ℓ Λ : SpinOperator d ℓ)) * A * NormedSpace.exp (-((Complex.I * t) • (hamiltonian d ℓ Λ : SpinOperator d ℓ)))`
- `continuous_of_pos (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) (h : ∀ a, 0 ≤ ω (star a * a)) : Continuous ω`
- `pos_iff (z : ℂ) : (z.im = 0 ∧ 0 ≤ z.re) ↔ 0 ≤ z`
- `im_of_selfAdjoint (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) (h : ∀ a, 0 ≤ ω (star a * a)) (a) (ha : IsSelfAdjoint a) : (ω a).im = 0`
