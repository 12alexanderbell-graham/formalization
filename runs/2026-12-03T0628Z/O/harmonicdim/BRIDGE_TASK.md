# Bridge task (run 2026-12-03T0628Z): prove `DivergenceFormBridge` (O136, readers B and C)

File to read: `runs/2026-12-03T0628Z/O/harmonicdim/closure/Closure.lean` (the closure; `DivergenceFormBridge` at about
line 217, and how readers B and C's readings are closed modulo it) and the frozen challenge
`/home/claude/ext/openai-math/lean/ComparatorChallenges/HarmonicGrowth.lean` (definitions `SmoothMetric`, `coordDeriv`,
`christoffel`, `laplaceBeltrami`). Read nothing else under /home/claude/ext/openai-math. You may read Mathlib
(`.lake/packages/mathlib`) with the Grep tool.

Goal: a new file `runs/2026-12-03T0628Z/O/harmonicdim/closure/DivBridge.lean` that imports `Closure.HarmonicDim` (the
closure module) and proves `theorem divergenceFormBridge : HarmonicDimClosure.DivergenceFormBridge` (use the closure's
actual namespace) with standard axioms only (no `sorry`, `axiom`, `native_decide`), then the unconditional versions of
every reading the closure proves modulo `DivergenceFormBridge` (`closure_B_…_uncond`, `closure_C_…_uncond`, one line each
from the conditional theorems), and `#print axioms` of each.

The mathematics (Jacobi's formula; Mathlib has no derivative of `Matrix.det`): write G(y) = g.coeff y, d = det G,
G⁻¹ = (G)⁻¹, all smooth (positive definite ⇒ d > 0; inverse = adjugate / det, both polynomial in the entries).
1. ∂_i d = d · tr(G⁻¹ ∂_i G). Route without a general det derivative: det(G(x + tv)) = det G(x) · det(1 + G(x)⁻¹(G(x+tv) −
   G(x))); Mathlib has `Matrix.derivative_det_one_add_X_smul` / `Matrix.coeff_det_one_add_X_smul_one` (search
   `det_one_add_X_smul`) giving d/dt det(1 + tA) at 0 = trace A; or prove `HasDerivAt` of `t ↦ det (A + t • B)` via
   `Matrix.det_apply` (a finite sum of products of entries: `HasDerivAt.sum`, `HasDerivAt.finset_prod`), whichever is
   shorter. Then ∂_i √d = ½ √d tr(G⁻¹∂_iG).
2. ∂_i (G⁻¹)_{jk} = −(G⁻¹ (∂_i G) G⁻¹)_{jk} (from G G⁻¹ = 1 and the product rule; or Mathlib's `hasFDerivAt_ring_inverse`
   with a matrix normed ring instance `Matrix.linftyOpNormedRing` opened locally).
3. Expand (1/√d) Σ_i ∂_i(√d Σ_j G⁻¹_{ij} ∂_j u) = Σ_{ij} G⁻¹_{ij} ∂_i∂_j u + Σ_j [Σ_i ∂_i G⁻¹_{ij} + ½ Σ_i G⁻¹_{ij} tr(G⁻¹∂_iG)] ∂_j u
   and check the bracket equals −Σ_{a,b} G⁻¹_{ab} Γ^j_{ab} with the frozen `christoffel` (G symmetric: `Matrix.PosDef`
   gives `IsHermitian`; the frozen `coordDeriv i f x = fderiv ℝ f x (Pi.single i 1)`). Note the frozen Laplacian has
   `coordDeriv i (coordDeriv j u)`: symmetry of second derivatives of a C² u may be needed (`ContDiffAt.isSymmSndFDerivAt`
   or `second_derivative_symmetric`).
Work in small lemmas; compile often but one `lean` at a time (another prover shares the 2-core, 7 GB machine):
  cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_harmonicdim lean -DautoImplicit=false <file>
(the readings' and challenge's oleans are in `.lake/cl_harmonicdim`; the closure (namespace `HarmonicdimClosure`) is
not yet an olean: build it once with `mkdir -p .lake/cl_harmonicdim/Closure && LEAN_PATH=… lean -DautoImplicit=false
-o .lake/cl_harmonicdim/Closure/HarmonicDim.olean runs/2026-12-03T0628Z/O/harmonicdim/closure/Closure.lean`). WARNING from the closure writer:
never make the kernel compare `euclideanDimension 16 50000` with a numeral-level expression (it evaluates `Nat.choose`
and runs out of memory). Then compile once at OpenAI's pin: `PIN=/home/claude/ext/pin scripts/external/compile_closure.sh
/home/claude/ext/openai-math/lean /home/claude/formalization/.lake/clpin_harmonicdim Readings.harmonicdim=… HarmonicGrowth
-- <Closure.lean> <DivBridge.lean>` (portable idioms as in CLOSURE_TASK.md). Time box 60 minutes. If the full bridge
does not close, leave the file compiling with the proved lemmas (step 1 and 2 are each a reusable result) and state the
exact remaining fact as a named Prop. Do not commit. Reply: what is proved, the axioms, the pin result.
