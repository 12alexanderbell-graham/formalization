# O157 reader C closure tasks (run 2026-12-09T1228Z)

Reader C (`ReaderHC`, in `runs/2026-12-09T0828Z/O/heisenberg/closure/Readings.lean`, module `Readings.Heisenberg`)
defines the quasi-local algebra abstractly: a structure `QLA n d` (any C*-algebra `A` with injective, compatible unital
*-embeddings `ι G : LocalAlg n G →⋆ₐ[ℂ] A` of the matrix algebras `LocalAlg n G = Matrix (↥G → Fin (n+1)) (↥G → Fin (n+1)) ℂ`,
dense union, translation automorphisms `T`), and `reading_main` quantifies over every model `M` and every dynamics
`τ` with `IsDynamics M τ`. Closing it needs (1) a model built from the frozen algebra, (2) a comparison map from any
model to any other (uniqueness of the completion), (3) the frozen dynamics is a limit of isometries.

Frozen statement: `/home/claude/oai/lean/ComparatorChallenges/Heisenberg.lean` (OpenAI pin 3344da5, namespace
`OAI.Heisenberg`). Earlier closure modules (run 0828Z, folder `runs/2026-12-09T0828Z/O/heisenberg/closure/`):
`Closure.HFrozen` (`FrozenMain`), `Closure.HBasic`, `Closure.HStates`, `Closure.HEdges`, `Closure.HClosureA`
(reader A's `QLT d ℓ` ≃⋆ₐ frozen `QuasiLocal d ℓ` as `Psi d ℓ`, with `Psi_tauLoc`, `Psi_tau`, `Psi_transl`, `Psi_Sz0`,
`Psi_ham`). Reader A's `localOp F A` takes exactly reader C's matrices (`Matrix (F → Lbl twoS) (F → Lbl twoS) ℂ`,
`Lbl twoS = Fin (twoS + 1)`), so reader A's `QLT` is the natural concrete model for reader C.

Rules: every module compiles at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b, `-DautoImplicit=false`), imports only
`Mathlib`, `ComparatorChallenges.Heisenberg`, `Readings.Heisenberg` and closure modules, standard axioms only, no
`sorry`, never applies a reading theorem or the frozen theorem. Namespace `ClosureH`.

## Closure.HCompareC (`HCompareC.lean`, imports Mathlib and Readings.Heisenberg only) — generic in `M N : ReaderHC.QLA n d`
- `spectrum_ι`, `norm_ι_eq (M N G B) : ‖M.ι G B‖ = ‖N.ι G B‖` (injective unital *-homs of a matrix algebra into C*-algebras)
- `denseRange_local M : DenseRange (fun p : Σ G : Finset (ReaderHC.Site d), ReaderHC.LocalAlg n p.1 ... => M.ι p.1 p.2)`
- `compare M N : M.A →⋆ₐ[ℂ] N.A`, `compare_ι : compare M N (M.ι G B) = N.ι G B`, `continuous_compare`, `norm_compare`
- `ext_local` (continuous maps out of `M.A` agreeing on every `M.ι G B` are equal)
- `compare_T : compare M N (M.T x a) = N.T x (compare M N a)`
- `compareEquiv M N : M.A ≃⋆ₐ[ℂ] N.A` (inverse `compare N M`)
- `ι_exp : M.ι G (NormedSpace.exp X) = NormedSpace.exp (M.ι G X)`
- `compare_dyn` (σ : ℝ → N.A → N.A continuous in the argument, box limits on local elements) and `isDynamics_transport`

## Closure.HDynC (`HDynC.lean`) — frozen dynamics
- `hamiltonian_isSelfAdjoint`, `norm_finiteDynamics` (‖finiteDynamics Λ t A‖ = ‖A‖), `lipschitz_finiteDynamics`,
  `lipschitz_dynamics (hconv : DynamicsConverges d ℓ) t : LipschitzWith 1 (dynamics d ℓ t)`,
  generic `tendsto_of_dense` (1-Lipschitz maps converging on a dense set to a continuous limit converge everywhere)

## Closure.HModelC (`HModelC.lean`) — the frozen model
- `modelA n d : ReaderHC.QLA n d` (carrier reader A's `QLT d n`, `ι G = localOp G` as a *-hom, `T x` conjugation by `Uop x`)
- `toQ : (modelA n d).A ≃⋆ₐ[ℂ] QuasiLocal d n`, `continuous_toQ`, `continuous_toQ_symm`
- `toQ_T`, `toQ_S0z`, `toQ_boxDyn` (box dynamics of reader C = `finiteDynamics` on the frozen side, for `G ⊆ box d k`)

## Closure.HClosureC (`ClosureC.lean`, orchestrator)
- `C_main_Stmt`, `C_dyn_Stmt` copied character for character; `C_of_frozen : FrozenMain → C_main_Stmt`;
  `frozen_of_C : C_main_Stmt → C_dyn_Stmt → FrozenMain`; `C_dyn_of_frozen`; `frozen_iff_C`.
