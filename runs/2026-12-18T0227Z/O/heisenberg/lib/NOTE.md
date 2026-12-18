# O157: the 2026-12-09 bridge stack, re-targeted at OpenAI's library (run 2026-12-18T0227Z)

`HFrozen.lean`, `HBasic.lean`, `HStates.lean`, `HEdges.lean`, `ClosureA.lean`, `ClosureB.lean` here are verbatim copies of
`runs/2026-12-09T0828Z/O/heisenberg/closure/*.lean` with two kinds of line changed: `import ComparatorChallenges.Heisenberg`
→ `import OAI.MathematicalPhysics.Heisenberg.Main` (the library declares the same names; a closure cannot import both), and
`import Closure.H*` → `import Closure.HL.H*`. Compiled at OpenAI's pin against the O-heisenberg-ab build artifact
(run 50215797435): HFrozen, HBasic, HStates, HEdges, ClosureA, no errors, standard axioms (`A_dynBoxes_of_frozen` checked;
ClosureB not compiled yet).

Why: `lib_probe.sh` on the artifact shows OpenAI's library proves what the 2026-12-12 adjudication filed as undisclosed and
not closable (`runs/2026-12-12T0228Z/adjudication/O157.md`):
- `OAI.Heisenberg.dynamics_tendsto_exhausting : ∀ d ℓ (Γ : ℕ → Finset (Site d)), (∀ F, ∀ᶠ n in atTop, F ⊆ Γ n) → ∀ t A,
  Tendsto (fun n => finiteDynamics d ℓ (Γ n) t A) atTop (𝓝 (dynamics d ℓ t A))` (every exhausting sequence, every d, ℓ);
- `OAI.Heisenberg.dynamics_continuous : ∀ {d ℓ} (B : QuasiLocal d ℓ), Continuous fun t => dynamics d ℓ t B`.
Next: a closure module importing these copies that proves `ReaderHA.reading_dynamics` (box sequences, continuity) and
`ReaderHB.reading_dynamics` (every monotone exhausting `Finset` sequence; d, twoS arbitrary) from the two library theorems
through the existing bridges (`tendsto_of_conv`, `coe_finiteDynamics`), then a manifest line of its own (library import).
