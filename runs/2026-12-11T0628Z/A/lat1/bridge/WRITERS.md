# Writer brief (run 2026-12-11T0628Z, A5 paper 1 (Part 1) definitional bridges)

Common to every writer:
- Environment: Anthropic's pin (Lean 4.34.1, Mathlib d13f23b) at `/home/claude/pin-lat`; compiled modules in
  `/home/claude/lat-work` (`PaperDefs.*`, `CryptoDefs.*`, `Readings.Lat1A`, `Readings.Lat1B`, `Closure.Bridge1Defs`,
  `Closure.Bridge1Iface`). Frozen sources (read-only): `/home/claude/ext/zeta/lattices/PaperDefs/P01/Notions.lean`,
  `PartOne.lean`, `PaperDefs/Common/Lattices.lean`. Readings (read-only):
  `runs/2026-12-11T0028Z/A/lat1/A/reading.lean` (namespace `ReaderLat1A`), `.../B/reading.lean` (`ReaderLat1B`).
- Interface (statements to prove): `runs/2026-12-11T0628Z/A/lat1/bridge/Bridge1Iface.lean`. Copy your statements
  verbatim (same names, namespace `Bridge1`, `open QL QL.P01 Matrix`); start your file with
  `import Closure.Bridge1Defs` (NOT the Iface module, whose names would clash). Helper lemmas are free; give them
  names prefixed with your module tag to avoid clashes.
- Compile ONLY through the slot wrapper (two compiles at a time on 2 cores / 7 GB shared by five writers):
  `runs/2026-12-11T0628Z/A/lat1/bridge/compile1.sh Closure.Bridge1<Name> <absolute path of your file>`
  (from `/home/claude/formalization`). It prints errors, the exit code and an axioms summary. Deprecation warnings
  are fine. Never run `lake build`; do not edit any file but your own. For quick experiments use small scratch files
  compiled the same way under a scratch module name `Scratch.<Name>N`.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`. End the file with `#print axioms` for each theorem.
- If a statement is false, stop and reply with the counterexample (a Lean proof of its negation if you can).
  A false bridge is a meaning gap between Anthropic's frozen definitions and the paper as read blind: report it,
  do not weaken the statement.
- Reply with: file path, compile result line, one line per theorem (proved / false / open with the exact blocker).

Writers:
- W1 `Closure.Bridge1Basic` (file `Bridge1Basic.lean` in the bridge folder): gram_A, gram_B, iso_A, iso_B,
  isoOut_A, dual_A, dual_B, dualInj, coords_A, decPairing_B, dist_A, dist_B, time_A, time_B. Key lemma: a rational
  symmetric matrix is positive definite over ℚ iff its real cast is positive definite over ℝ (density of ℚ^m and
  continuity of the quadratic form give PosSemidef over ℝ; nonsingularity gives PosDef).
- W2 `Closure.Bridge1Short`: short_A, short_B (full rank of `G⁻¹ Xᵢ` iff `det X ≠ 0`; squared norm bound iff norm
  bound; `⨆` over `Fin m`, `m ≥ 1`).
- W3 `Closure.Bridge1Width`: width_A, width_B. `spectrum ℝ` of a real matrix = its real eigenvalues; reader B's
  `lamMax` is the sup of the `b`-Rayleigh quotient of `Σ⁻¹`, which is `b`-self-adjoint when `SigmaOK`, so it equals
  the largest eigenvalue (congruence by a square root of `G`, then Mathlib's Rayleigh / spectral theorem for
  symmetric matrices). Rational positive definiteness of `G Σ` vs real: same density argument as W1 (reprove it).
- W4 `Closure.Bridge1Gauss`: samples_A, samples_B. Parts: (i) `exp(-π q)` is summable over `ℤ^m` for the quadratic
  `q(n) = (G⁻¹n - c)ᵀ G Σ⁻¹ (G⁻¹n - c)`, positive definite since `GΣ` is (bound `q(n) ≥ λ‖n‖² - C`, compare with a
  product of one-dimensional Gaussian sums); (ii) the readers' real/ENNReal masses equal the frozen `gaussianSum`;
  `(Σ.map ℝ)⁻¹ = (Σ⁻¹).map ℝ`; (iii) `dualVector` is a bijection of `ℤ^m` onto the readers' dual set, so `pushA`
  is `p` transported; (iv) for two probability mass functions on a countable type, `(∀ S, |P S - Q S| ≤ ε)` iff
  half the ℓ¹ distance is `≤ ε` (take `S = {p > q}`).
- W5 `Closure.Bridge1Summands`: summands_A, allSummands_A, summands_B, allSummands_B. The frozen lattice is
  `ℤ^m` with submodules of `Fin m → ℤ`; the readers' are subgroups of `ℚ^m`; map by the inclusion (injective, image =
  subgroups inside `ℤ^m`). Core lemma: for a submodule `L` of `ℤ^m` and `G` positive definite, frozen
  `IsUnimodular G L` (every `ℤ`-linear `L → ℤ` is `v ↦ vᵀ G u` with `u ∈ L`) iff the dual of `L` inside its `ℚ`-span
  equals `L` (extend a functional to the `ℚ`-span, Riesz for the restricted nondegenerate form). Orthogonality of
  generators iff of spans (bilinearity); `IsSummand P ⊤` iff `orthSummand` (G symmetric).
