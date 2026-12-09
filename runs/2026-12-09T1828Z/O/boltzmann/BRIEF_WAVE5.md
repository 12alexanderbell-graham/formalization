# O160 frozen ⇒ reader B2, wave 5 (run 2026-12-09T1828Z)

Reader B2 (`runs/2026-12-09T1628Z/O/boltzmann/B2/reading.lean`, namespace `ReaderBzB2`) replaced the vacuous reader B. Frozen ⇒ C, frozen ⇒ A and A ⟺ frozen′ are closed. This wave does frozen ⇒ B2 in the same way.

The common rules of `BRIEF_WAVE1.md` apply unchanged:
- one module per worker, with the exact targets;
- no `sorry`, `axiom` or `native_decide`, and standard axioms only;
- compile with `mkm.sh`, always with an ABSOLUTE file path;
- no git, no edits to other files;
- write `∂(…)` with parentheses.

Read `BRIEF_WAVE2.md` "The reader objects" and "A general tool". All wave 1-4 modules are available, and their statements are the API.

## Reader B2's objects
B2 has the same positions as reader C: `Sp = Fin 3 → ℝ`. Its `cube` is reader C's, and its `Ωμ` is `(volume.restrict cube).prod volume`, so `ReaderBzB2.Ωμ = ReaderBzC.μΩ` holds by unfolding. Prove that first, so BTorus applies.

With `Ft`, `hFm`, `hF0`, `hFe`, `g₀`, `hgm`, `hg0`, `hgR`, `hgf` as in wave 2, define:
- `FB := fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)`. It is periodic in x by construction (`PerX`: `piX (x + Pi.single i 1) = piX x`).
- `F0B := fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)`.

Write them as these lambdas, or as `abbrev`s equal to them by `rfl`.

Differences from reader C and reader A to watch:
- B2's time integrals in the weak forms are over `Ioi 0`, not `Ici 0`. These differ by the null set `{0} × Ω`.
- `Dint F t` is one joint `∫⁻` over `Ioc 0 t × Ω × (Vel × Sph)`. Relate it to `∫⁻ s in Icc 0 t, entropyDissipation (F s)` by Tonelli, using `Ioc` versus `Icc` and the constant `1/4` against `4⁻¹`.
- `Φ` uses `log A - log B`, which equals `log (A/B)` for A, B > 0.
- `gainW`/`lossW` multiply by `ofReal (1/(1+G))`.
- The moment bound has a `NNReal` constant.
- `BetaOK` is exactly the frozen `Renormalization` class.
- `TestOK` vanishes for t ≥ T and for ‖v‖ > R.

## W17 `B2Head` (Short `B2Head`)
Targets:
- `Ωμ_eq`;
- `ReaderBzB2.DatumOK F0B`;
- conjuncts 1-7 of `ReaderBzB2.Admissible F0B FB`: measurability, nonnegativity, periodicity, integrable slices, initial condition, weak continuity, and the moment bound;
- distinctness: `∃ t, 0 ≤ t ∧ ¬ (FB t =ᵐ[ReaderBzB2.Ωμ] GB t)` from the frozen `∃ t ∈ Icc 0 T, ¬ F t =ᵐ G t`;
- `ReaderBzB2.StrongL1On FB T` from `StrongEarly T F`.

Templates: BClauseA.lean and AClauseA.lean.

## W18 `B2III` (Short `B2III`)
Targets: the last four conjuncts of `ReaderBzB2.Admissible F0B FB`, namely local mass, momentum, energy and entropy.

Templates: AClauseIII.lean (local mass with ρ and j, Fubini, a mass test from a `MassTest`; B2's positions are `Sp`, so use `piX`/`repX` from BTorus or BTest) and BClauseB.lean (momentum, energy, entropy; `Dissip_liftP`-style transport of the dissipation).

## W19 `B2Coll` (Short `B2Coll`)
Targets: conjunct (ii) of `ReaderBzB2.Admissible F0B FB` (the `∀ T, 0 ≤ T → AEMeasurable (gainW FB) … ∧ … < ⊤ ∧ …` conjunct), and `ReaderBzB2.GainLossInt FB T` from `StrongEarly T F` and `hA`.

Templates: ACollA.lean and BCollA.lean (`gainK`, `lossK`, `slices_Ft`, `lintegral_lt_top_of_slices`). Use `ofReal (1/(1+G)) * Q = Q / (1 + ofReal G)` for G ≥ 0.

## W20 `B2Renorm` (Short `B2Renorm`)
Target: the renormalized-equation conjunct of `ReaderBzB2.Admissible F0B FB`. It covers every `β` with `BetaOK β` and every `φ` with `TestOK φ`, and gives both `Integrable integrand` and the equation.

Templates: BRenorm.lean (for C) and ARenorm.lean (for A).
- β gives a frozen `Renormalization` directly: `toFun := β`. The `0 ≤ C` comes from the bound at z = 0.
- φ gives a `KineticTest` with `toFun t x̄ v := chi t * φ t (repX x̄) v`, as in BTest's `test_of`. Its support in |t| comes from `T ≤ t → 0` and the time cutoff for t ≤ -2.
- B2's transport term is `deriv (fun s => φ s x v) t + fderiv (fun y => φ t y v) x (fun i => v i)`.
- `Integrable integrand` on `(volume.restrict (Ioi 0)).prod Ωμ` comes from the frozen `renormalized_integrable`, transported, using `Ioi 0 ⊆ Ici 0`.
